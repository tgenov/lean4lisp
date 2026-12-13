;;;; meta/audit.lisp -- Phase 1 static meta-auditor for the KC kernel.
;;;;
;;;; Checks:
;;;;   1. uses: vs. actual KC call graph (missing, unused, unknown).
;;;;   2. Tarjan SCC analysis of the KC call graph (mutual recursion cliques).
;;;;   3. Obligation DAG validation (function existence, dependency existence,
;;;;      acyclicity, topological proof order).
;;;;   4. Cross-obligation call-boundary check (calls from O to O' where O'
;;;;      is not in the transitive :depends of O).

(in-package #:lean4lisp.meta)

(defstruct audit-report
  (function-count 0 :type integer)
  (obligation-count 0 :type integer)
  (missing-uses nil :type list)          ; ((fn . (missing-callees...)) ...)
  (unused-uses nil :type list)           ; ((fn . (unused-declared...)) ...)
  (unknown-uses nil :type list)          ; ((fn . (unknown-names...)) ...)
  (sccs nil :type list)                  ; list of non-trivial SCCs (size > 1 or self-rec)
  (obligation-errors nil :type list)     ; list of error strings
  (obligation-order nil :type list)      ; bottom-up topological list of obligation IDs
  (cross-obligation-gaps nil :type list)); ((ob-id fn callee target-ob-id) ...)

;;; ------------------------------------------------------------------
;;; Tarjan strongly connected components

(defun find-sccs (functions-ht)
  "Compute Tarjan SCCs on the KC call graph.
Returns a list of sorted lists of function names for every non-trivial SCC
(either mutual recursion of size >= 2, or a self-recursive function)."
  (let ((index 0)
        (indices (make-hash-table :test 'equal))
        (lowlink (make-hash-table :test 'equal))
        (on-stack (make-hash-table :test 'equal))
        (stack '())
        (sccs '())
        (names '()))
    (maphash (lambda (k v) (declare (ignore v)) (push k names)) functions-ht)
    (setf names (sort names #'string<))
    (labels ((strongconnect (v)
               (setf (gethash v indices) index
                     (gethash v lowlink) index)
               (incf index)
               (push v stack)
               (setf (gethash v on-stack) t)
               (let ((info (gethash v functions-ht)))
                 (when info
                   (dolist (w (fn-info-callees info))
                     (cond
                       ((null (gethash w indices))
                        (strongconnect w)
                        (setf (gethash v lowlink)
                              (min (gethash v lowlink) (gethash w lowlink))))
                       ((gethash w on-stack)
                        (setf (gethash v lowlink)
                              (min (gethash v lowlink) (gethash w indices))))))))
               (when (= (gethash v lowlink) (gethash v indices))
                 (let ((comp '()))
                   (loop
                     (let ((w (pop stack)))
                       (setf (gethash w on-stack) nil)
                       (push w comp)
                       (when (string= w v) (return))))
                   (setf comp (sort comp #'string<))
                   (when (or (> (length comp) 1)
                             (let ((info (gethash (first comp) functions-ht)))
                               (and info (fn-info-self-recursive-p info))))
                     (push comp sccs))))))
      (dolist (v names)
        (unless (gethash v indices)
          (strongconnect v))))
    (sort sccs (lambda (a b)
                 (if (/= (length a) (length b))
                     (> (length a) (length b))
                     (string< (first a) (first b)))))))

;;; ------------------------------------------------------------------
;;; Obligation DAG topological sort & transitive closure

(defun topological-sort-obligations (obligations)
  "Return (values bottom-up-order cycle-error-or-nil).
In bottom-up order, every obligation appears after all of its :depends."
  (let ((by-id (make-hash-table :test 'equal))
        (state (make-hash-table :test 'equal)) ; nil = unvisited, :visiting, :done
        (order '())
        (cycle-err nil))
    (dolist (ob obligations)
      (setf (gethash (obligation-id ob) by-id) ob))
    (labels ((visit (id path)
               (let ((st (gethash id state)))
                 (cond
                   ((eq st :done) nil)
                   ((eq st :visiting)
                    (setf cycle-err (format nil "Cycle in obligations: ~{~A~^ -> ~} -> ~A"
                                            (reverse path) id)))
                   (t
                    (setf (gethash id state) :visiting)
                    (let ((ob (gethash id by-id)))
                      (when ob
                        (dolist (dep (obligation-depends ob))
                          (when (gethash dep by-id)
                            (visit dep (cons id path))))))
                    (setf (gethash id state) :done)
                    (push id order))))))
      (dolist (ob obligations)
        (visit (obligation-id ob) nil)))
    (values (nreverse order) cycle-err)))

(defun transitive-depends (ob-id by-id)
  "Return hash-table of all obligation IDs transitively depended on by OB-ID
(including OB-ID itself)."
  (let ((seen (make-hash-table :test 'equal)))
    (labels ((dfs (id)
               (unless (gethash id seen)
                 (setf (gethash id seen) t)
                 (let ((ob (gethash id by-id)))
                   (when ob
                     (dolist (d (obligation-depends ob))
                       (dfs d)))))))
      (dfs ob-id))
    seen))

;;; ------------------------------------------------------------------
;;; Main audit entry point

(defun audit-meta-model (model)
  "Run all Phase 1 static audits on MODEL and return an AUDIT-REPORT."
  (let* ((fns (meta-model-functions model))
         (obs (meta-model-obligations model))
         (missing '())
         (unused '())
         (unknown '())
         (ob-errors '())
         (gaps '())
         (fn-names '()))
    (maphash (lambda (k v) (declare (ignore v)) (push k fn-names)) fns)
    (setf fn-names (sort fn-names #'string<))

    ;; 1. Audit uses: vs. actual KC callees
    (dolist (name fn-names)
      (let* ((info (gethash name fns))
             (actual (fn-info-callees info))
             (declared (fn-info-contract-uses info))
             (miss (remove-if (lambda (c) (member c declared :test #'string=)) actual))
             (unk (remove-if (lambda (u) (or (gethash u fns)
                                             (member u (fn-info-prims info) :test #'string=)))
                             declared))
             (unusd (remove-if (lambda (u)
                                 (or (not (gethash u fns))
                                     (string= u name)
                                     (member u actual :test #'string=)))
                               declared)))
        (when miss (push (cons name miss) missing))
        (when unusd (push (cons name unusd) unused))
        (when unk (push (cons name unk) unknown))))

    ;; 2. Obligation structural validation + DAG sort
    (let ((by-id (make-hash-table :test 'equal))
          (fn->obs (make-hash-table :test 'equal)))
      (dolist (ob obs)
        (let ((id (obligation-id ob)))
          (when (gethash id by-id)
            (push (format nil "Duplicate obligation ID: ~A" id) ob-errors))
          (setf (gethash id by-id) ob)
          (dolist (f (obligation-functions ob))
            (unless (gethash f fns)
              (push (format nil "Obligation ~A references unknown KC function: ~A" id f)
                    ob-errors))
            (push id (gethash f fn->obs)))))
      (dolist (ob obs)
        (dolist (dep (obligation-depends ob))
          (unless (gethash dep by-id)
            (push (format nil "Obligation ~A depends on unknown obligation: ~A"
                          (obligation-id ob) dep)
                  ob-errors)))
        (dolist (mut (obligation-mutual ob))
          (unless (gethash mut by-id)
            (push (format nil "Obligation ~A lists unknown mutual peer: ~A"
                          (obligation-id ob) mut)
                  ob-errors))))
      (multiple-value-bind (order cycle-err) (topological-sort-obligations obs)
        (when cycle-err (push cycle-err ob-errors))

        ;; 3. Cross-obligation call-boundary check
        (dolist (ob obs)
          (let* ((id (obligation-id ob))
                 (allowed (transitive-depends id by-id)))
            (dolist (mut (obligation-mutual ob))
              (setf (gethash mut allowed) t))
            (dolist (f (obligation-functions ob))
              (let ((info (gethash f fns)))
                (when info
                  (dolist (callee (fn-info-callees info))
                    (let ((target-obs (gethash callee fn->obs)))
                      (when (and target-obs
                                 (not (some (lambda (tid) (gethash tid allowed)) target-obs)))
                        (push (list id f callee (first target-obs)) gaps)))))))))

        (make-audit-report
         :function-count (hash-table-count fns)
         :obligation-count (length obs)
         :missing-uses (nreverse missing)
         :unused-uses (nreverse unused)
         :unknown-uses (nreverse unknown)
         :sccs (find-sccs fns)
         :obligation-errors (nreverse ob-errors)
         :obligation-order order
         :cross-obligation-gaps (nreverse gaps))))))

;;; ------------------------------------------------------------------
;;; Report printer

(defun print-audit-report (report &optional (stream *standard-output*))
  (format stream "=== Lean4Lisp Meta-Audit (Phase 1) ===~%")
  (format stream "KC functions:  ~D~%" (audit-report-function-count report))
  (format stream "Obligations:   ~D~%" (audit-report-obligation-count report))
  (let* ((sccs (audit-report-sccs report))
         (mutual (remove-if (lambda (c) (= (length c) 1)) sccs))
         (self-only (remove-if (lambda (c) (> (length c) 1)) sccs)))
    (format stream "Recursion:     ~D mutual SCCs, ~D self-recursive functions~%"
            (length mutual) (length self-only))
    (dolist (c mutual)
      (format stream "  mutual SCC (~D): ~{~A~^, ~}~%" (length c) c)))
  (format stream "~%Obligation bottom-up order:~%  ~{~A~^ -> ~}~%"
          (audit-report-obligation-order report))
  (format stream "~%Obligation structural errors: ~D~%"
          (length (audit-report-obligation-errors report)))
  (dolist (e (audit-report-obligation-errors report))
    (format stream "  ERROR: ~A~%" e))
  (format stream "Cross-obligation dependency gaps: ~D~%"
          (length (audit-report-cross-obligation-gaps report)))
  (dolist (g (audit-report-cross-obligation-gaps report))
    (destructuring-bind (ob fn callee target) g
      (format stream "  GAP: ~A (~A calls ~A in ~A)~%" ob fn callee target)))
  (format stream "~%CONTRACT uses: audit:~%")
  (format stream "  missing from uses: ~D functions~%" (length (audit-report-missing-uses report)))
  (dolist (m (subseq (audit-report-missing-uses report)
                     0 (min 15 (length (audit-report-missing-uses report)))))
    (format stream "    ~A missing: ~{~A~^, ~}~%" (car m) (cdr m)))
  (when (> (length (audit-report-missing-uses report)) 15)
    (format stream "    ... (~D more)~%" (- (length (audit-report-missing-uses report)) 15)))
  (format stream "  unused in uses:    ~D functions~%" (length (audit-report-unused-uses report)))
  (format stream "  unknown in uses:   ~D functions~%" (length (audit-report-unknown-uses report)))
  report)
