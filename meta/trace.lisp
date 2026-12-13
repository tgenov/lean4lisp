;;;; meta/trace.lisp -- compiled rule-coverage and derivation tracer for KC.
;;;;
;;;; Reuses lean4lisp.kc::translate and memo-form without modifying kc/compile.lisp
;;;; or the TCB.  Instruments selected (or all) KC global functions with exact
;;;; call counters, SPEC rule-tag coverage (from ;; CONTRACT rule:), and optional
;;;; bounded call/return/abort derivation events.

(in-package #:lean4lisp.meta)

(defstruct trace-state
  (call-counts (make-hash-table :test 'equal) :type hash-table)
  (record-events-p nil :type boolean)
  (max-events 2000 :type integer)
  (event-count 0 :type integer)
  (depth 0 :type integer)
  (events nil :type list))

(defstruct trace-report
  (call-counts nil :type hash-table)  ; fn-name -> integer
  (rule-counts nil :type hash-table)  ; SPEC rule tag -> integer
  (events nil :type list)             ; chronological list of (:enter depth fn) / (:exit depth fn)
  (total-calls 0 :type integer))

(defvar *active-trace* nil
  "Bound dynamically during KC-TRACED-RUN.")

(defun %trace-enter (name)
  (let ((st *active-trace*))
    (when st
      (incf (gethash name (trace-state-call-counts st) 0))
      (when (and (trace-state-record-events-p st)
                 (< (trace-state-event-count st) (trace-state-max-events st)))
        (push (list :enter (trace-state-depth st) name) (trace-state-events st))
        (incf (trace-state-event-count st)))
      (incf (trace-state-depth st)))))

(defun %trace-exit (name)
  (let ((st *active-trace*))
    (when st
      (decf (trace-state-depth st))
      (when (and (trace-state-record-events-p st)
                 (< (trace-state-event-count st) (trace-state-max-events st)))
        (push (list :exit (trace-state-depth st) name) (trace-state-events st))
        (incf (trace-state-event-count st))))))

(defun kc-compile-traced (pathnames &key trace-functions)
  "Compile KC PATHNAMES using kc/compile.lisp's translator, adding tracing
hooks to TRACE-FUNCTIONS (list of string names; NIL means trace all globals).
Returns a compiled program compatible with KC-TRACED-RUN."
  (let* ((table (lean4lisp.kc:kc-load-program pathnames))
         (globals '())
         (fnames '()))
    (maphash (lambda (g info)
               (when (eq (car info) :global) (push (cons g info) globals)))
             table)
    (dolist (g globals)
      (push (cons (car g) (make-symbol (symbol-name (car g)))) fnames))
    (let* ((fns (make-hash-table :test 'equal))
           (nmemo (count-if #'fifth globals))
           (ms (lean4lisp.kc::make-mstate
                (coerce (loop repeat nmemo collect (lean4lisp.kc::make-otab))
                        'simple-vector)))
           (i -1))
      (sb-ext:restrict-compiler-policy 'safety 1)
      (loop for (g nil params body memo) in globals
            for gname = (symbol-name g)
            for fname = (cdr (assoc g fnames))
            for traced-p = (or (null trace-functions)
                               (member gname trace-functions :test #'string=))
            for core = (if memo
                           (lean4lisp.kc::memo-form
                            ms (incf i) params (lean4lisp.kc::translate body fnames))
                           (lean4lisp.kc::translate body fnames))
            for wrapped = (if traced-p
                              `(progn
                                 (%trace-enter ,gname)
                                 (unwind-protect ,core
                                   (%trace-exit ,gname)))
                              core)
            for form = `(sb-int:named-lambda ,fname ,params
                          (declare (optimize (safety 1) (speed 1) (debug 0))
                                   (sb-ext:muffle-conditions sb-ext:compiler-note)
                                   (ignorable ,@params))
                          (lean4lisp.kc::tick)
                          ,wrapped)
            do (setf (fdefinition fname)
                     (handler-bind ((style-warning #'muffle-warning))
                       (compile nil form)))
               (setf (gethash gname fns) (fdefinition fname)))
      (lean4lisp.kc::make-cprog table fns ms))))

(defun build-rule-counts (call-counts model)
  "Aggregate function CALL-COUNTS into SPEC rule-tag counts using MODEL's
CONTRACT rule: annotations."
  (let ((rules (make-hash-table :test 'equal)))
    (when model
      (let ((fns (meta-model-functions model)))
        (maphash (lambda (fn-name count)
                   (let ((info (gethash fn-name fns)))
                     (when info
                       (dolist (tag (fn-info-contract-rules info))
                         (incf (gethash tag rules 0) count)))))
                 call-counts)))
    rules))

(defun kc-traced-run (cprog name args &key (fuel lean4lisp.kc:*default-fuel*)
                                           model
                                           (record-events nil)
                                           (max-events 2000))
  "Run traced compiled KC program CPROG on NAME and ARGS.
Returns (values result fuel-used trace-report)."
  (let ((*active-trace* (make-trace-state :record-events-p record-events
                                          :max-events max-events)))
    (multiple-value-bind (res used)
        (lean4lisp.kc:kc-compiled-run cprog name args :fuel fuel)
      (let ((total 0))
        (maphash (lambda (k v) (declare (ignore k)) (incf total v))
                 (trace-state-call-counts *active-trace*))
        (values res used
                (make-trace-report
                 :call-counts (trace-state-call-counts *active-trace*)
                 :rule-counts (build-rule-counts
                               (trace-state-call-counts *active-trace*)
                               model)
                 :events (nreverse (trace-state-events *active-trace*))
                 :total-calls total))))))

(defun print-trace-report (report &optional (stream *standard-output*) (top-n 15))
  (format stream "=== KC Trace Report (total traced calls: ~D) ===~%"
          (trace-report-total-calls report))
  (let ((pairs '()))
    (maphash (lambda (k v) (push (cons k v) pairs)) (trace-report-call-counts report))
    (setf pairs (sort pairs #'> :key #'cdr))
    (format stream "Top functions:~%")
    (dolist (p (subseq pairs 0 (min top-n (length pairs))))
      (format stream "  ~8D  ~A~%" (cdr p) (car p))))
  (when (plusp (hash-table-count (trace-report-rule-counts report)))
    (let ((rpairs '()))
      (maphash (lambda (k v) (push (cons k v) rpairs)) (trace-report-rule-counts report))
      (setf rpairs (sort rpairs #'> :key #'cdr))
      (format stream "Top SPEC/contract rules:~%")
      (dolist (p (subseq rpairs 0 (min top-n (length rpairs))))
        (format stream "  ~8D  ~A~%" (cdr p) (car p)))))
  report)
