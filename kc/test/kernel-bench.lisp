;;;; kc/test/kernel-bench.lisp -- agreement and speed of the three kernel
;;;; engines (cl, kc, kc-ref) on real inputs.
;;;;
;;;; Usage: sbcl --script kc/test/kernel-bench.lisp [ARENA-DIR [SKIP-SUBSTRING]]
;;;; Part 1: the unit test corpus (test/test-kc-kernel.lisp UNIT-CORPUS).
;;;; Part 2: every NDJSON file under ARENA-DIR whose path does not contain
;;;;         SKIP-SUBSTRING (default "perf/magma").  Each file is read once;
;;;;         then each engine checks all its items.
;;;; Times are kernel times only: reading is excluded.  Unit corpus times are
;;;; the mean of 20 runs and arena times the mean of 10 runs, because most
;;;; inputs take about a millisecond.  Each declaration must
;;;; get the same status and category from every engine (resource results
;;;; are counted, not compared).  The script prints one table and exits 1
;;;; on any difference.

(load (merge-pathnames "../../scripts/sbcl-env.lisp" *load-truename*))
(asdf:load-system "lean4lisp/test" :verbose nil)

(in-package #:lean4lisp.test)

(defparameter *engines* '(:cl :kc :kc-ref))

(defun seconds-since (start)
  (/ (- (get-internal-real-time) start) internal-time-units-per-second))

(defvar *repeat* 1 "Each measurement runs this many times; the time is the mean.")

(defun time-engine (engine items &optional (policy (make-axiom-policy)))
  "The verdicts of ENGINE on ITEMS and the mean kernel time in seconds."
  (let ((start (get-internal-real-time)) (vs nil))
    (dotimes (i *repeat*)
      (setf vs (check-all items :env (make-empty-environment) :policy policy :engine engine)))
    (values vs (/ (seconds-since start) *repeat*))))

(defvar *differences* 0)
(defvar *decided* 0)

(defun compare-all (label results)
  "RESULTS: list of (engine verdicts).  Count differences against :cl."
  (let ((base (second (first results))))
    (dolist (r (rest results))
      (loop for a in base for b in (second r)
            unless (or (eq (verdict-category a) :resource) (eq (verdict-category b) :resource)
                       (equal (verdict-key a) (verdict-key b)))
              do (incf *differences*)
                 (format t "DIFFERENCE ~A ~A: cl ~S, ~A ~S (~A)~%" label
                         (and (verdict-name a) (name-to-string (verdict-name a)))
                         (verdict-key a) (first r) (verdict-key b) (verdict-message b))))))

(defun bench-items (label items totals)
  (let ((results (mapcar (lambda (e)
                           (multiple-value-bind (vs secs) (time-engine e items)
                             (incf (getf (car totals) e 0) secs)
                             (list e vs secs)))
                         *engines*)))
    (compare-all label results)
    results))

(defun read-ndjson (path)
  (handler-case (with-open-file (in path :external-format :utf-8) (read-export in))
    (serious-condition () nil)))

(defun report (title totals n)
  (let ((cl (getf (car totals) :cl 0)))
    (format t "~&~A (~D inputs)~%" title n)
    (dolist (e *engines*)
      (let ((secs (getf (car totals) e 0)))
        (format t "  ~8A ~10,3Fms  x~,1F~%" (string-downcase (symbol-name e)) (* 1000 secs)
                (if (plusp cl) (/ secs cl) 0))))))

(defun bench-main (arena skip)
  ;; Part 1: unit corpus.
  (let ((totals (list '())) (calls (first (unit-corpus))) (*repeat* 20))
    (dolist (c calls)
      (bench-items (car c) (append (fixture-decls) (decls (car c))) totals))
    (report "unit test corpus" totals (length calls)))
  ;; Part 2: arena.
  (when arena
    (let* ((totals (list '())) (decided-totals (list '())) (n 0) (nd 0) (*repeat* 10)
           (paths (cl:sort (mapcar #'namestring
                                (directory (merge-pathnames
                                            (make-pathname :directory '(:relative :wild-inferiors)
                                                           :name :wild :type "ndjson")
                                            (uiop:ensure-directory-pathname arena))))
                        #'string<)))
      (dolist (p paths)
        (unless (search skip p)
          (let ((items (read-ndjson p)))
            (when items
              (incf n)
              (let* ((results (bench-items p items totals))
                     (cl-status (aggregate-status (second (first results)))))
                ;; "Decided by the CL kernel": the file status is not UNKNOWN.
                (unless (eq cl-status :unknown)
                  (incf nd)
                  (dolist (r results) (incf (getf (car decided-totals) (first r) 0) (third r)))))))))
      (report "arena, all readable files" totals n)
      (report "arena, files decided by the CL kernel" decided-totals nd)))
  (format t "~D differences~%" *differences*)
  (sb-ext:exit :code (if (zerop *differences*) 0 1)))

(lean4lisp:call-with-large-stack
 (lambda ()
   (bench-main (second sb-ext:*posix-argv*) (or (third sb-ext:*posix-argv*) "perf/magma"))))
