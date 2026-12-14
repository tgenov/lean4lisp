;;;; framework.lisp -- a minimal test framework (no third-party dependency).
;;;;
;;;;   (deftest name () body...)      define a test
;;;;   (check form [fmt args...])     assert FORM is true
;;;;   (check-signals type form)      assert FORM signals a condition of TYPE
;;;;   (run-all-tests)                run everything; T iff all pass
;;;;
;;;; Environment variables:
;;;;   L4L_TEST      run only tests whose name contains this substring
;;;;   L4L_SEED      seed for property tests (deterministic replay)
;;;;   L4L_CASES     number of cases per property (default 200)
;;;;   L4L_FAIL_FAST if "1", stop on the first failing check or error

(defpackage #:lean4lisp.test
  (:use #:common-lisp #:lean4lisp.kernel #:lean4lisp)
  (:shadowing-import-from #:lean4lisp.kernel #:open #:sort #:pi)
  (:export #:run-all-tests))

(in-package #:lean4lisp.test)

(defvar *tests* '() "List of (name . function), in definition order (reversed).")
(defvar *failures* 0)
(defvar *checks* 0)
(defvar *current-test* nil)
(defvar *fail-fast* nil)

(defmacro deftest (name () &body body)
  `(progn
     (setf *tests* (cons (cons ',name (lambda () ,@body))
                         (remove ',name *tests* :key #'car)))
     ',name))

(defun %fail (fmt &rest args)
  (incf *failures*)
  (format t "~&  FAIL in ~A: ~?~%" *current-test* fmt args)
  (when *fail-fast* (throw 'fail-fast nil)))

(defmacro check (form &optional fmt &rest args)
  `(progn
     (incf *checks*)
     (unless ,form
       ,(if fmt
            `(%fail ,fmt ,@args)
            `(%fail "~S" ',form)))))

(defmacro check-signals (type form)
  `(progn
     (incf *checks*)
     (handler-case (progn ,form (%fail "expected ~A from ~S" ',type ',form))
       (,type () t)
       (serious-condition (c) (%fail "expected ~A from ~S, got ~A: ~A"
                                     ',type ',form (type-of c) c)))))

(defun env-int (name default)
  (let ((v (uiop:getenv name)))
    (if (and v (plusp (length v))) (parse-integer v) default)))

(defun run-all-tests ()
  (let ((*failures* 0) (*checks* 0) (errors 0)
        (*fail-fast* (equal (uiop:getenv "L4L_FAIL_FAST") "1"))
        (filter (uiop:getenv "L4L_TEST"))
        (start (get-internal-real-time)))
    (catch 'fail-fast
      (dolist (entry (reverse *tests*))
        (let ((*current-test* (car entry)))
          (when (or (null filter) (zerop (length filter))
                    (search (string-upcase filter) (symbol-name (car entry))))
            (handler-case (funcall (cdr entry))
              (serious-condition (c)
                (incf errors)
                (format t "~&  ERROR in ~A: ~A: ~A~%" *current-test* (type-of c) c)
                (when *fail-fast* (throw 'fail-fast nil))))))))
    (format t "~&~D checks, ~D failures, ~D errors (~,2Fs)~%"
            *checks* *failures* errors
            (/ (- (get-internal-real-time) start) internal-time-units-per-second))
    (and (zerop *failures*) (zerop errors))))
