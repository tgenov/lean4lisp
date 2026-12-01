;;;; kc/test/level-bench.lisp -- agreement and speed of level<= on four paths.
;;;;
;;;; Usage: sbcl --script kc/test/level-bench.lisp [N] [SEED]
;;;; It generates N random level pairs (test/gen.lisp GEN-LEVEL, depth 4) and
;;;; decides level<= for all of them on:
;;;;   (i) the CL kernel, (ii) KC compiled, (iii) the KC CL reference
;;;;   interpreter, (iv) the KC Python reference interpreter.
;;;; All four answer lists must be equal.  The times are evaluation times
;;;; only: loading and compiling are reported separately.

(load (merge-pathnames "../../scripts/sbcl-env.lisp" *load-truename*))
(asdf:load-system "lean4lisp/test" :verbose nil)

(in-package #:lean4lisp.test)

(defun now () (/ (get-internal-real-time) internal-time-units-per-second))

(defun timed (fn &optional (min-seconds 0.5))
  "Run FN repeatedly for at least MIN-SECONDS.  Return its value and the mean time."
  (let ((start (now)) (runs 0) (value nil))
    (loop do (setf value (funcall fn)) (incf runs)
          until (>= (- (now) start) min-seconds))
    (values value (/ (- (now) start) runs))))

(defun bench-main (n seed)
  (let* ((g (make-prng seed))
         (pairs (loop repeat n collect (cons (gen-level g 4) (gen-level g 4))))
         (kc-pairs (lean4lisp.kc:kc-list (loop for (a . b) in pairs
                                               collect (kc-con "MkPair" (level->kc a) (level->kc b)))))
         (files (list (kc-path "kernel/level.kc") (kc-path "kc/test/programs/level-batch.kc")))
         (args-file (format nil "~A/kc-level-bench-args.txt" (string-right-trim "/" (or (uiop:getenv "TMPDIR") "/tmp"))))
         (results '()))
    (with-open-file (out args-file :direction :output :if-exists :supersede :external-format :utf-8)
      (lean4lisp.kc:kc-print-value kc-pairs out))
    (multiple-value-bind (cl-answers cl-time)
        (timed (lambda () (mapcar (lambda (p) (level<= (car p) (cdr p))) pairs)))
      (let* ((want (lean4lisp.kc:kc-result-string
                    (list :value (lean4lisp.kc:kc-list (mapcar (lambda (b) (kc-con (if b "True" "False")))
                                                               cl-answers)))))
             (t0 (now)) (ref (lean4lisp.kc:kc-load-program files))
             (t1 (now)) (comp (lean4lisp.kc:kc-compile-program files)) (t2 (now)))
        (push (list "CL kernel (src/kernel/level.lisp)" cl-time want 0) results)
        (multiple-value-bind (r tm) (timed (lambda () (lean4lisp.kc:kc-compiled-run comp "level<=-batch" (list kc-pairs))))
          (push (list "KC compiled (kc/compile.lisp)" tm (lean4lisp.kc:kc-result-string r) (- t2 t1)) results))
        (multiple-value-bind (r tm) (timed (lambda () (lean4lisp.kc:kc-run ref "level<=-batch" (list kc-pairs))) 2)
          (push (list "KC reference, CL (interp.lisp)" tm (lean4lisp.kc:kc-result-string r) (- t1 t0)) results))
        (let ((p0 (now)))
          (multiple-value-bind (stdout stderr)
              (uiop:run-program (list "python3" "-I" (kc-path "kc/ref/interp.py")
                                      (first files) (second files) "--call" "level<=-batch"
                                      "--args-file" args-file "--time")
                                :output :string :error-output :string :ignore-error-status t)
            (let* ((pos (search "eval-seconds " stderr))
                   (secs (if pos (let ((*read-default-float-format* 'double-float))
                                   (read-from-string stderr t nil :start (+ pos 13)))
                             -1)))
              (push (list "KC reference, Python (interp.py)" secs (string-trim '(#\Newline) stdout)
                          (- (now) p0 secs))
                    results))))
        (setf results (nreverse results))
        (format t "~&level<= on ~D random pairs (seed ~D, gen-level depth 4)~%" n seed)
        (format t "~&~36A ~14A ~10A ~12A ~A~%" "path" "eval time" "slowdown" "setup" "agrees")
        (let ((ok t))
          (dolist (r results)
            (let ((agrees (string= (third r) want)))
              (unless agrees (setf ok nil))
              (format t "~36A ~11,6Fs ~9,1Fx ~10,3Fs ~A~%"
                      (first r) (second r) (/ (second r) cl-time) (fourth r) (if agrees "yes" "NO"))))
          ok)))))

(sb-ext:exit :code (if (lean4lisp.kc:kc-call-with-large-stack
                        (lambda ()
                          (bench-main (parse-integer (or (second sb-ext:*posix-argv*) "200"))
                                      (parse-integer (or (third sb-ext:*posix-argv*) "1")))))
                       0 1))
