;;;; prng.lisp -- deterministic pseudo-random numbers (SplitMix64).
;;;;
;;;; We do not use CL:RANDOM because its sequence is implementation-specific.
;;;; With SplitMix64 a failing property case replays exactly from its seed on
;;;; every platform:  L4L_SEED=<seed> L4L_TEST=<name> make test

(in-package #:lean4lisp.test)

(defstruct (prng (:constructor make-prng (state))) (state 0 :type (unsigned-byte 64)))

(defun next-u64 (g)
  (let* ((s (ldb (byte 64 0) (+ (prng-state g) #x9E3779B97F4A7C15)))
         (z s))
    (setf (prng-state g) s)
    (setf z (ldb (byte 64 0) (* (logxor z (ash z -30)) #xBF58476D1CE4E5B9)))
    (setf z (ldb (byte 64 0) (* (logxor z (ash z -27)) #x94D049BB133111EB)))
    (logxor z (ash z -31))))

(defun rand-below (g n)
  "Uniform-ish integer in [0, N)."
  (mod (next-u64 g) n))

(defun rand-elt (g seq) (elt seq (rand-below g (length seq))))
(defun rand-bool (g &optional (p-num 1) (p-den 2)) (< (rand-below g p-den) p-num))

(defvar *seed* nil)

(defun base-seed ()
  (or *seed*
      (setf *seed* (env-int "L4L_SEED" (mod (get-universal-time) 1000000007)))))

(defmacro for-all ((g &key (cases '(env-int "L4L_CASES" 200))) &body body)
  "Run BODY for many cases with generator G.  On the first failing case,
print the seed and case number so it can be replayed."
  (let ((i (gensym)) (before (gensym)) (seed (gensym)))
    `(let ((,seed (base-seed)))
       (dotimes (,i ,cases)
         (let ((,g (make-prng (ldb (byte 64 0) (+ (* ,seed 1000003) ,i))))
               (,before *failures*))
           (handler-case (progn ,@body)
             (serious-condition (c)
               (%fail "case raised ~A: ~A" (type-of c) c)))
           (when (> *failures* ,before)
             (format t "~&  replay: L4L_SEED=~D L4L_TEST=~A (case ~D)~%"
                     ,seed *current-test* ,i)
             (return)))))))
