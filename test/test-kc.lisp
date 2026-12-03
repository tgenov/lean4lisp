;;;; test-kc.lisp -- KC: the reference interpreter, the compiled path, and the
;;;; KC port of the level decision procedure (kernel/level.kc).
;;;;
;;;; The full differential test against the Python interpreter is
;;;; `make kc-diff` (kc/test/diff.py).  These tests use Lisp only.

(in-package #:lean4lisp.test)

(defun kc-path (rel) (namestring (asdf:system-relative-pathname "lean4lisp" rel)))

(defun kc-both (files fn args &key (fuel 1000000))
  "The §11 results of the reference and the compiled path, as two values."
  (let ((paths (mapcar #'kc-path files)))
    (values (lean4lisp.kc:kc-run-text paths fn args :fuel fuel)
            (lean4lisp.kc:kc-compiled-run-text paths fn args :fuel fuel))))

(deftest kc-programs-agree ()
  ;; A sample of the differential cases, on the two Lisp paths.
  (dolist (c '(("kc/test/programs/arith.kc" "divmod" "-7 2" "(value (Cons -4 (Cons 1 (Nil))))")
               ("kc/test/programs/closures.kc" "wrong-arity" "" "(abort (TypeError) #<closure 2>)")
               ("kc/test/programs/match.kc" "partial" "3" "(abort (MatchFailure) 3)")
               ("kc/test/programs/equal.kc" "eq-closure-second" ""
                "(abort (TypeError) (Cons 1 (Cons #<closure 0> (Nil))))")
               ("kc/test/programs/deep.kc" "count" "100000" "(value 100000)")
               ("kc/test/programs/fuel.kc" "omega" "" "(abort (OutOfFuel) 0)")
               ("kc/test/reject/global-as-value.kc" "main" "" "(static-error)")))
    (multiple-value-bind (ref comp) (kc-both (list (first c)) (second c) (third c))
      (check (string= ref (fourth c)) "~A ~A: reference ~A, want ~A" (first c) (second c) ref (fourth c))
      (check (string= comp (fourth c)) "~A ~A: compiled ~A, want ~A" (first c) (second c) comp (fourth c)))))

(deftest kc-compiled-frames-are-per-function ()
  ;; WP-KC-INIT: the compiled path gives each global function its own frame
  ;; size.  With every global in one LABELS form (one SBCL component), every
  ;; function had the frame of the largest one: about 3.9 KB per call in
  ;; the kernel.  Here a small non-tail recursion (rec) shares the program
  ;; with a function that keeps 200 values live across calls (big); the
  ;; leaf calls a host closure that records the stack pointer.  The bytes
  ;; per level of rec must stay small (measured 2026-12-03, SBCL 2.6.11:
  ;; 40 bytes; 1616 bytes with one LABELS form).
  (let* ((n 200)
         (src (format nil "(define (id x) x)~%(define (rec n f) (if (= n 0) (call f 0) (+ 1 (rec (- n 1) f))))~%(define (big) ~{(let x~D (id ~:*~D) ~}(list~{ x~D~})~A)~%"
                      (loop for i below n collect i) (loop for i below n collect i)
                      (make-string n :initial-element #\))))
         (sp 0)
         (probe (lean4lisp.kc::make-cfn :params '(x)
                                        :fn (lambda (x) (declare (ignore x))
                                              (setf sp (sb-sys:sap-int (sb-vm::current-sp))) 0))))
    (uiop:with-temporary-file (:pathname path :type "kc" :stream out)
      (write-string src out)
      (finish-output out)
      (let* ((comp (lean4lisp.kc:kc-compile-program (list (namestring path))))
             (depth (lambda (k)
                      (check (equal (lean4lisp.kc:kc-compiled-run comp "rec" (list k probe)) (list :value k)))
                      sp))
             (bytes (/ (- (funcall depth 0) (funcall depth 1000)) 1000.0)))
        (check (eq (first (lean4lisp.kc:kc-compiled-run comp "big" '())) :value))
        (check (< 0 bytes 512) "~,1F bytes of control stack per call" bytes)))))

(deftest kc-fuel-boundary ()
  ;; C-9: (loop 10) needs exactly 11 units on both paths.
  (dolist (fuel '(10 11))
    (multiple-value-bind (ref comp) (kc-both '("kc/test/programs/fuel.kc") "loop" "10" :fuel fuel)
      (check (string= ref comp) "fuel ~D: ~A vs ~A" fuel ref comp)
      (check (string= ref (if (= fuel 11) "(value 0)" "(abort (OutOfFuel) 0)"))))))

;;; ------------------------------------------------------------------
;;; Level port: CL level structs -> KC values (calculus.md §6 names).

(defun kc-con (name &rest fields) (coerce (cons (lean4lisp.kc:kc-sym name) fields) 'simple-vector))

(defun name->kc (n)
  (cond ((eq n (anonymous-name)) (kc-con "Anon"))
        ((stringp (name-component n))
         (kc-con "Str" (name->kc (name-prefix n))
                 (lean4lisp.kc:kc-list (map 'list #'char-code (name-component n)))))
        (t (kc-con "Num" (name->kc (name-prefix n)) (name-component n)))))

(defun level->kc (l)
  (cond ((level-zero-p l) (kc-con "Zero"))
        ((level-succ-p l) (kc-con "Succ" (level->kc (level-succ-of l))))
        ((level-max-p l) (kc-con "Max" (level->kc (level-lhs l)) (level->kc (level-rhs l))))
        ((level-imax-p l) (kc-con "IMax" (level->kc (level-lhs l)) (level->kc (level-rhs l))))
        (t (kc-con "Param" (name->kc (level-param-name l))))))

(defvar *kc-level-ref* nil)
(defvar *kc-level-compiled* nil)

(defun kc-level-programs ()
  (unless *kc-level-ref*
    (let ((files (list (kc-path "kernel/level.kc"))))
      (setf *kc-level-ref* (lean4lisp.kc:kc-load-program files)
            *kc-level-compiled* (lean4lisp.kc:kc-compile-program files))))
  (values *kc-level-ref* *kc-level-compiled*))

(defun kc-bool-result (r)
  "T or NIL for a result (:value (True|False)); :ERROR for anything else."
  (if (and (eq (first r) :value) (simple-vector-p (second r)))
      (let ((c (symbol-name (svref (second r) 0))))
        (cond ((string= c "True") t) ((string= c "False") nil) (t :error)))
      :error))

(defun kc-level<= (a b)
  "level<= of kernel/level.kc on both KC paths, as two values."
  (multiple-value-bind (ref comp) (kc-level-programs)
    (let ((args (list (level->kc a) (level->kc b))))
      (values (kc-bool-result (lean4lisp.kc:kc-run ref "level<=" args))
              (kc-bool-result (lean4lisp.kc:kc-compiled-run comp "level<=" args))))))

(deftest kc-level-known-cases ()
  (dolist (c '(("u" "(max u v)" t) ("1" "u" nil) ("(imax u v)" "(max u v)" t)
               ("(max u v)" "(imax u v)" nil) ("u" "(imax u v)" nil) ("u" "(imax u (succ v))" t)))
    (multiple-value-bind (ref comp) (kc-level<= (lv (first c)) (lv (second c)))
      (check (eq ref (third c)) "KC reference level<= ~A ~A = ~A" (first c) (second c) ref)
      (check (eq comp (third c)) "KC compiled level<= ~A ~A = ~A" (first c) (second c) comp))))

(deftest kc-level-agrees-with-cl-kernel ()
  ;; Property: the KC port (reference and compiled) gives the same answer as
  ;; the CL kernel's LEVEL<= on random level pairs.  Precondition: none.
  (for-all (g)
    (let* ((a (gen-level g 4)) (b (gen-level g 4)) (want (level<= a b)))
      (multiple-value-bind (ref comp) (kc-level<= a b)
        (check (and (eq ref want) (eq comp want))
               "level<= ~A ~A: CL ~A, KC reference ~A, KC compiled ~A"
               (level-to-string a) (level-to-string b) want ref comp)))))
