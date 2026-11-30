;;;; test-properties.lisp -- generative and metamorphic properties.
;;;;
;;;; Every property states its precondition.  "Well-typed" means: produced
;;;; by GEN-TERM, whose typing discipline is independent of the kernel.

(in-package #:lean4lisp.test)

(defun infer-closed (env e)
  (with-checking-context (env '()) (infer-type e)))

(defun defeq-closed (env a b)
  (with-checking-context (env '()) (defeq-p a b)))

(deftest prop-generated-terms-are-accepted ()
  ;; Completeness on the simply typed fragment.
  ;; Precondition: TERM is well-typed with simple type TY.
  (let ((env (fixture-env)))
    (for-all (g)
      (let* ((ty (gen-type g 2))
             (form (gen-term g ty '() 4))
             (term (parse-expr form))
             (inferred (infer-closed env term)))
        (check (defeq-closed env inferred (parse-expr (type->surface ty)))
               "~S : inferred ~A, expected ~S" form (expr-to-string inferred) ty)))))

(deftest prop-ill-typed-terms-are-rejected ()
  ;; Soundness on the mutant set.
  ;; Precondition: the fixture has distinct base-type axioms and no
  ;; definitions, so distinct simple types are not convertible.
  (let ((env (fixture-env)))
    (for-all (g)
      (multiple-value-bind (form why) (gen-ill-typed g 2)
        (let ((outcome (handler-case (progn (infer-closed env (parse-expr form)) :accepted)
                         (kernel-rejection () :rejected))))
          (check (eq outcome :rejected) "~A not rejected: ~S" why form))))))

(deftest prop-defeq-reflexive-symmetric ()
  ;; Precondition: A and B are well-typed with the same simple type.
  (let ((env (fixture-env)))
    (for-all (g)
      (let* ((ty (gen-type g 1))
             (a (parse-expr (gen-term g ty '() 3)))
             (b (parse-expr (gen-term g ty '() 3))))
        (check (defeq-closed env a a))
        (check (eq (defeq-closed env a b) (defeq-closed env b a))
               "asymmetric: ~A vs ~A" (expr-to-string a) (expr-to-string b))))))

(deftest prop-type-preservation-under-whnf ()
  ;; Subject reduction for beta/zeta/delta at the head.
  ;; Precondition: TERM is well-typed.
  (let ((env (fixture-env)))
    (for-all (g)
      (let* ((ty (gen-type g 2))
             (term (parse-expr (gen-term g ty '() 4)))
             (reduct (with-checking-context (env '()) (whnf term))))
        (check (defeq-closed env (infer-closed env term) (infer-closed env reduct))
               "type changed under whnf: ~A ~~> ~A" (expr-to-string term) (expr-to-string reduct))
        (check (defeq-closed env term reduct))))))

(deftest prop-alpha-renaming-invariance ()
  ;; Metamorphic: renaming every bound variable gives an EXPR-EQUAL term.
  (for-all (g :cases 100)
    (let* ((form (gen-term g (gen-type g 2) '() 3))
           (renamed (rename-vars form)))
      (check (expr-equal (parse-expr form) (parse-expr renamed))))))

(defun rename-vars (form)
  (cond ((and (symbolp form) (> (length (symbol-name form)) 1)
              (char= (char (symbol-name form) 0) #\x)
              (every #'digit-char-p (subseq (symbol-name form) 1)))
         (s (concatenate 'string "y" (subseq (symbol-name form) 1))))
        ((consp form) (mapcar #'rename-vars form))
        (t form)))

(deftest prop-surface-roundtrip-closed ()
  ;; Every generated closed term parses to a closed expression.
  (for-all (g :cases 100)
    (check (expr-closed-p (parse-expr (gen-term g (gen-type g 2) '() 3))))))
