;;;; test-expr.lisp -- expressions, binding and substitution.

(in-package #:lean4lisp.test)

(defun recompute-lbr (e)
  "Reference definition of the loose bound variable range."
  (etypecase e
    (bvar (1+ (bvar-index e)))
    ((or fvar sort const nat-lit str-lit) 0)
    (app (max (recompute-lbr (app-fn e)) (recompute-lbr (app-arg e))))
    (binder (max (recompute-lbr (binder-type e)) (max 0 (1- (recompute-lbr (binder-body e))))))
    (let-expr (max (recompute-lbr (let-type e)) (recompute-lbr (let-value e))
                   (max 0 (1- (recompute-lbr (let-body e))))))
    (proj (recompute-lbr (proj-struct e)))))

(defun all-subterms (e)
  (let ((acc '()))
    (labels ((walk (e) (push e acc)
               (typecase e
                 (app (walk (app-fn e)) (walk (app-arg e)))
                 (binder (walk (binder-type e)) (walk (binder-body e)))
                 (let-expr (walk (let-type e)) (walk (let-value e)) (walk (let-body e)))
                 (proj (walk (proj-struct e))))))
      (walk e))
    acc))

(deftest expr-lbr-basic ()
  (check (= 0 (expr-lbr (ex "(fun ((x A)) x)"))))
  (check (= 1 (expr-lbr (mk-bvar 0))))
  (check (= 3 (expr-lbr (mk-app (mk-bvar 2) (mk-bvar 0)))))
  (check (= 1 (expr-lbr (mk-lam (anonymous-name) (ex "A") (mk-bvar 1)))))
  ;; Exactness: no bit-width limit (SOUNDNESS.md R-K-1).
  (check (= (1+ (expt 2 40)) (expr-lbr (mk-bvar (expt 2 40))))))

(deftest expr-lbr-invariant ()
  ;; Invariant E-1 on generated terms and all their subterms.
  (for-all (g :cases 100)
    (let ((e (parse-expr (gen-term g (gen-type g 2) '() 3))))
      (dolist (sub (all-subterms e))
        (check (= (expr-lbr sub) (recompute-lbr sub)))))))

(deftest expr-alpha-equivalence ()
  (check (expr-equal (ex "(fun ((x A)) x)") (ex "(fun ((y A)) y)")))
  (check (expr-equal (ex "(pi ((x A)) (P x))") (ex "(pi ((z A)) (P z))")))
  (check (not (expr-equal (ex "(fun ((x A) (y A)) x)") (ex "(fun ((x A) (y A)) y)")))))

(deftest expr-instantiate ()
  ;; (λy. #1 y)[a0/#0] = λy. a0 y : the substituted value is closed.
  (let ((body (mk-lam (nm "y") (ex "A") (mk-app (mk-bvar 1) (mk-bvar 0)))))
    (check (expr-equal (instantiate1 body (ex "a0"))
                       (ex "(fun ((y A)) (a0 y))")))))

(deftest expr-instantiate-capture-avoidance ()
  ;; Substituting an OPEN value (#0) under a binder must lift it to #1.
  (let* ((body (mk-lam (nm "y") (ex "A") (mk-bvar 1)))   ; λy. #1
         (r (instantiate1 body (mk-bvar 0))))              ; [#0 / #0]
    (check (expr-equal r (mk-lam (nm "y") (ex "A") (mk-bvar 1))))
    (check (= 1 (expr-lbr r))))
  ;; Indices above the substituted range are lowered.
  (check (expr-equal (instantiate1 (mk-bvar 1) (ex "a0")) (mk-bvar 0))))

(deftest expr-abstract-instantiate-roundtrip ()
  ;; Property: abstract1(instantiate1(b, x), x) = b for a fresh x,
  ;; precondition: b has at most one loose index (#0) and contains no x.
  (for-all (g :cases 100)
    (let* ((e (parse-expr (list (s "fun") (list (list (s "z") (s "A")))
                                         (gen-term g "A" (list (cons (s "z") "A")) 3))))
           (body (binder-body e))
           (x (fresh-local (nm "x") (ex "A"))))
      (check (expr-equal (abstract1 (instantiate1 body x) x) body)))))

(deftest expr-level-instantiation ()
  (let ((e (ex "(fun ((A (Sort u))) A)")))
    (check (expr-equal (expr-instantiate-levels e (list (cons (nm "u") (level-of-nat 1))))
                       (ex "(fun ((A (Sort 1))) A)")))))
