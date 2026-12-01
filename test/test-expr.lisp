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

;;; --- DAG walkers (ARCHITECTURE.md ADR-010) [PERF] ------------------

(defun dag-tower (n leaf)
  "e_0 = LEAF, e_{k+1} = app(e_k, e_k).  The tree has 2^(n+1)-1 nodes; the
DAG has n+1."
  (let ((e leaf)) (dotimes (i n e) (setf e (mk-app e e)))))

(deftest expr-dag-walkers-are-linear ()
  ;; Each walker must finish quickly on a tower of height 60 (2^61 tree
  ;; nodes).  Each case does real work: no EQ shortcut, a loose index or a
  ;; free variable at the leaves.
  (let* ((n 60)
         (a0 (ex "a0"))
         (x (fresh-local (nm "x") (ex "A")))
         (start (get-internal-real-time)))
    (check (expr-equal (dag-tower n (ex "a0")) (dag-tower n (ex "a0"))))
    (check (not (expr-equal (dag-tower n (ex "a0")) (dag-tower n (ex "b0")))))
    (check (expr-equal (instantiate1 (dag-tower n (mk-bvar 0)) a0) (dag-tower n (ex "a0"))))
    (check (expr-equal (lift (dag-tower n (mk-bvar 0)) 1) (dag-tower n (mk-bvar 1))))
    (check (expr-equal (abstract1 (dag-tower n x) x) (dag-tower n (mk-bvar 0))))
    (check (expr-equal (expr-instantiate-levels (dag-tower n (ex "(Sort u)"))
                                                (list (cons (nm "u") (level-zero))))
                       (dag-tower n (ex "Prop"))))
    (check (equal (expr-constants (dag-tower n a0)) (list (nm "a0"))))
    (check (= (1+ n) (expr-size (dag-tower n a0))))
    (check (< (- (get-internal-real-time) start) (* 5 internal-time-units-per-second)))))

(deftest expr-dag-memo-respects-offset ()
  ;; One node S occurs at binder offset 0 and at offset 1.  A memo keyed on
  ;; the node alone would give the same result at both places.
  (let* ((s (mk-app (mk-bvar 0) (mk-bvar 1)))
         (e (mk-app s (mk-lam (nm "y") (ex "A") s))))
    ;; instantiate [a0/#0]: off 0: (a0 #0); off 1: (#0 a0)
    (check (expr-equal (instantiate1 e (ex "a0"))
                       (mk-app (mk-app (ex "a0") (mk-bvar 0))
                               (mk-lam (nm "y") (ex "A") (mk-app (mk-bvar 0) (ex "a0"))))))
    ;; lift by 1: off 0: (#1 #2); off 1: (#0 #2)
    (check (expr-equal (lift e 1)
                       (mk-app (mk-app (mk-bvar 1) (mk-bvar 2))
                               (mk-lam (nm "y") (ex "A") (mk-app (mk-bvar 0) (mk-bvar 2)))))))
  (let* ((x (fresh-local (nm "x") (ex "A")))
         (s (mk-app x x))
         (e (mk-app s (mk-lam (nm "y") (ex "A") s))))
    ;; abstract x: off 0: (#0 #0); off 1: (#1 #1)
    (check (expr-equal (abstract1 e x)
                       (mk-app (mk-app (mk-bvar 0) (mk-bvar 0))
                               (mk-lam (nm "y") (ex "A") (mk-app (mk-bvar 1) (mk-bvar 1)))))))
  ;; expr-equal: the shared node S is first equal to S1, then compared with
  ;; S2, which differs.  The stored pair (S, S1) must not answer (S, S2).
  (let ((s (ex "(f a0)")))
    (check (not (expr-equal (mk-app s s) (mk-app (ex "(f a0)") (ex "(f b0)")))))
    (check (expr-equal (mk-app s s) (mk-app (ex "(f a0)") (ex "(f a0)"))))))

(defun %memo-pad (leaf n)
  "A chain of N distinct application nodes over LEAF.  Walked first, it
makes a walker create its memo table (+MEMO-THRESHOLD+, ADR-018)."
  (let ((e leaf))
    (dotimes (i n e) (setf e (mk-app (mk-app (ex "h") e) leaf)))))

(deftest expr-dag-memo-respects-offset-with-table ()
  ;; The cases of EXPR-DAG-MEMO-RESPECTS-OFFSET, after a padding that is
  ;; walked first, so the memo table exists when the shared node is reached.
  (let* ((s (mk-app (mk-bvar 0) (mk-bvar 1)))
         (e (mk-app s (mk-lam (nm "y") (ex "A") s)))
         (padded (mk-app (%memo-pad (mk-bvar 0) 80) e)))
    (check (expr-equal (app-arg (instantiate1 padded (ex "a0")))
                       (mk-app (mk-app (ex "a0") (mk-bvar 0))
                               (mk-lam (nm "y") (ex "A") (mk-app (mk-bvar 0) (ex "a0"))))))
    (check (expr-equal (app-arg (lift padded 1))
                       (mk-app (mk-app (mk-bvar 1) (mk-bvar 2))
                               (mk-lam (nm "y") (ex "A") (mk-app (mk-bvar 0) (mk-bvar 2)))))))
  (let* ((x (fresh-local (nm "x") (ex "A")))
         (s (mk-app x x))
         (e (mk-app s (mk-lam (nm "y") (ex "A") s)))
         (padded (mk-app (%memo-pad x 80) e)))
    (check (expr-equal (app-arg (abstract1 padded x))
                       (mk-app (mk-app (mk-bvar 0) (mk-bvar 0))
                               (mk-lam (nm "y") (ex "A") (mk-app (mk-bvar 1) (mk-bvar 1)))))))
  (let ((s (ex "(f a0)")))
    (check (not (expr-equal (mk-app (mk-app (%memo-pad (ex "a0") 80) s) s)
                            (mk-app (mk-app (%memo-pad (ex "a0") 80) (ex "(f a0)")) (ex "(f b0)")))))
    (check (expr-equal (mk-app (mk-app (%memo-pad (ex "a0") 80) s) s)
                       (mk-app (mk-app (%memo-pad (ex "a0") 80) (ex "(f a0)")) (ex "(f a0)"))))))

(deftest expr-equal-memo-keys-both-nodes ()
  ;; The memo of EXPR-EQUAL must key on both nodes.  P and Q are equal
  ;; copies (not EQ) with more than +MEMO-THRESHOLD+ compound nodes, so the
  ;; table exists and holds P -> Q.  R differs from P only in one universe
  ;; level, which the structural hash ignores (ADR-020), so only the memo
  ;; key can tell R from Q.
  (labels ((chain (lvl n)
             (let ((e (mk-const (nm "c") (list lvl))))
               (dotimes (i n e) (setf e (mk-app (mk-const (nm "f") '()) e))))))
    (let* ((u (mk-param (nm "u"))) (v (mk-param (nm "v")))
           (p (chain u 100)) (q (chain u 100)) (r (chain v 100))
           (g (mk-const (nm "g") '())))
      (check (not (eq p q)))
      (check (= (lean4lisp.kernel::expr-hash p) (lean4lisp.kernel::expr-hash r)))
      (check (expr-equal (mk-app* g p p) (mk-app* g q q)))
      (check (not (expr-equal (mk-app* g p p) (mk-app* g q r)))))))
