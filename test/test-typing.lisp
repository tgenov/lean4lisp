;;;; test-typing.lisp -- typing judgments: valid and invalid.
;;;;
;;;; Each ACCEPT test states a judgment that holds in Lean's type theory.
;;;; Each REJECT test states a judgment that must fail, and why.

(in-package #:lean4lisp.test)

(defmacro accepts (src &rest keys)
  `(let ((v (last-verdict ,src ,@keys)))
     (check (eq (verdict-status v) :accepted)
            "expected ACCEPTED for ~A~%    got ~A ~A: ~A" ,src
            (verdict-status v) (verdict-category v) (verdict-message v))))

(defmacro rejects (src category &rest keys)
  `(let ((v (last-verdict ,src ,@keys)))
     (check (and (eq (verdict-status v) :rejected) (eq (verdict-category v) ,category))
            "expected REJECTED ~A for ~A~%    got ~A ~A: ~A" ,category ,src
            (verdict-status v) (verdict-category v) (verdict-message v))))

(defmacro unknown (src category &rest keys)
  `(let ((v (last-verdict ,src ,@keys)))
     (check (and (eq (verdict-status v) :unknown) (eq (verdict-category v) ,category))
            "expected UNKNOWN ~A for ~A~%    got ~A ~A: ~A" ,category ,src
            (verdict-status v) (verdict-category v) (verdict-message v))))

;;; --- Sorts ---------------------------------------------------------

(deftest typing-sort ()
  ;; ⊢ Sort u : Sort (u+1)
  (check (expr-equal (infer-in (fixture-env) "Prop") (ex "Type")))
  (check (expr-equal (infer-in (fixture-env) "Type") (ex "(Sort 2)")))
  (accepts "(def t1 (u) (Sort (succ u)) (Sort u))")
  ;; Type : Type is false (Girard's paradox guard).
  (rejects "(def bad () Type Type)" :kernel-rule)
  ;; Sort u does not have type Sort u.
  (rejects "(def bad (u) (Sort u) (Sort u))" :kernel-rule))

(deftest typing-universe-scoping ()
  ;; A level parameter must be declared.
  (rejects "(def bad () (Sort (succ u)) (Sort u))" :kernel-rule)
  (rejects "(axiom bad (u) (Sort v))" :kernel-rule))

;;; --- Pi formation, impredicativity ---------------------------------

(deftest typing-pi ()
  ;; Prop is impredicative: (A : Prop) -> A : Prop.
  (check (defeq-p (with-checking-context ((fixture-env) '()) (infer-type (ex "(pi ((p Prop)) p)")))
                  (ex "Prop")))
  ;; (A : Type) -> A : Type 1
  (let ((ty (infer-in (fixture-env) "(pi ((X Type)) X)")))
    (check (with-checking-context ((fixture-env) '()) (defeq-p ty (ex "(Sort 2)")))))
  (accepts "(theorem t () (pi ((p Prop) (h p)) p) (fun ((p Prop) (h p)) h))")
  ;; A : Sort 1 and Prop : Sort 1, so (x : A) -> Prop : Sort (imax 1 1) = Type.
  (accepts "(def t2 () Type (pi ((x A)) Prop))")
  (rejects "(def bad () (Sort 2) (pi ((x A)) Prop))" :kernel-rule)
  ;; (x : A) -> P x : Prop  (imax 1 0 = 0)
  (accepts "(def t3 () Prop (pi ((x A)) (P x)))")
  ;; a domain that is not a type
  (rejects "(def bad () Prop (pi ((x a0)) (P a0)))" :kernel-rule))

(deftest typing-pi-universe-polymorphic ()
  ;; (A : Sort u) -> (B : Sort v) -> Sort (imax u v) ... checked through def types.
  (accepts "(def arrow (u v) (pi ((X (Sort u)) (Y (Sort v))) (Sort (imax u v)))
              (fun ((X (Sort u)) (Y (Sort v))) (-> X Y)))")
  ;; Wrong universe: imax u v is not max u v.
  (rejects "(def bad (u v) (pi ((X (Sort u)) (Y (Sort v))) (Sort (max u v)))
              (fun ((X (Sort u)) (Y (Sort v))) (-> X Y)))" :kernel-rule))

;;; --- Lambda and application ----------------------------------------

(deftest typing-lambda-app ()
  (accepts "(def id (u) (pi ((X (Sort u)) (x X)) X) (fun ((X (Sort u)) (x X)) x))")
  (accepts "(def id (u) (pi ((X (Sort u)) (x X)) X) (fun ((X (Sort u)) (x X)) x))
            (def useid () A ((const id 1) A a0))")
  (accepts "(def comp () (-> A C) (fun ((x A)) (g (f x))))")
  ;; argument of the wrong type
  (rejects "(def bad () B (f b0))" :kernel-rule)
  ;; application of a non-function
  (rejects "(def bad () A (a0 a0))" :kernel-rule)
  ;; result type mismatch
  (rejects "(def bad () C (f a0))" :kernel-rule)
  ;; body refers to the binder at the wrong type
  (rejects "(def bad () (-> A A) (fun ((x A)) (g x)))" :kernel-rule))

(deftest typing-dependent-app ()
  ;; pa : (x : A) -> P x, so pa a0 : P a0
  (accepts "(theorem t () (P a0) (pa a0))")
  (accepts "(theorem t () (P (h a0 a0)) (pa (h a0 a0)))")
  (rejects "(theorem bad () (P a0) (pa (h a0 a0)))" :kernel-rule))

;;; --- Let -----------------------------------------------------------

(deftest typing-let ()
  (accepts "(def t () B (let y A a0 (f y)))")
  ;; let value of the wrong type
  (rejects "(def bad () B (let y A b0 (f y)))" :kernel-rule)
  ;; the let-bound value is visible to conversion (zeta):
  ;; let y : A := a0; pa a0 : P y   requires y ≡ a0
  (accepts "(theorem t () (let y A a0 (P y)) (let y A a0 (pa a0)))"))

;;; --- Conversion ----------------------------------------------------

(deftest typing-conversion-beta ()
  ;; P ((λx. x) a0) ≡ P a0
  (accepts "(theorem t () (P ((fun ((x A)) x) a0)) (pa a0))"))

(deftest typing-conversion-delta ()
  (accepts "(def a1 () A (h a0 a0))
            (theorem t () (P a1) (pa (h a0 a0)))")
  (rejects "(def a1 () A (h a0 a0))
            (theorem bad () (P a1) (pa a0))" :kernel-rule)
  ;; Delta through two definitions of different height.
  (accepts "(def a1 () A (h a0 a0)) (def a2 () A a1)
            (theorem t () (P a2) (pa (h a0 a0)))"))

(deftest typing-conversion-eta ()
  ;; Eta: (λx. f x) ≡ f
  (accepts "(axiom Q () (-> (-> A B) Prop)) (axiom qf () (Q f))
            (theorem t () (Q (fun ((x A)) (f x))) qf)")
  (rejects "(axiom Q () (-> (-> A B) Prop)) (axiom qf () (Q f))
            (axiom f2 () (-> A B))
            (theorem bad () (Q (fun ((x A)) (f2 x))) qf)" :kernel-rule))

;;; --- Proof irrelevance (SPEC §6.1 C-PROOF-IRREL) -------------------

(deftest typing-proof-irrelevance ()
  ;; Two different proofs of P a0 are definitionally equal.
  (accepts "(axiom p1 () (P a0)) (axiom p2 () (P a0))
            (axiom Q () (-> (P a0) Prop)) (axiom q () (Q p1))
            (theorem t () (Q p2) q)")
  ;; The proposition test is level equivalence, not syntax: the type of
  ;; (x : A) -> P x is Sort (imax 1 0), which is Prop.
  (accepts "(theorem t () (pi ((x A)) (P x)) pa)
            (axiom pa2 () (pi ((x A)) (P x)))
            (axiom Q () (-> (pi ((x A)) (P x)) Prop)) (axiom q () (Q pa2))
            (theorem t2 () (Q t) q)")
  ;; Proofs under a binder: (fun x => p1) and (fun x => p2) as proofs of
  ;; A -> P a0.  Binder congruence opens both, then proof irrelevance.
  (accepts "(axiom p1 () (P a0)) (axiom p2 () (P a0))
            (axiom Q () (-> (-> A (P a0)) Prop)) (axiom q () (Q (fun ((x A)) p1)))
            (theorem t () (Q (fun ((x A)) p2)) q)")
  ;; Not a proposition: a0 and (h a0 a0) have type A, and A is not a Prop.
  (rejects "(axiom Q2 () (-> A Prop)) (axiom q () (Q2 a0))
            (theorem bad () (Q2 (h a0 a0)) q)" :kernel-rule)
  ;; Not a proposition: two different types (elements of Prop, not proofs).
  (rejects "(axiom Q3 () (-> Prop Prop)) (axiom q () (Q3 (P a0)))
            (theorem bad () (Q3 (P (h a0 a0))) q)" :kernel-rule))

(deftest typing-proof-irrelevance-needs-same-proposition ()
  ;; pa a0 : P a0 and pa (h a0 a0) : P (h a0 a0).  Both are proofs, but of
  ;; different propositions, so they are not equal.
  (let ((env (fixture-env)))
    (with-checking-context (env '())
      (check (defeq-p (ex "(pa a0)") (ex "(pa a0)")))
      (check (not (defeq-p (ex "(pa a0)") (ex "(pa (h a0 a0))")))))))

;;; --- Conversion cache (SOUNDNESS.md R-CACHE-1) [PERF] --------------

(deftest defeq-cache-key-uses-both-terms ()
  ;; In one context: (a0, a0) is T, then (a0, h a0 a0) must still be NIL.
  (let ((env (fixture-env)) (a (ex "a0")) (b (ex "(h a0 a0)")))
    (with-checking-context (env '())
      (check (defeq-p a a))
      (check (not (defeq-p a b)))
      (check (not (defeq-p b a)))
      (check (defeq-p b b))
      ;; Repeated queries are answered from the cache and must not change.
      (check (not (defeq-p a b)))
      (check (defeq-p a a)))))

(defun church-env ()
  (let ((env (fixture-env)))
    (check-all (decls "(def NatC () (Sort 2) (pi ((X Type)) (-> (-> X X) X X)))
                       (def two () NatC (fun ((X Type) (s (-> X X)) (z X)) (s (s z))))
                       (def add () (-> NatC NatC NatC)
                         (fun ((m NatC) (n NatC) (X Type) (s (-> X X)) (z X)) (m X s (n X s z))))")
               :env env)
    env))

(deftest defeq-cache-hit-and-exhaustion ()
  (let ((env (church-env))
        (lhs (ex "(add two two)"))
        (rhs (ex "(fun ((X Type) (s (-> X X)) (z X)) (s (s (s (s z)))))")))
    (with-checking-context (env '())
      ;; With too little fuel the check signals RESOURCE-EXHAUSTED ...
      (check (eq :exhausted (handler-case (let ((*fuel* 20)) (defeq-p lhs rhs))
                              (resource-exhausted () :exhausted))))
      ;; ... and the cache did not record a NIL: with enough fuel it is T.
      (check (eq t (defeq-p lhs rhs)))
      ;; A repeated query is answered by the cache: it needs one unit of fuel.
      (check (eq t (let ((*fuel* 2)) (defeq-p lhs rhs)))))
    ;; Without the cache the same query needs fuel.
    (with-checking-context (env '())
      (let ((*defeq-cache* nil))
        (check (eq :exhausted (handler-case (let ((*fuel* 2)) (defeq-p lhs rhs))
                                (resource-exhausted () :exhausted))))))))

;;; --- Term tables (ARCHITECTURE.md ADR-040, SOUNDNESS.md R-CACHE-4) -----

(deftest r-cache-4-term-tables-compare-levels ()
  ;; The structural hash ignores levels: Sort 0 and Sort 1, and K.{0} and
  ;; K.{1}, have equal hashes.  A cache that compared its keys by the hash
  ;; alone would answer a query with the entry of the other term.
  (let ((env (make-empty-environment))
        (s0 (mk-sort (level-zero))) (s1 (mk-sort (level-of-nat 1)))
        (k0 (mk-const (nm "K") (list (level-zero))))
        (k1 (mk-const (nm "K") (list (level-of-nat 1)))))
    (add-declaration env (first (decls "(axiom K (u) (Sort u))")))
    (check (= (lean4lisp.kernel::expr-hash s0) (lean4lisp.kernel::expr-hash s1)))
    (check (= (lean4lisp.kernel::expr-hash k0) (lean4lisp.kernel::expr-hash k1)))
    (with-checking-context (env '())
      ;; Conversion cache: (s0, s0) is T, then (s0, s1) and (s1, s0) are NIL.
      (check (defeq-p s0 s0))
      (check (not (defeq-p s0 s1)))
      (check (not (defeq-p s1 s0)))
      (check (defeq-p s1 s1))
      (check (not (defeq-p k0 k1)))
      ;; Inference cache.
      (check (expr-equal (infer-type k0) s0))
      (check (expr-equal (infer-type k1) s1))
      (check (expr-equal (infer-type s0) s1))
      (check (expr-equal (infer-type s1) (mk-sort (level-of-nat 2)))))))

(deftest r-cache-4-term-tables-compare-fvar-ids ()
  ;; Two locals with the same name and other ids are other terms.
  (let ((env (fixture-env)))
    (with-checking-context (env '())
      (let ((x (fresh-local (nm "x") (ex "A")))
            (y (fresh-local (nm "x") (ex "B"))))
        (check (expr-equal (infer-type x) (ex "A")))
        (check (expr-equal (infer-type y) (ex "B")))
        (check (defeq-p x x))
        (check (not (defeq-p x y)))
        (check (not (defeq-p y x)))))))

(deftest term-tables-find-rebuilt-copies ()
  ;; ADR-040: a structurally equal copy of a query (another node, other
  ;; binder names) finds the cache entry, at the cost of one unit of fuel.
  ;; With caches keyed by EQ identity each copy is computed again.
  (let ((env (church-env)))
    (with-checking-context (env '())
      (let ((lhs (ex "(add two two)"))
            (rhs (ex "(fun ((X Type) (s (-> X X)) (z X)) (s (s (s (s z)))))")))
        (check (eq t (defeq-p lhs rhs)))
        (let ((ty (infer-type lhs)) (w (whnf lhs)) (wc (whnf-core lhs))
              (lhs2 (ex "(add two two)"))
              (rhs2 (ex "(fun ((Y Type) (q (-> Y Y)) (w Y)) (q (q (q (q w)))))")))
          (check (not (eq lhs lhs2)))
          (check (not (eq rhs rhs2)))
          (check (eq t (let ((*fuel* 2)) (defeq-p lhs2 rhs2))))
          (check (eq ty (let ((*fuel* 2)) (infer-type lhs2))))
          (check (eq w (let ((*fuel* 2)) (whnf lhs2))))
          (check (eq wc (let ((*fuel* 2)) (whnf-core lhs2)))))))))

(deftest typing-conversion-sort-levels ()
  ;; Sort (max u v) ≡ Sort (max v u)
  (accepts "(def t (u v) (Sort (succ (max u v))) (Sort (max v u)))"))

(deftest typing-church-numerals ()
  (accepts "(def NatC () (Sort 2) (pi ((X Type)) (-> (-> X X) X X)))
            (def two () NatC (fun ((X Type) (s (-> X X)) (z X)) (s (s z))))
            (def add () (-> NatC NatC NatC)
              (fun ((m NatC) (n NatC) (X Type) (s (-> X X)) (z X)) (m X s (n X s z))))
            (axiom R () (-> NatC Prop))
            (axiom r4 () (R (fun ((X Type) (s (-> X X)) (z X)) (s (s (s (s z)))))))
            (theorem t () (R (add two two)) r4)"))

;;; --- Malformed input -----------------------------------------------

(deftest typing-malformed ()
  ;; A loose bound variable in a declaration (arena: loose-bvar-value).
  (let ((d (make-definition-decl (nm "bad") '() (ex "A") (mk-bvar 0))))
    (let ((v (check-one (fixture-env) d)))
      (check (eq (verdict-status v) :rejected))
      (check (eq (verdict-category v) :malformed))
      ;; D-CLOSED itself must detect it (inference would catch it too; this
      ;; pins the explicit check, which the mutant decl-no-closed-check removes).
      (check (search "DECL-CLOSED" (verdict-message v)) "diagnosis: ~A" (verdict-message v))))
  ;; A free variable in input.
  (let* ((x (fresh-local (nm "x") (ex "A")))
         (d (make-definition-decl (nm "bad") '() (ex "A") x)))
    (check (eq (verdict-category (check-one (fixture-env) d)) :malformed))))

;;; --- Unsupported constructs must be UNKNOWN ------------------------

(deftest typing-literal-without-nat ()
  ;; SPEC §4.8 T-NATLIT (Q-11): a literal without a Nat of the shape
  ;; NAT-SHAPE is REJECTED.  Since M2-LIT; before, the verdict was UNKNOWN.
  (let ((d (make-definition-decl (nm "n") '() (ex "A") (mk-nat-lit 5))))
    (let ((v (check-one (fixture-env) d)))
      (check (eq (verdict-status v) :rejected))
      (check (search "NAT-SHAPE" (verdict-message v)))))
  ;; Projections are supported since M3: a projection of a term that is not
  ;; of a structure type is rejected (T-PROJ).
  (let ((d (make-definition-decl (nm "p") '() (ex "A") (mk-proj (nm "Prod") 0 (ex "a0")))))
    (check (eq (verdict-status (check-one (fixture-env) d)) :rejected))))

(deftest defeq-same-constant-equivalent-levels ()
  ;; Two occurrences of one definition, with levels that are equivalent but
  ;; not syntactically equal, and no arguments.  Before the C-CONST branch
  ;; of LAZY-DELTA-STEP, APP-CONGRUENCE-P called DEFEQ-P on the same pair
  ;; again, and the check ended at the depth limit (arena-corpus.md,
  ;; Init.Data.Nat.Gcd, Nat.gcd._unary.eq_def).
  (let ((env (make-empty-environment)))
    (check-all (decls "(def idT (u) (Sort (succ u)) (Sort u))") :env env)
    (with-checking-context (env (list (name-from-string "v")))
      (check (eq t (defeq-p (ex "(const idT (max v v))") (ex "(const idT v)"))))
      (check (not (defeq-p (ex "(const idT (succ v))") (ex "(const idT v)")))))))

(deftest depth-and-rule-stack-restored-after-unwind ()
  ;; ADR-021: WITH-DEPTH and WITH-RULE restore *DEPTH* and *CURRENT-RULES*
  ;; with UNWIND-PROTECT; after a rejection or exhaustion both are as before.
  (let ((env (church-env)))
    (with-checking-context (env (quote ()))
      (check (eq :exhausted (handler-case (let ((*fuel* 20)) (defeq-p (ex "(add two two)") (ex "(add two (add two two))")))
                              (resource-exhausted () :exhausted))))
      (check (zerop lean4lisp.kernel::*depth*))
      (check (null *current-rules*))
      (check (eq :rejected (handler-case (infer-type (ex "(two two)")) (kernel-rejection () :rejected))))
      (check (zerop lean4lisp.kernel::*depth*))
      (check (null *current-rules*)))))

(deftest heap-limit-gives-resource-exhausted ()
  ;; ADR-021: when the after-GC hook finds the live heap above *HEAP-LIMIT*,
  ;; the next tick signals RESOURCE-EXHAUSTED (UNKNOWN, not a crash), and
  ;; clears the flag.
  (let ((env (church-env)))
    (with-checking-context (env (quote ()))
      (let ((*heap-limit* (list 1 1)) (*heap-ceiling* 1) (lean4lisp.kernel::*heap-exceeded* nil)
            (lean4lisp.kernel::*heap-live* nil))
        (note-heap-after-gc)
        (check lean4lisp.kernel::*heap-exceeded*)
        (check (eq :exhausted
                   (handler-case (defeq-p (ex "(add two two)") (ex "(add two (add two two))"))
                     (resource-exhausted (c) (and (search "heap" (princ-to-string c)) :exhausted)))))
        (check (null lean4lisp.kernel::*heap-exceeded*))))))

(deftest heap-pressure-empties-reduction-cache ()
  ;; ADR-020/021: under memory pressure the reduction cache is emptied before
  ;; the next store; results stay the same.
  (let ((env (church-env)))
    (with-checking-context (env (quote ()))
      (let ((r1 (whnf (ex "(add two two)"))))
        (check (plusp (hash-table-count (third *whnf-cache*))))
        (setf lean4lisp.kernel::*heap-pressure* t)
        (let ((r2 (whnf (ex "(add two (add two two))"))))
          (check (null lean4lisp.kernel::*heap-pressure*))
          (check (<= (hash-table-count (third *whnf-cache*)) 2))
          (check (expr-equal r1 (whnf (ex "(add two two)"))))
          (check (expr-p r2)))))))

(deftest heap-limit-confirmed-by-full-collection ()
  ;; ADR-021: a flag from the after-GC hook is checked again after a full
  ;; collection; with the live heap below the ceiling, the check continues.
  (let ((env (church-env)))
    (with-checking-context (env (quote ()))
      (let ((*heap-ceiling* most-positive-fixnum) (lean4lisp.kernel::*heap-exceeded* t)
            (lean4lisp.kernel::*heap-live* nil))
        (check (defeq-p (ex "(add two two)") (ex "(add two two)")))
        (check (eq t (defeq-p (ex "(add (add two two) two)") (ex "(add two (add two two))"))))
        (check (null lean4lisp.kernel::*heap-exceeded*))))))
