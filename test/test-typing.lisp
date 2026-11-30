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

(deftest typing-unsupported-literal ()
  (let ((d (make-definition-decl (nm "n") '() (ex "A") (mk-nat-lit 5))))
    (let ((v (check-one (fixture-env) d)))
      (check (eq (verdict-status v) :unknown))
      (check (eq (verdict-category v) :unsupported))))
  (let ((d (make-definition-decl (nm "p") '() (ex "A") (mk-proj (nm "Prod") 0 (ex "a0")))))
    (check (eq (verdict-status (check-one (fixture-env) d)) :unknown))))
