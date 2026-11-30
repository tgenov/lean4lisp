;;;; test-decl.lisp -- declaration checks and the environment.

(in-package #:lean4lisp.test)

(deftest decl-fresh-name ()
  (rejects "(axiom A () Type)" :kernel-rule)          ; A is in the fixture
  (rejects "(axiom X () Type) (axiom X () Type)" :kernel-rule))

(deftest decl-duplicate-universe-params ()
  (rejects "(axiom bad (u u) (Sort u))" :kernel-rule))

(deftest decl-constant-level-arity ()
  ;; arena: const-level-arity / constlevels
  (rejects "(def id (u) (pi ((X (Sort u)) (x X)) X) (fun ((X (Sort u)) (x X)) x))
            (def bad () A ((const id) A a0))" :kernel-rule)
  (rejects "(def id (u) (pi ((X (Sort u)) (x X)) X) (fun ((X (Sort u)) (x X)) x))
            (def bad () A ((const id 1 1) A a0))" :kernel-rule)
  ;; levels of a constant must be well scoped
  (rejects "(def id (u) (pi ((X (Sort u)) (x X)) X) (fun ((X (Sort u)) (x X)) x))
            (def bad () A ((const id v) A a0))" :kernel-rule))

(deftest decl-unknown-constant ()
  (rejects "(def bad () A nonexistent)" :kernel-rule))

(deftest decl-theorem-must-be-prop ()
  (rejects "(theorem bad () A a0)" :kernel-rule)
  ;; Mirror of arena tutorial bad_decl nonPropThm: type Sort 0 is not a Prop.
  (rejects "(theorem nonPropThm () Prop (pi ((p Prop)) p))" :kernel-rule)
  (accepts "(theorem t () (P a0) (pa a0))"))

(deftest decl-axiom-type-must-be-type ()
  (rejects "(axiom bad () a0)" :kernel-rule))

(deftest decl-case-sensitivity-regression ()
  ;; SOUNDNESS.md R-CL-2: Foo and foo are different constants.
  (accepts "(axiom Foo () Prop) (axiom foo () Prop) (axiom hFoo () Foo)
            (theorem t () Foo hFoo)")
  (rejects "(axiom Foo () Prop) (axiom foo () Prop) (axiom hFoo () Foo)
            (theorem bad () foo hFoo)" :kernel-rule))

(deftest decl-environment-monotone ()
  ;; Property: environment extension preserves established judgments.
  ;; Precondition: the extension adds fresh names only.
  (for-all (g :cases 50)
    (let* ((env (fixture-env))
           (ty (gen-type g 2))
           (term (parse-expr (gen-term g ty '() 3)))
           (before (with-checking-context (env '()) (infer-type term))))
      (add-declaration env (make-axiom-decl (nm (format nil "extra~D" (rand-below g 1000)))
                                            '() (ex "Type")))
      (let ((after (with-checking-context (env '()) (infer-type term))))
        (check (expr-equal before after))))))

(deftest decl-axiom-tracking ()
  (let ((v (last-verdict "(axiom ax () (P a0)) (theorem t1 () (P a0) ax) (theorem t2 () (P a0) t1)")))
    (check (eq (verdict-status v) :accepted))
    ;; transitive: t2 -> t1 -> ax, plus the fixture axioms used in the type
    (check (member (nm "ax") (verdict-axioms v)))
    (check (member (nm "P") (verdict-axioms v)))
    (check (member (nm "a0") (verdict-axioms v)))))

(deftest decl-axiom-policy ()
  (let ((policy (make-axiom-policy :allowed (mapcar #'nm '("A" "B" "C" "a0" "b0" "c0" "f" "g" "h" "P" "pa")))))
    (accepts "(theorem t () (P a0) (pa a0))" :policy policy)
    (rejects "(axiom cheat () (P a0)) (theorem t () (P a0) cheat)" :axiom-policy :policy policy)
    ;; Dependents of a policy violation also violate the policy.
    (let ((vs (run-src "(axiom cheat () (P a0)) (theorem t () (P a0) cheat) (theorem t2 () (P a0) t)"
                       :policy policy)))
      (check (every (lambda (v) (eq (verdict-status v) :rejected)) vs)))))

(deftest decl-theorems-do-not-unfold ()
  ;; Open question Q-3: theorem values are not unfolded by delta.  This test
  ;; records current behaviour; it is a completeness limit, not a soundness one.
  (rejects "(theorem t () (P a0) (pa a0))
            (axiom Q () (-> (P a0) Prop)) (axiom q () (Q (pa a0)))
            (theorem t2 () (Q t) q)" :kernel-rule))
