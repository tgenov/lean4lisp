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

;; Q-3: theorems unfold since M3.  See decl-theorems-unfold in
;; test-inductive.lisp (it needs an inductive type to observe the unfolding).

;;; --- Opaque declarations (SPEC §7.5 D-OPAQUE) ----------------------

(deftest decl-opaque ()
  (accepts "(opaque c () A a0)")
  (accepts "(opaque idc (u) (pi ((X (Sort u)) (x X)) X) (fun ((X (Sort u)) (x X)) x))
            (def useid () A ((const idc 1) A a0))")
  ;; The value is checked against the type.
  (rejects "(opaque c () A b0)" :kernel-rule)
  ;; The type must be a type.
  (rejects "(opaque c () a0 a0)" :kernel-rule)
  ;; The type must be well typed, even when it reduces to the value's type:
  ;; ((fun (x : A) => B) b0) beta-reduces to B, but b0 is not an A.
  (rejects "(opaque c () ((fun ((x A)) B) b0) b0)" :kernel-rule)
  ;; The value is closed.
  (let ((v (check-one (fixture-env) (make-opaque-decl (nm "c") '() (ex "A") (mk-bvar 0)))))
    (check (eq (verdict-category v) :malformed)))
  ;; An opaque constant adds no equation.  The type A is not a Prop, so
  ;; proof irrelevance cannot equate c and a0.
  (rejects "(opaque c () A a0) (theorem bad () (P c) (pa a0))" :kernel-rule)
  (let ((env (fixture-env)))
    (check-all (decls "(opaque c () A a0)") :env env)
    (let ((cc (ex "c")))
      (check (eq cc (with-checking-context (env '()) (whnf cc)))))
    (check (eq (constant-kind (env-lookup env (nm "c"))) :opaque))
    (check (= 0 (constant-height (env-lookup env (nm "c")))))))

(deftest decl-opaque-axiom-tracking ()
  ;; The axioms of the value count, as for a definition.
  (let ((v (last-verdict "(axiom ax () A) (opaque c () A ax)")))
    (check (eq (verdict-status v) :accepted))
    (check (member (nm "ax") (verdict-axioms v)))))

;;; --- Reducibility hints (SPEC §7.3) [PERF] ------------------------

(deftest decl-definition-hints ()
  ;; A hint changes only the unfolding order.  A definition with hint
  ;; opaque still unfolds.
  (accepts "(def a1 () A (h a0 a0) (hint opaque))
            (theorem t () (P a1) (pa (h a0 a0)))")
  (accepts "(def a1 () A (h a0 a0) (hint abbrev))
            (def a2 () A a1 (hint regular 7))
            (theorem t () (P a2) (pa (h a0 a0)))")
  ;; A hint does not add an equation either.
  (rejects "(def a1 () A (h a0 a0) (hint abbrev))
            (theorem bad () (P a1) (pa a0))" :kernel-rule)
  ;; The hint is recorded; the height is computed by the kernel.
  (let ((env (fixture-env)))
    (check-all (decls "(def a1 () A (h a0 a0) (hint regular 99))") :env env)
    (check (equal (constant-hint (env-lookup env (nm "a1"))) '(:regular 99)))
    (check (= 1 (constant-height (env-lookup env (nm "a1"))))))
  ;; A malformed hint is malformed input.
  (rejects "(def a1 () A a0 (hint sometimes))" :malformed)
  (rejects "(def a1 () A a0 (hint regular -1))" :malformed)
  (let ((d (lean4lisp.kernel::%make-declaration :theorem (nm "t") '() (ex "(P a0)")
                                                (ex "(pa a0)") :abbrev)))
    (check (eq (verdict-category (check-one (fixture-env) d)) :malformed))))

(deftest delta-order-follows-hints ()
  ;; ADR-019: an abbreviation unfolds first, an opaque-class constant
  ;; (theorem, hint opaque) last, else the larger height.  With *USE-HINTS*
  ;; NIL, only the height counts.
  (let ((env (fixture-env)))
    (check-all (decls "(def ab () A (h a0 a0) (hint abbrev))
                       (def r1 () A (h a0 a0))
                       (def r2 () A (h r1 r1))
                       (def op () A (h r2 r2) (hint opaque))") :env env)
    (flet ((info (s) (env-lookup env (nm s))))
      (check (eq :a (lean4lisp.kernel::delta-order (info "ab") (info "r2"))))
      (check (eq :b (lean4lisp.kernel::delta-order (info "op") (info "r1"))))
      (check (eq :b (lean4lisp.kernel::delta-order (info "r1") (info "r2"))))
      (check (eq :both (lean4lisp.kernel::delta-order (info "r1") (info "r1"))))
      (let ((*use-hints* nil))
        (check (eq :b (lean4lisp.kernel::delta-order (info "ab") (info "r2"))))
        (check (eq :a (lean4lisp.kernel::delta-order (info "op") (info "r1"))))))))

(deftest hints-are-transparent ()
  ;; The verdicts of a set of declarations with hints are the same with the
  ;; hints used for the order and with the hints ignored.
  (let ((src "(def ab () A (h a0 a0) (hint abbrev))
              (def r1 () A (h ab a0))
              (def op () A (h r1 ab) (hint opaque))
              (def r2 () A (h op r1) (hint regular 3))
              (theorem t1 () (P r2) (pa (h (h (h (h a0 a0) a0) (h a0 a0)) (h (h a0 a0) a0))))
              (theorem t2 () (P op) (pa (h r1 ab)))
              (theorem t3 () (P (h op ab)) (pa (h (h r1 (h a0 a0)) ab)))
              (theorem bad1 () (P r2) (pa (h a0 a0)))
              (theorem bad2 () (P op) (pa r1))"))
    (flet ((run (hints)
             (let ((*use-hints* hints))
               (mapcar (lambda (v) (list (verdict-status v) (verdict-category v)))
                       (check-all (decls src) :env (fixture-env))))))
      (let ((on (run t)) (off (run nil)))
        (check (equal on off) "hints changed a verdict: ~S vs ~S" on off)
        (check (equal (mapcar #'first on)
                      '(:accepted :accepted :accepted :accepted :accepted :accepted :accepted
                        :rejected :rejected)))))))

(deftest ip-7-shelf-roundtrip-and-q3-unfold ()
  ;; IP-7: In-run theorem-body shelving packs checked theorem bodies into an
  ;; unboxed byte DAG and transparently unpacks on demand if Q-3 unfolds a
  ;; theorem via R-DELTA (whnf / constant-value).
  (with-theorem-shelving (:verify t)
    (let* ((env (make-empty-environment))
           (src "(axiom Prop0 () Prop)
                 (axiom p0 () Prop0)
                 (axiom F () (pi ((x Prop0)) Prop))
                 (axiom fp0 () (F p0))
                 (theorem t1 () Prop0 p0)
                 (theorem t2 () (F t1) fp0)"))
      (let ((vs (check-all (decls src) :env env)))
        (check (every (lambda (v) (eq (verdict-status v) :accepted)) vs)
               "expected all accepted under shelving, got ~S" (mapcar #'verdict-status vs))
        (check (>= *shelf-shelved-count* 2)
               "expected >= 2 shelved theorems, got ~D" *shelf-shelved-count*)
        (check (> *shelf-shelved-bytes* 0)
               "expected > 0 shelved bytes, got ~D" *shelf-shelved-bytes*)
        ;; Exercise Q-3 delta unfolding of shelved theorem t1 via whnf:
        (let ((unfolded (lean4lisp.kernel::with-checking-context (env nil)
                          (lean4lisp.kernel::whnf (mk-const (nm "t1") nil)))))
          (check (expr-equal unfolded (mk-const (nm "p0") nil))
                 "Q-3 whnf of shelved theorem t1 did not equal p0: ~S" unfolded)
          (check (>= *shelf-unshelved-count* 1)
                 "expected Q-3 to unshelve t1 at least once, got ~D" *shelf-unshelved-count*))))
    ;; Also verify round-trip packing of all 5 level kinds (zero, succ, max, imax, param)
    ;; and let/lam/pi/sort/const/app/nat-lit/str-lit/proj expr kinds:
    (let* ((u (mk-param (nm "u")))
           (v (mk-param (nm "v")))
           (lv (mk-imax (mk-max (mk-succ u) (level-zero)) v))
           (e (mk-lam (nm "x") (mk-sort lv)
                      (mk-let (nm "y") (mk-sort (level-zero)) (mk-nat-lit 42)
                              (mk-app (mk-const (nm "f") (list lv u))
                                      (mk-proj (nm "S") 0 (mk-str-lit "hi"))))
                      :implicit)))
      (multiple-value-bind (bytes names lits) (pack-expr-dag e)
        (let ((rt (unpack-expr-dag bytes names lits)))
          (check (expr-equal rt e) "shelf round-trip failed on complex level/expr DAG"))))))

(deftest ip-7-shelf-verdict-equivalence ()
  ;; Verdicts, categories, axioms, and extensions must be identical with and
  ;; without theorem-body shelving.
  (let ((src "(def ab () A (h a0 a0) (hint abbrev))
              (theorem t1 () (P ab) (pa (h a0 a0)))
              (theorem t2 () (P (h a0 a0)) t1)
              (theorem bad1 () (P ab) (pa a0))"))
    (flet ((run (shelve)
             (let ((vs (if shelve
                           (with-theorem-shelving (:verify t)
                             (check-all (decls src) :env (fixture-env)))
                           (check-all (decls src) :env (fixture-env)))))
               (mapcar (lambda (v)
                         (list (verdict-status v) (verdict-category v)
                               (verdict-axioms v) (verdict-extensions v)))
                       vs))))
      (let ((on (run t)) (off (run nil)))
        (check (equal on off) "shelving changed verdicts: ~S vs ~S" on off)))))
