;;;; test-verdict.lisp -- the verification contract (V-1 .. V-4).

(in-package #:lean4lisp.test)

(deftest verdict-fuel-exhaustion-is-unknown ()
  ;; With tiny fuel the verdict must be UNKNOWN [resource], never REJECTED
  ;; or ACCEPTED.  The setup declarations get normal fuel.
  (let ((env (fixture-env)))
    (check-all (decls "(def NatC () (Sort 2) (pi ((X Type)) (-> (-> X X) X X)))
                       (def two () NatC (fun ((X Type) (s (-> X X)) (z X)) (s (s z))))
                       (axiom R () (-> NatC Prop)) (axiom r () (R two))")
               :env env)
    (let ((v (check-one env (first (decls "(theorem t () (R (fun ((X Type)) (two (-> X X) (two X)))) r)"))
                        :fuel 50)))
      (check (eq (verdict-status v) :unknown))
      (check (eq (verdict-category v) :resource)))))

(deftest verdict-dependency ()
  ;; V-4: a declaration that uses a failed one is not accepted.
  (let ((vs (run-src "(def bad () A b0) (def user () A bad)")))
    (check (eq (verdict-status (first vs)) :rejected))
    (check (eq (verdict-status (second vs)) :unknown))
    (check (eq (verdict-category (second vs)) :dependency))))

(deftest verdict-internal-error-is-unknown ()
  ;; V-2: an unexpected Lisp error inside the kernel gives UNKNOWN/INTERNAL.
  ;; We provoke one with a declaration whose type is not an EXPR at all, by
  ;; bypassing the constructor type check through a broken environment entry.
  (let ((v (let ((d (make-axiom-decl (nm "z") '() (ex "A"))))
             (check-one (fixture-env) d :fuel 'not-a-number))))
    (check (eq (verdict-status v) :unknown))
    (check (eq (verdict-category v) :internal))))

(deftest verdict-deep-term-is-unknown ()
  ;; R-RES-1: a very deep term hits the kernel depth limit and gives
  ;; UNKNOWN [resource] before the Lisp control stack can overflow.
  ;; The test runs in the large-stack thread, where the shell raised
  ;; *MAX-DEPTH* (ADR-021); bind the kernel default so the term is deeper.
  (let ((*image-tainted* nil)
        (*max-depth* 20000)
        (deep (let ((e (ex "a0")))
                (dotimes (i 200000 e) (setf e (mk-app (ex "(fun ((x A)) x)") e))))))
    (let ((v (check-one (fixture-env) (make-definition-decl (nm "deep") '() (ex "A") deep))))
      (check (eq (verdict-status v) :unknown))
      (check (eq (verdict-category v) :resource))
      (check (not *image-tainted*)))))

(deftest verdict-storage-condition-taints-image ()
  ;; V-2/V-3: a STORAGE-CONDITION (not an ERROR) gives UNKNOWN, and every
  ;; later declaration in the run is UNKNOWN.  We inject the condition by
  ;; wrapping the kernel entry point for the duration of the test.
  (let ((*image-tainted* nil) (env (fixture-env)))
    (sb-int:encapsulate 'infer-type 'inject-storage
                        (lambda (f e) (declare (ignore f e))
                          (error (make-condition 'storage-condition))))
    (let ((v (unwind-protect
                  (check-one env (make-axiom-decl (nm "z") '() (ex "Type")))
               (sb-int:unencapsulate 'infer-type 'inject-storage))))
      (check (eq (verdict-status v) :unknown))
      (check *image-tainted*)
      (check (eq (verdict-status (check-one (fixture-env) (make-axiom-decl (nm "ok") '() (ex "Type"))))
                 :unknown)))))

(deftest verdict-aggregate ()
  (flet ((v (status) (lean4lisp::%make-verdict status :ok nil "" nil)))
    (check (eq (aggregate-status (list (v :accepted) (v :accepted))) :accepted))
    (check (eq (aggregate-status (list (v :accepted) (v :unknown))) :unknown))
    (check (eq (aggregate-status (list (v :unknown) (v :rejected))) :rejected))
    (check (eq (aggregate-status '()) :unknown))))

(deftest verdict-exit-codes ()
  (check (= 0 (status-exit-code :accepted)))
  (check (= 1 (status-exit-code :rejected)))
  (check (= 2 (status-exit-code :unknown :unsupported)))
  (check (= 3 (status-exit-code :unknown :internal)))
  (check (= 4 (status-exit-code :unknown :input))))

(deftest verdict-accepted-single-construction-site ()
  ;; V-1: ":accepted" appears in exactly one constructor call in verdict.lisp.
  (let* ((path (asdf:system-relative-pathname "lean4lisp" "src/shell/verdict.lisp"))
         (text (uiop:read-file-string path))
         (count (loop with start = 0
                      for pos = (search "(%make-verdict :accepted" text :start2 start)
                      while pos do (setf start (1+ pos)) count t)))
    (check (= count 1) "found ~D construction sites of ACCEPTED" count)))

(deftest verdict-name-reuse-after-failure ()
  ;; V-5: redeclaring the name of a failed declaration is REJECTED.
  (let ((vs (run-src "(def bad () A b0) (axiom bad () Type)")))
    (check (eq (verdict-status (first vs)) :rejected))
    (check (eq (verdict-status (second vs)) :rejected))
    (check (search "already used" (verdict-message (second vs))))))

(deftest verdict-callback-cannot-mutate-env ()
  ;; FINDINGS.md #3: mutating verdict-axioms inside :on-verdict must not alter
  ;; the kernel environment or the stored verdicts.
  (let* ((a (nm "forbidden"))
         (b (nm "allowed"))
         (bot (mk-pi (anonymous-name) (mk-sort (level-zero)) (mk-bvar 0)))
         (decls (list (make-axiom-decl a nil bot)
                      (make-theorem-decl (nm "contradiction") nil bot (mk-const a nil))))
         (policy (make-axiom-policy :allowed (list b)))
         (vs (check-all decls :policy policy
                              :on-verdict (lambda (v)
                                            (when (eq (verdict-name v) a)
                                              (setf (car (verdict-axioms v)) b))))))
    (check (eq (verdict-status (first vs)) :rejected))
    (check (eq (verdict-status (second vs)) :rejected))
    (check (equal (verdict-axioms (second vs)) (list a)))))

(deftest verdict-standard-axiom-policy ()
  ;; FINDINGS.md #2: --allow-standard-axioms rejects a forged propext axiom
  ;; even though its name is propext, across CL and KC engines.
  (let* ((bot (mk-pi (anonymous-name) (mk-sort (level-zero)) (mk-bvar 0)))
         (decls (list (make-axiom-decl (nm "propext") nil bot)
                      (make-theorem-decl (nm "contradiction") nil bot (mk-const (nm "propext") nil))))
         (policy (make-axiom-policy :allowed (list (nm "propext")) :standard-axioms t)))
    (dolist (engine '(:cl :kc :kc-ref))
      (let ((vs (check-all decls :policy policy :engine engine)))
        (check (eq (verdict-status (first vs)) :rejected) "~A accepted forged propext" engine)
        (check (eq (verdict-status (second vs)) :rejected) "~A accepted contradiction" engine))))
  ;; Witnessless Nonempty.intro must be rejected by --allow-standard-axioms
  ;; even when Classical.choice has its canonical type.
  (let* ((fake-nonempty (first (decls "(inductive (u) 1 ((Nonempty (pi ((a (Sort u))) Prop)
                                          ((Nonempty.intro (pi ((a (Sort u))) ((const Nonempty u) a)))))))")))
         (choice (first (decls "(axiom Classical.choice (u)
                                  (pi ((a (Sort u)) (h ((const Nonempty u) a))) a))")))
         (contra (first (decls "(theorem contradiction () (pi ((P Prop)) P)
                                  ((const Classical.choice 0) (pi ((P Prop)) P)
                                   ((const Nonempty.intro 0) (pi ((P Prop)) P))))")))
         (policy (make-axiom-policy :allowed (list (nm "Classical.choice")) :standard-axioms t)))
    (dolist (engine '(:cl :kc :kc-ref))
      (let ((vs (check-all (list fake-nonempty choice contra) :policy policy :engine engine)))
        (check (eq (verdict-status (second vs)) :rejected)
               "~A accepted Classical.choice with witnessless Nonempty.intro" engine)
        (check (eq (verdict-status (third vs)) :rejected)
               "~A accepted contradiction from witnessless Nonempty" engine))))
  ;; Genuine Nonempty + canonical Classical.choice IS accepted.
  (let* ((good-nonempty (first (decls "(inductive (u) 1 ((Nonempty (pi ((a (Sort u))) Prop)
                                          ((Nonempty.intro (pi ((a (Sort u)) (x a)) ((const Nonempty u) a)))))))")))
         (choice (first (decls "(axiom Classical.choice (u)
                                  (pi ((a (Sort u)) (h ((const Nonempty u) a))) a))")))
         (policy (make-axiom-policy :allowed (list (nm "Classical.choice")) :standard-axioms t)))
    (dolist (engine '(:cl :kc :kc-ref))
      (let ((vs (check-all (list good-nonempty choice) :policy policy :engine engine)))
        (check (eq (verdict-status (second vs)) :accepted)
               "~A rejected genuine Classical.choice" engine)))))

(deftest verdict-forged-standard-axiom-prereqs ()
  ;; Adversarial forged-primitive suite for --allow-standard-axioms:
  ;; impostor defs, witnessless constructors, and mutual blocks must all be
  ;; rejected across CL, KC, and KC-REF.
  (let* ((good-eq (first (decls "(inductive (u) 2 ((Eq (pi ((a (Sort u)) (x a)) (-> a Prop))
                                    ((Eq.refl (pi ((a (Sort u)) (x a)) ((const Eq u) a x x)))))))")))
         (good-iff (first (decls "(inductive () 2 ((Iff (-> Prop (-> Prop Prop))
                                     ((Iff.intro (pi ((a Prop) (b Prop) (mp (-> a b)) (mpr (-> b a)))
                                                   ((const Iff) a b)))))))")))
         (fake-iff-witnessless
          (first (decls "(inductive () 2 ((Iff (-> Prop (-> Prop Prop))
                           ((Iff.intro (pi ((a Prop) (b Prop)) ((const Iff) a b)))))))")))
         (fake-iff-def
          (first (decls "(def Iff () (-> Prop (-> Prop Prop)) (fun ((a Prop) (b Prop)) (pi ((P Prop)) P)))")))
         (propext (first (decls "(axiom propext () (pi ((a Prop) (b Prop) (h ((const Iff) a b)))
                                   ((const Eq 1) Prop a b)))")))
         (fake-nonempty-def
          (first (decls "(def Nonempty (u) (pi ((a (Sort u))) Prop) (fun ((a (Sort u))) (pi ((P Prop)) P)))")))
         (fake-nonempty-mutual
          (first (decls "(inductive (u) 1
                           ((Nonempty (pi ((a (Sort u))) Prop)
                              ((Nonempty.intro (pi ((a (Sort u)) (x a)) ((const Nonempty u) a)))))
                            (Dummy (pi ((a (Sort u))) Prop) ())))")))
         (choice (first (decls "(axiom Classical.choice (u)
                                  (pi ((a (Sort u)) (h ((const Nonempty u) a))) a))")))
         (pol-propext (make-axiom-policy :allowed (list (nm "propext")) :standard-axioms t))
         (pol-choice  (make-axiom-policy :allowed (list (nm "Classical.choice")) :standard-axioms t)))
    (dolist (engine '(:cl :kc :kc-ref))
      ;; Forged Iff (witnessless ctor, or ordinary def) rejects propext.
      (let ((vs (check-all (list good-eq fake-iff-witnessless propext) :policy pol-propext :engine engine)))
        (check (eq (verdict-status (third vs)) :rejected)
               "~A accepted propext with witnessless Iff.intro" engine))
      (let ((vs (check-all (list good-eq fake-iff-def propext) :policy pol-propext :engine engine)))
        (check (eq (verdict-status (third vs)) :rejected)
               "~A accepted propext with def Iff" engine))
      ;; Genuine Eq + genuine Iff + canonical propext IS accepted.
      (let ((vs (check-all (list good-eq good-iff propext) :policy pol-propext :engine engine)))
        (check (eq (verdict-status (third vs)) :accepted)
               "~A rejected genuine propext" engine))
      ;; Forged Nonempty (ordinary def, or mutual block) rejects Classical.choice.
      (let ((vs (check-all (list fake-nonempty-def choice) :policy pol-choice :engine engine)))
        (check (eq (verdict-status (second vs)) :rejected)
               "~A accepted Classical.choice with def Nonempty" engine))
      (let ((vs (check-all (list fake-nonempty-mutual choice) :policy pol-choice :engine engine)))
        (check (eq (verdict-status (second vs)) :rejected)
               "~A accepted Classical.choice with mutual Nonempty" engine)))))
