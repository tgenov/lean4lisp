;;;; test-quot.lisp -- quotients (SPECIFICATION.md §7.6 Q-INIT, §5.1 R-QUOT).
;;;;
;;;; The fixtures in test/data/export/quot/ are Lean exports from the arena
;;;; (tutorial/126 .. 131 and bugs/quot-bad-type).  The genuine records come
;;;; from Lean, so their acceptance checks our fixed types against Lean's.

(in-package #:lean4lisp.test)

(defun quot-file-items () (read-export-file "quot/130_quotLiftReduction.ndjson"))

(defun quot-env-and-decls ()
  "An environment with the items of the fixture before its first quot
record, and the list of the quot records."
  (let ((env (make-empty-environment)) (quots '()))
    (dolist (item (quot-file-items))
      (cond ((quot-decl-p item) (push item quots))
            ((null quots) (check (eq (verdict-status (check-one env item)) :accepted)))))
    (values env (nreverse quots))))

(defun quot-verdicts (env items)
  (mapcar (lambda (d) (check-one env d)) items))

(deftest quot-genuine-records ()
  (multiple-value-bind (env quots) (quot-env-and-decls)
    (check (equal (mapcar (lambda (q) (quot-decl-kind q)) quots) '(:type :ctor :lift :ind)))
    (dolist (v (quot-verdicts env quots))
      (check (eq (verdict-status v) :accepted) "~A: ~A" (verdict-name v) (verdict-message v)))
    (check (eq (constant-kind (env-lookup env (nm "Quot.lift"))) :quot))))

(defun forged (q &key (name (quot-decl-name q)) (level-params (lean4lisp.kernel::quot-decl-level-params q))
                   (type (lean4lisp.kernel::quot-decl-type q)) (kind (quot-decl-kind q)))
  (make-quot-decl name level-params type kind))

(deftest quot-forged-records ()
  ;; Q-INIT: the name, the kind, the universe parameters and the type are
  ;; checked against the fixed declarations.
  (flet ((rejected-at (n fn what)
           (multiple-value-bind (env quots) (quot-env-and-decls)
             (let* ((items (append (subseq quots 0 n) (list (funcall fn (nth n quots)))))
                    (v (car (last (quot-verdicts env items)))))
               (check (eq (verdict-status v) :rejected) "~A: got ~A ~A" what
                      (verdict-status v) (verdict-message v))))))
    ;; bugs/quot-bad-type: Quot with the type False.
    (rejected-at 0 (lambda (q) (forged q :type (mk-sort (level-zero)))) "type")
    ;; Quot.mk declared with the kind of Quot.
    (rejected-at 1 (lambda (q) (forged q :kind :type)) "kind")
    ;; Quot.lift declared under another name.
    (rejected-at 2 (lambda (q) (forged q :name (nm "Quot.lift2"))) "name")
    ;; Quot.lift with one universe parameter.
    (rejected-at 2 (lambda (q) (forged q :level-params (list (nm "u")))) "level parameters")
    ;; Quot.ind with the type of Quot.mk.
    (multiple-value-bind (env quots) (quot-env-and-decls)
      (declare (ignore env))
      (let ((mk-type (lean4lisp.kernel::quot-decl-type (second quots))))
        (rejected-at 3 (lambda (q) (forged q :type mk-type)) "type of another kind")))
    ;; Quot.mk before Quot: the type uses an unknown constant.
    (rejected-at 0 (lambda (q) (declare (ignore q))
                     (second (nth-value 1 (quot-env-and-decls)))) "order")
    ;; A second Quot.
    (rejected-at 1 (lambda (q) (declare (ignore q))
                     (first (nth-value 1 (quot-env-and-decls)))) "duplicate")))

(deftest quot-needs-eq ()
  ;; Without Eq (or with an Eq of another shape) no quotient is accepted.
  (multiple-value-bind (env quots) (quot-env-and-decls)
    (declare (ignore env))
    (let ((v (check-one (make-empty-environment) (first quots))))
      (check (and (eq (verdict-status v) :rejected) (search "Eq" (verdict-message v)))
             "no Eq: ~A ~A" (verdict-status v) (verdict-message v)))
    ;; An Eq with the wrong shape: a Type-valued family.
    (let* ((env (ind-env "(inductive (u) 2 ((Eq (pi ((a (Sort u)) (x a)) (-> a Type))
                                                ((Eq.refl (pi ((a (Sort u)) (x a)) ((const Eq u) a x x)))))))"))
           (v (check-one env (first quots))))
      (check (eq (verdict-status v) :rejected) "bad Eq: ~A ~A" (verdict-status v) (verdict-message v)))
    ;; Our own surface Eq has the right shape: Quot is accepted.
    (let* ((env (ind-env *ind-eq*))
           (v (check-one env (first quots))))
      (check (eq (verdict-status v) :accepted) "surface Eq: ~A ~A" (verdict-status v) (verdict-message v)))))

(deftest quot-reduction ()
  ;; R-QUOT: tutorial/130 and 131 are accepted only with the reduction.
  (dolist (file '("quot/130_quotLiftReduction.ndjson" "quot/131_quotIndReduction.ndjson"))
    (check (eq (aggregate-status (file-verdicts file)) :accepted) "~A" file))
  ;; White box: Quot.lift on Quot.mk reduces; on a variable it does not.
  (multiple-value-bind (env quots) (quot-env-and-decls)
    (quot-verdicts env quots)
    (with-checking-context (env (list (nm "u") (nm "v")))
      (let* ((alpha (fresh-local (nm "A") (ex "(Sort u)")))
             (r (fresh-local (nm "r") (mk-pi (nm "x") alpha (mk-pi (nm "y") alpha (ex "Prop")))))
             (beta (fresh-local (nm "B") (ex "(Sort v)")))
             (f (fresh-local (nm "f") (mk-pi (nm "x") alpha beta)))
             (h (fresh-local (nm "h") (ex "Prop")))   ; not inspected by the reduction
             (a (fresh-local (nm "a") alpha))
             (q (fresh-local (nm "q") (mk-app* (ex "(const Quot u)") alpha r)))
             (lift (mk-app* (ex "(const Quot.lift u v)") alpha r beta f h)))
        (check (expr-equal (whnf (mk-app lift (mk-app* (ex "(const Quot.mk u)") alpha r a))) (mk-app f a)))
        (check (eq (const-name (get-app-fn (whnf (mk-app lift q)))) (nm "Quot.lift")))))))

(deftest quot-forged-prereq-contradiction ()
  ;; R-QUOT-1 (FINDINGS.md #1): substituting an ordinary def for Quot (or
  ;; Quot.mk) must NEVER allow Quot.mk/Quot.lift/Quot.ind to be admitted.
  (multiple-value-bind (env quots) (quot-env-and-decls)
    (declare (ignore env))
    (let* ((eq-decl (first (decls *ind-eq*)))
           (q-type-decl (first quots))
           (q-ctor-decl (second quots))
           (q-lift-decl (third quots))
           (q-ind-decl  (fourth quots))
           ;; Forged Quot: def Quot.{u} (α : Sort u) (r : α → α → Prop) := α → α
           (fake-quot (first (decls "(def Quot (u) (pi ((a (Sort u)) (r (-> a (-> a Prop)))) (Sort u))
                                        (fun ((a (Sort u)) (r (-> a (-> a Prop)))) (-> a a)))")))
           ;; Forged Quot.mk: axiom Quot.mk.{u} : fixed type
           (fake-mk (make-axiom-decl (nm "Quot.mk")
                                     (lean4lisp.kernel::quot-decl-level-params q-ctor-decl)
                                     (lean4lisp.kernel::quot-decl-type q-ctor-decl))))
      (dolist (engine '(:cl :kc :kc-ref))
        ;; Fake Quot rejected at Quot.mk, Quot.lift, and Quot.ind.
        (dolist (q (list q-ctor-decl q-lift-decl q-ind-decl))
          (let ((vs (check-all (list eq-decl fake-quot q) :engine engine)))
            (check (eq (verdict-status (third vs)) :rejected)
                   "~A accepted ~A with forged Quot" engine (verdict-name (third vs)))))
        ;; Genuine Quot + fake Quot.mk rejected at Quot.ind.
        (let ((vs (check-all (list eq-decl q-type-decl fake-mk q-ind-decl) :engine engine)))
          (check (eq (verdict-status (fourth vs)) :rejected)
                 "~A accepted Quot.ind with forged Quot.mk" engine))))))
