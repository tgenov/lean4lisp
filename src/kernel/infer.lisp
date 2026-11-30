;;;; infer.lisp -- type inference.
;;;;
;;;; INFER-TYPE always performs the full check.  There is no "infer only"
;;;; mode, so unchecked input can never skip a premise (SOUNDNESS.md R-K-4).
;;;; A cache or an infer-only fast path may be added later only for terms that
;;;; were already checked, and only with a cache-transparency test.
;;;;
;;;; Context: the local context is implicit.  Each free variable carries its
;;;; own type (expr.lisp).  The global context is *ENV*, and the declared
;;;; universe parameters are *LEVEL-PARAMS* (reduce.lisp).

(in-package #:lean4lisp.kernel)

(defun ensure-sort (type)
  "TYPE must reduce to a sort.  Return its level."
  (let ((w (whnf type)))
    (if (sort-p w)
        (sort-level w)
        (reject "expected a sort, got ~A" (expr-to-string type)))))

(defun ensure-pi (type)
  "TYPE must reduce to a Pi type.  Return the Pi."
  (let ((w (whnf type)))
    (if (pi-p w)
        w
        (reject "expected a function type, got ~A" (expr-to-string type)))))

(defun level-well-scoped-p (l)
  "Every parameter of L is a declared universe parameter."
  (every (lambda (p) (member p *level-params* :test #'eq)) (level-params-of l)))

(defun lookup-constant (name)
  (or (env-lookup *env* name)
      (reject "unknown constant ~A" (name-to-string name))))

;;; ------------------------------------------------------------------
;;; Rules

(defrule infer-sort
    (:kind :infer :form (sort u)
     :judgment "params(u) ⊆ Δ   ⟹   Γ ⊢ Sort u : Sort (succ u)"
     :spec "SPEC §4.1 T-SORT")
  :premises
  ((side-condition (level-well-scoped-p u)
                   "universe level ~A uses an undeclared parameter" (level-to-string u)))
  :conclusion
  (mk-sort (mk-succ u)))

(defrule infer-const
    (:kind :infer :form (const c ls)
     :judgment "(c.{us} : T) ∈ E,  |ls| = |us|,  params(ls) ⊆ Δ   ⟹   Γ ⊢ c.{ls} : T[ls/us]"
     :spec "SPEC §4.2 T-CONST")
  :premises
  ((where info (lookup-constant c))
   (where us (constant-level-params info))
   (side-condition (= (length ls) (length us))
                   "constant ~A expects ~D universe levels, got ~D"
                   (name-to-string c) (length us) (length ls))
   (side-condition (every #'level-well-scoped-p ls)
                   "universe levels of ~A use an undeclared parameter" (name-to-string c)))
  :conclusion
  (expr-instantiate-levels (constant-type info) (mapcar #'cons us ls)))

(defrule infer-fvar
    (:kind :infer :form (fvar x x-type)
     :judgment "(x : A) ∈ Γ   ⟹   Γ ⊢ x : A"
     :spec "SPEC §4.3 T-VAR")
  :premises ()
  :conclusion x-type)

(defrule infer-pi
    (:kind :infer :form (pi x dom body)
     :judgment "Γ ⊢ A : Sort u,   Γ, x:A ⊢ B : Sort v   ⟹   Γ ⊢ (Πx:A. B) : Sort (imax u v)"
     :spec "SPEC §4.4 T-PI")
  :premises
  ((sort-of dom => u)
   (fresh (y dom) named x)
   (sort-of (open body y) => v))
  :conclusion
  (mk-sort (mk-imax u v)))

(defrule infer-lam
    (:kind :infer :form (lam x dom body)
     :judgment "Γ ⊢ A : Sort u,   Γ, x:A ⊢ b : B   ⟹   Γ ⊢ (λx:A. b) : (Πx:A. B)"
     :spec "SPEC §4.5 T-LAM")
  :premises
  ((sort-of dom => u)
   (fresh (y dom) named x)
   (infer (open body y) => body-type))
  :conclusion
  (mk-pi x dom (abstract1 body-type y)))

(defrule infer-app
    (:kind :infer :form (app fn arg)
     :judgment "Γ ⊢ f : Πx:A. B,   Γ ⊢ a : A',   Γ ⊢ A ≡ A'   ⟹   Γ ⊢ f a : B[a/x]"
     :spec "SPEC §4.6 T-APP")
  :premises
  ((pi-of fn => (x dom codomain))
   (infer arg => arg-type)
   (conv dom arg-type))
  :conclusion
  (instantiate1 codomain arg))

(defrule infer-let
    (:kind :infer :form (let x x-type val body)
     :judgment "Γ ⊢ A : Sort u,  Γ ⊢ v : A',  Γ ⊢ A ≡ A',  Γ, x:A:=v ⊢ b : B   ⟹   Γ ⊢ (let x:A := v; b) : B[v/x]"
     :spec "SPEC §4.7 T-LET")
  :premises
  ((sort-of x-type => u)
   (infer val => val-type)
   (conv x-type val-type)
   (fresh (y x-type val) named x)
   (infer (open body y) => body-type))
  :conclusion
  (instantiate1 (abstract1 body-type y) val))

(defun infer-type (e)
  "Infer the type of E, checking every premise.  E must have no loose bound
variables."
  (tick)
  (with-depth (%infer-type e)))

(defun %infer-type (e)
  (etypecase e
    (bvar (malformed "loose bound variable #~D" (bvar-index e)))
    (fvar (rule/infer-fvar e))
    (sort (rule/infer-sort e))
    (const (rule/infer-const e))
    (app (rule/infer-app e))
    (lam (rule/infer-lam e))
    (pi (rule/infer-pi e))
    (let-expr (rule/infer-let e))
    (nat-lit (unsupported "Nat literals are not supported yet (Milestone 2)"))
    (str-lit (unsupported "String literals are not supported yet (Milestone 2)"))
    (proj (unsupported "projections are not supported yet (Milestone 3)"))))

(defun check-expr (e expected)
  "Check Γ ⊢ E : EXPECTED."
  (ensure-defeq expected (infer-type e))
  t)
