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

(defrule infer-nat-lit
    (:kind :infer :form (nat-lit n)
     :judgment "NAT-SHAPE(E)   ⟹   Γ ⊢ natLit n : Nat"
     :spec "SPEC §4.8 T-NATLIT")
  :premises
  ((side-condition (nat-shape-p)
                   "the Nat literal ~D needs the inductive type Nat with the shape NAT-SHAPE" n))
  :conclusion
  (mk-const +nat+ '()))

(defrule infer-str-lit
    (:kind :infer :form (str-lit s)
     :judgment "STR-SHAPE(E) ∨ STR-SHAPE-32(E)   ⟹   Γ ⊢ strLit s : String"
     :spec "SPEC §4.8 T-STRLIT")
  :premises
  ((side-condition (str-any-shape-p)
                   "the string literal ~S needs String with STR-SHAPE or STR-SHAPE-32" s))
  :conclusion
  (mk-const +string+ '()))

(defrule infer-byte-array-lit
    (:kind :infer :form (byte-array-lit bs)
     :judgment "BYTEARRAY-SHAPE(E)   ⟹   Γ ⊢ byteArrayLit bs : ByteArray"
     :spec "SPEC §4.8 T-BYTEARRAYLIT")
  :premises
  ((side-condition (byte-array-shape-p)
                   "the ByteArray literal ~A needs ByteArray, Array.mk, UInt8.ofNat, List and Nat with BYTEARRAY-SHAPE"
                   (expr-to-string (mk-byte-array-lit bs))))
  :conclusion
  (mk-const +byte-array+ '()))

(defun proj-field-type (sname idx struct struct-type)
  "The premises of T-PROJ after the inference of STRUCT-TYPE (SPECIFICATION.md
§4.9).  Return the type of field IDX, or REJECT."
  (let* ((st (whnf struct-type))
         (head (get-app-fn st))
         (args (get-app-args st))
         (sn (name-to-string sname)))
    (unless (and (const-p head) (eq (const-name head) sname))
      (reject "projection ~A.~D of a term whose type is not ~A" sn idx sn))
    (multiple-value-bind (iv cinfo) (projectable-val *env* sname)
      (unless iv
        (reject "projection ~A.~D: ~A is not a structure (one constructor, no indices)" sn idx sn))
      (let ((p (inductive-val-num-params iv))
            (nf (constructor-val-num-fields (constant-extra cinfo)))
            (ls (const-levels head)))
        (unless (= (length args) p)
          (reject "projection ~A.~D: the type has ~D arguments, expected ~D" sn idx (length args) p))
        (unless (< idx nf)
          (reject "projection ~A.~D: the structure has only ~D fields" sn idx nf))
        (unless (= (length ls) (length (constant-level-params cinfo)))
          (invariant "projection ~A.~D: wrong number of universe levels" sn idx))
        ;; [MATH] A proposition gives only proofs in format 3.1.0 (SOUNDNESS.md
        ;; R-PROP-1).  Under format 3.2.0 IND-FLAGS, HAS-PROJECTIONS already
        ;; excludes impredicative inductives, so no per-projection Prop check
        ;; applies (Lean PR #16595, MaybeProp / projMaybePropPast).
        (let ((prop (and (null (inductive-val-flags iv))
                         (or (inductive-prop-p *env* sname ls) (proposition-p st))))
              (r (expr-instantiate-levels (constant-type cinfo)
                                          (mapcar #'cons (constant-level-params cinfo) ls))))
          (flet ((next-pi ()
                   (setf r (whnf r))
                   (unless (pi-p r)
                     (invariant "projection ~A.~D: constructor type is not a telescope" sn idx))))
            (dolist (a args)
              (next-pi)
              (setf r (instantiate1 (binder-body r) a)))
            (dotimes (i idx)
              (next-pi)
              ;; A field that the later field types depend on must be a proof
              ;; in a proposition, even if the projected field does not use it
              ;; (arena tutorial/094_projProp6, as the reference kernel).
              (when (and prop (plusp (expr-lbr (binder-body r)))
                         (not (proposition-p (binder-type r))))
                (reject "projection ~A.~D out of a proposition: an earlier data field ~D is used by a later field"
                        sn idx i))
              (setf r (instantiate1 (binder-body r) (mk-proj sname i struct))))
            (next-pi)
            (let ((field-type (binder-type r)))
              (when (and prop (not (proposition-p field-type)))
                (reject "projection ~A.~D out of a proposition: the field is not a proof" sn idx))
              field-type)))))))

(defrule infer-proj
    (:kind :infer :form (proj sname idx struct)
     :judgment "Γ ⊢ e : S.{ls} ps,  S has one constructor and no indices,  i < n,  c.{ls} ps : Π (b₀:F₀)…(bₙ₋₁:Fₙ₋₁), _  ⟹  Γ ⊢ proj S i e : Fᵢ[proj S j e / bⱼ]   (if S ps is a proposition: Fᵢ and every Fⱼ (j<i) used later are proofs)"
     :spec "SPEC §4.9 T-PROJ")
  :premises
  ((infer struct => struct-type)
   (where field-type (proj-field-type sname idx struct struct-type)))
  :conclusion field-type)

(defun infer-type (e)
  "Infer the type of E, checking every premise.  E must have no loose bound
variables.

Inference cache [PERF] (ARCHITECTURE.md ADR-018, SOUNDNESS.md R-CACHE-2).
The type of E is stored in *INFER-CACHE* under the key E, compared with
EXPR-EQUAL (a term table, expr.lisp, ADR-040).
  * Key.  Nodes are immutable, and EXPR-EQUAL nodes are the same term of
    the calculus (they differ at most in binder names and info, which no
    rule reads; the stored type is then alpha-equivalent).  E has no
    loose bound variables (else %INFER-TYPE signals MALFORMED-INPUT), and
    each FVAR has a unique id and carries its own type and value, so the
    local context is part of the term (the arena bug class
    open-term-cache-context needs a context that is not in the key).  The
    universe parameters are checked against *LEVEL-PARAMS*, so the table is
    used only while *LEVEL-PARAMS* is the list it was made for.  The
    environment only grows during the life of a table (ENV-2), and a
    judgment in E stays valid in every extension of E.
  * Only a normal return is stored.  A rejection, or fuel or depth
    exhaustion, unwinds before the store.  So a hit returns a type for which
    every premise was checked, in this declaration, for this same term."
  (let ((cache *infer-cache*))
    (if (and cache (eq (car cache) *level-params*))
        (multiple-value-bind (type hit) (gethash e (cdr cache))
          (if hit
              (progn (tick) type)       ; a hit costs one unit of fuel
              (setf (gethash e (cdr cache))
                    (progn (tick) (with-depth (%infer-type e))))))
        (progn (tick) (with-depth (%infer-type e))))))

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
    (nat-lit (rule/infer-nat-lit e))
    (str-lit (rule/infer-str-lit e))
    (byte-array-lit (rule/infer-byte-array-lit e))
    (proj (rule/infer-proj e))))

(defun check-expr (e expected)
  "Check Γ ⊢ E : EXPECTED."
  (ensure-defeq expected (infer-type e))
  t)
