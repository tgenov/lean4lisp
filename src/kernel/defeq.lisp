;;;; defeq.lisp -- definitional equality (conversion).
;;;;
;;;; DEFEQ-P is a semi-decision procedure.  T means "the terms are
;;;; definitionally equal": the answer follows from the rules registered
;;;; below plus reflexivity, symmetry and transitivity of the reduction
;;;; closure.  NIL means "this algorithm found no derivation".  NIL is not a
;;;; proof of non-equality (Lean's conversion is undecidable).
;;;;
;;;; Soundness obligation (SOUNDNESS.md §3): each branch that returns T must
;;;; correspond to one of the conversion rules listed in SPECIFICATION.md §6.
;;;; Precondition: both arguments are well-typed in the current context
;;;; (they were checked, or they are reducts of checked terms).

(in-package #:lean4lisp.kernel)

(defrule-doc conv-refl :kind :conversion
  :judgment "e ≡ e   (alpha-equivalent terms)" :spec "SPEC §6 C-REFL")
(defrule-doc conv-sort :kind :conversion
  :judgment "u == v  ⟹  Sort u ≡ Sort v" :spec "SPEC §6 C-SORT")
(defrule-doc conv-const :kind :conversion
  :judgment "|ls|=|ls'|, lsᵢ == ls'ᵢ  ⟹  c.{ls} ≡ c.{ls'}" :spec "SPEC §6 C-CONST")
(defrule-doc conv-binder :kind :conversion
  :judgment "A ≡ A',  Γ,x:A ⊢ b[x] ≡ b'[x]  ⟹  (Πx:A.b) ≡ (Πx:A'.b'), same for λ"
  :spec "SPEC §6 C-PI, C-LAM")
(defrule-doc conv-app :kind :conversion
  :judgment "f ≡ f',  aᵢ ≡ a'ᵢ  ⟹  f a₁…aₙ ≡ f' a'₁…a'ₙ" :spec "SPEC §6 C-APP")
(defrule-doc conv-reduce :kind :conversion
  :judgment "a ~>* a',  b ~>* b',  a' ≡ b'  ⟹  a ≡ b" :spec "SPEC §6 C-RED")
(defrule-doc conv-eta :kind :conversion
  :judgment "Γ ⊢ f : Πx:A.B,  Γ,x:A ⊢ b[x] ≡ f x  ⟹  (λx:A.b) ≡ f" :spec "SPEC §6 C-ETA")

(defun binder-defeq-p (a b)
  "A and B are both lambdas or both Pis."
  (with-rule (conv-binder)
    (and (defeq-p (binder-type a) (binder-type b))
         (let ((x (fresh-local (binder-name a) (binder-type a))))
           (defeq-p (open-binder (binder-body a) x) (open-binder (binder-body b) x))))))

(defun levels-equiv-p (ls1 ls2)
  (and (= (length ls1) (length ls2))
       (every #'level-equiv ls1 ls2)))

(defun app-congruence-p (a b)
  "Compare two application spines argument by argument."
  (with-rule (conv-app)
    (let ((args-a (get-app-args a))
          (args-b (get-app-args b)))
      (and (= (length args-a) (length args-b))
           (defeq-p (get-app-fn a) (get-app-fn b))
           (every #'defeq-p args-a args-b)))))

(defun eta-p (lam other)
  "Eta: (λx:A. b) ≡ f when f has a Pi type.  OTHER is not a lambda."
  (with-rule (conv-eta)
    ;; OTHER is a reduct of a checked term, so INFER-TYPE on it is safe.
    (and (pi-p (whnf (infer-type other)))
         (let ((x (fresh-local (binder-name lam) (binder-type lam))))
           (defeq-p (open-binder (binder-body lam) x) (mk-app other x))))))

(defun same-head-const-p (a b)
  (let ((ha (get-app-fn a)) (hb (get-app-fn b)))
    (and (const-p ha) (const-p hb) (eq (const-name ha) (const-name hb)))))

(defun defeq-p (a b)
  "T if A and B are definitionally equal (see the file header)."
  (tick)
  (with-depth (%defeq-p a b)))

(defun %defeq-p (a b)
  (cond
    ;; Quick checks, no reduction.
    ((expr-equal a b) (with-rule (conv-refl) t))
    ((and (sort-p a) (sort-p b))
     (with-rule (conv-sort) (level-equiv (sort-level a) (sort-level b))))
    ((or (and (lam-p a) (lam-p b)) (and (pi-p a) (pi-p b)))
     (binder-defeq-p a b))
    (t
     (let ((a1 (whnf-core a)) (b1 (whnf-core b)))
       (if (or (not (eq a1 a)) (not (eq b1 b)))
           (with-rule (conv-reduce) (defeq-p a1 b1))
           (lazy-delta-p a1 b1))))))

(defun lazy-delta-p (a b)
  "A and B are in whnf-core.  Unfold definitions lazily, largest height first.
Unfolding order affects only performance, never the answer's soundness."
  (let ((da (delta-info a)) (db (delta-info b)))
    (cond
      ((and (null da) (null db)) (structural-p a b))
      ;; Same constant head on both sides: try congruence before unfolding.
      ((and da db (same-head-const-p a b)
            (levels-equiv-p (const-levels (get-app-fn a)) (const-levels (get-app-fn b)))
            (app-congruence-p a b))
       t)
      ((or (null db) (and da (> (constant-height da) (constant-height db))))
       (with-rule (conv-reduce) (defeq-p (unfold a da) b)))
      ((or (null da) (< (constant-height da) (constant-height db)))
       (with-rule (conv-reduce) (defeq-p a (unfold b db))))
      (t (with-rule (conv-reduce) (defeq-p (unfold a da) (unfold b db)))))))

(defun structural-p (a b)
  "A and B are in whnf.  Compare their head structure."
  (cond
    ((and (sort-p a) (sort-p b))
     (with-rule (conv-sort) (level-equiv (sort-level a) (sort-level b))))
    ((or (and (lam-p a) (lam-p b)) (and (pi-p a) (pi-p b)))
     (binder-defeq-p a b))
    ((and (fvar-p a) (fvar-p b)) (= (fvar-id a) (fvar-id b)))
    ((and (const-p a) (const-p b))
     (with-rule (conv-const)
       (and (eq (const-name a) (const-name b))
            (levels-equiv-p (const-levels a) (const-levels b)))))
    ((and (app-p a) (app-p b) (app-congruence-p a b)) t)
    ((and (lam-p a) (not (lam-p b))) (eta-p a b))
    ((and (lam-p b) (not (lam-p a))) (eta-p b a))
    ((or (nat-lit-p a) (nat-lit-p b) (str-lit-p a) (str-lit-p b) (proj-p a) (proj-p b))
     (unsupported "conversion on literals and projections is not implemented"))
    (t nil)))

(defun ensure-defeq (a b)
  "Signal KERNEL-REJECTION unless A ≡ B."
  (unless (defeq-p a b)
    (reject "type mismatch:~%  ~A~%is not definitionally equal to~%  ~A"
            (expr-to-string a) (expr-to-string b)))
  t)
