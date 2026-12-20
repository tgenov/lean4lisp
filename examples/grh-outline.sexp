;; Certified milestone outline of the GRH proof spine (lsernau/grh-lean, grh-compact).
;; Mirrors the mathematical spine documented in corpus/grh-lean/grh-compact/src/New/Main.lean.

(defmilestone M-THEOREM-A
  :doc "Theorem A (short forms): projected Poincare series has small norm and bounded index."
  :exports (Data.short_forms)
  :depends ())

(defmilestone M-THEOREM-B
  :doc "Theorem B (enough forms): enough linearly independent short forms span almost all of Data.rows."
  :exports (Data.enough_forms)
  :depends ())

(defmilestone M-HEIGHT-EXCESS
  :doc "Level N pays the excess of the m theta lifts."
  :exports (Data.heightPerRow_le)
  :depends ())

(defmilestone M-UPPER
  :doc "Upper bound: Theorems A + B + heightPerRow_le give a large family with bounded squared covolume."
  :exports (Data.exists_family_covolumeSq_le)
  :depends (M-THEOREM-A M-THEOREM-B M-HEIGHT-EXCESS))

(defmilestone M-THEOREM-C
  :doc "Theorem C (integral forms are long): product formula + fit twists give lower bound on covolume."
  :exports (Data.integral_forms_long)
  :depends ())

(defmilestone M-CRUDE-BOUNDS
  :doc "Crude bounds and prime-sum decomposition of Data.remainder."
  :exports (Data.abs_mainHeight_add_remainder_le Data.remainder_eq)
  :depends ())

(defmilestone M-STAR
  :doc "Main inequality (*): m * remainder <= (log b)^2 * budget (mainHeight cancels between upper and lower bounds)."
  :exports (star_inequality)
  :depends (M-UPPER M-THEOREM-C M-CRUDE-BOUNDS))

(defmilestone M-ANALYTIC-INPUTS
  :doc "Existence of admissible Data at all large x, windowing lemma, and Landau's lemma."
  :exports (exists_data IsPolar.exists_window_sub_mul_le entireL_ne_zero_of_primeError_le isPolar_primeError)
  :depends ())

(defmilestone M-ENDGAME
  :doc "One-sided prime-error bound (eventually_primeError_le_rpow) and half-plane GRH (New.grh)."
  :exports (New.grh)
  :depends (M-STAR M-CRUDE-BOUNDS M-ANALYTIC-INPUTS))

(defmilestone M-FINAL
  :doc "Functional equation deduction of all five target theorems in Main.lean from New.grh."
  :exports (riemannHypothesis riemannZeta_eq_zero_re LFunction_ne_zero_of_half_lt_re LFunction_eq_zero_re LFunction_eq_zero_re_of_isPrimitive)
  :depends (M-ENDGAME))
