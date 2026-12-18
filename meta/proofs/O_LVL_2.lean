-- meta/proofs/O_LVL_2.lean -- Mechanised Lean 4 proof of obligation O-LVL-2
-- directly over the auto-exported KC AST of kernel/level.kc and kernel/subst.kc.
--
-- Proves (sorry-free, checked against Lean4Lisp.Kernel.prog):
--   1. MLevel.eval_subst: semantic substitution law for mathematical levels (SPEC §3.2)
--   2. O_LVL_2_level_instantiate:
--        level-instantiate (encodeLevel l) subst ⇓ encodeLevel (MLevel.subst σ l)
--   3. O_LVL_2_semantic_subst:
--        For all valuations V, the decoded result of `level-instantiate` evaluates
--        under V identically to l under the substituted valuation.
--   4. O_LVL_2_instantiate_levels_nil:
--        instantiate-levels e (Nil) ⇓ e directly on `fn_instantiate_levels`.

import KCSlice

namespace Lean4Lisp.Proofs.O_LVL_2

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.Slice

/-! ### 1. Program lookup lemmas (by reflection on `Lean4Lisp.Kernel.prog`) -/

theorem lookup_level_instantiate :
    lookupProg prog "level-instantiate" = some fn_level_instantiate := by
  rfl

theorem lookup_lookup :
    lookupProg prog "lookup" = some fn_lookup := by
  rfl

theorem lookup_instantiate_levels :
    lookupProg prog "instantiate-levels" = some fn_instantiate_levels := by
  rfl

/-! ### 2. Mathematical universe levels, valuation, substitution, and KC encoding -/

/-- Mathematical universe level syntax (SPEC §3.1). -/
inductive MLevel where
  | zero  : MLevel
  | succ  : MLevel → MLevel
  | max   : MLevel → MLevel → MLevel
  | imax  : MLevel → MLevel → MLevel
  | param : Val → MLevel

/-- Mathematical valuation `⟦l⟧_V` (SPEC §3.2). -/
def MLevel.eval (V : Val → Nat) : MLevel → Nat
  | .zero     => 0
  | .succ a   => a.eval V + 1
  | .max a b  => Nat.max (a.eval V) (b.eval V)
  | .imax a b => if b.eval V == 0 then 0 else Nat.max (a.eval V) (b.eval V)
  | .param n  => V n

/-- Mathematical level substitution `l[σ]` (SPEC §3.2). -/
def MLevel.subst (σ : Val → MLevel) : MLevel → MLevel
  | .zero     => .zero
  | .succ a   => .succ (a.subst σ)
  | .max a b  => .max (a.subst σ) (b.subst σ)
  | .imax a b => .imax (a.subst σ) (b.subst σ)
  | .param n  => σ n

/-- Semantic substitution lemma: `⟦l[σ]⟧_V = ⟦l⟧_{n ↦ ⟦σ(n)⟧_V}`. -/
theorem MLevel.eval_subst (V : Val → Nat) (σ : Val → MLevel) (l : MLevel) :
    (l.subst σ).eval V = l.eval (fun n => (σ n).eval V) := by
  induction l with
  | zero => rfl
  | succ a ih => simp [MLevel.subst, MLevel.eval, ih]
  | max a b iha ihb => simp [MLevel.subst, MLevel.eval, iha, ihb]
  | imax a b iha ihb => simp [MLevel.subst, MLevel.eval, iha, ihb]
  | param n => rfl

/-- Encoding of mathematical levels into KC `Level` values (`kernel/level.kc`). -/
def encodeLevel : MLevel → Val
  | .zero     => Val.con "Zero" []
  | .succ a   => Val.con "Succ" [encodeLevel a]
  | .max a b  => Val.con "Max" [encodeLevel a, encodeLevel b]
  | .imax a b => Val.con "IMax" [encodeLevel a, encodeLevel b]
  | .param n  => Val.con "Param" [n]

/-- A KC association list `subst` represents the mathematical substitution `σ`
    when `lookup n subst` evaluates to `(None)` if `σ n = param n`, or to
    `(Some (encodeLevel (σ n)))`. -/
def RepresentsSubst (subst : Val) (σ : Val → MLevel) : Prop :=
  ∀ n : Val,
    (σ n = MLevel.param n ∧
      Eval prog [("k", n), ("alist", subst)] fn_lookup.body (Result.val (Val.con "None" []))) ∨
    Eval prog [("k", n), ("alist", subst)] fn_lookup.body
      (Result.val (Val.con "Some" [encodeLevel (σ n)]))

/-! ### 3. Refinement of `level-instantiate` (`O-LVL-2`) -/

private theorem call_level_instantiate {env : Env} {el es : Expr} {l subst r : Val}
    (hl : Eval prog env el (Result.val l))
    (hs : Eval prog env es (Result.val subst))
    (hb : Eval prog [("l", l), ("subst", subst)] fn_level_instantiate.body (Result.val r)) :
    Eval prog env (Expr.global "level-instantiate" [el, es]) (Result.val r) := by
  apply Eval.global (vs := [l, subst]) (d := fn_level_instantiate)
  · apply EvalList.cons
    · exact hl
    · apply EvalList.cons
      · exact hs
      · exact EvalList.nil _
  · exact lookup_level_instantiate
  · rfl
  · exact hb

/-- O-LVL-2: `level-instantiate` decodes to mathematical level substitution `MLevel.subst`. -/
theorem O_LVL_2_level_instantiate (l : MLevel) (subst : Val) (σ : Val → MLevel)
    (hσ : RepresentsSubst subst σ) :
    Eval prog [("l", encodeLevel l), ("subst", subst)] fn_level_instantiate.body
      (Result.val (encodeLevel (l.subst σ))) := by
  induction l with
  | zero =>
    unfold fn_level_instantiate; dsimp only
    apply Eval.matchE (v := Val.con "Zero" []); · exact Eval.var _ _ _ rfl
    apply MatchClause.conHit (vargs := [])
    · rfl
    · rfl
    exact Eval.var _ _ _ rfl
  | succ a ih =>
    unfold fn_level_instantiate; dsimp only
    apply Eval.matchE (v := Val.con "Succ" [encodeLevel a]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeLevel a])
    · rfl
    · rfl
    apply Eval.con
    apply EvalList.cons
    · exact call_level_instantiate (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) ih
    · exact EvalList.nil _
  | max a b iha ihb =>
    unfold fn_level_instantiate; dsimp only
    apply Eval.matchE (v := Val.con "Max" [encodeLevel a, encodeLevel b]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeLevel a, encodeLevel b])
    · rfl
    · rfl
    apply Eval.con
    apply EvalList.cons
    · exact call_level_instantiate (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) iha
    · apply EvalList.cons
      · exact call_level_instantiate (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) ihb
      · exact EvalList.nil _
  | imax a b iha ihb =>
    unfold fn_level_instantiate; dsimp only
    apply Eval.matchE (v := Val.con "IMax" [encodeLevel a, encodeLevel b]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeLevel a, encodeLevel b])
    · rfl
    · rfl
    apply Eval.con
    apply EvalList.cons
    · exact call_level_instantiate (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) iha
    · apply EvalList.cons
      · exact call_level_instantiate (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) ihb
      · exact EvalList.nil _
  | param n =>
    unfold fn_level_instantiate; dsimp only
    apply Eval.matchE (v := Val.con "Param" [n]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [n])
    · rfl
    · rfl
    cases hσ n with
    | inl hnone =>
      rcases hnone with ⟨heq, hlook⟩
      simp only [MLevel.subst, heq, encodeLevel]
      apply Eval.matchE (v := Val.con "None" [])
      · apply Eval.global (vs := [n, subst]) (d := fn_lookup)
        · apply EvalList.cons; · exact Eval.var _ _ _ rfl
          apply EvalList.cons; · exact Eval.var _ _ _ rfl
          exact EvalList.nil _
        · exact lookup_lookup
        · rfl
        · exact hlook
      · apply MatchClause.conHit (vargs := [])
        · rfl
        · rfl
        · exact Eval.var _ _ _ rfl
    | inr hsome =>
      simp only [MLevel.subst]
      apply Eval.matchE (v := Val.con "Some" [encodeLevel (σ n)])
      · apply Eval.global (vs := [n, subst]) (d := fn_lookup)
        · apply EvalList.cons; · exact Eval.var _ _ _ rfl
          apply EvalList.cons; · exact Eval.var _ _ _ rfl
          exact EvalList.nil _
        · exact lookup_lookup
        · rfl
        · exact hsome
      · apply MatchClause.conMiss; · intro _ h; simp at h
        apply MatchClause.conHit (vargs := [encodeLevel (σ n)])
        · rfl
        · rfl
        · exact Eval.var _ _ _ rfl

/-- Full end-to-end semantic O-LVL-2 theorem: `level-instantiate` computes a level
    whose valuation under any `V` equals `⟦l⟧_{n ↦ ⟦σ(n)⟧_V}`. -/
theorem O_LVL_2_semantic_subst (l : MLevel) (subst : Val) (σ : Val → MLevel)
    (hσ : RepresentsSubst subst σ) :
    ∃ l' : MLevel,
      Eval prog [("l", encodeLevel l), ("subst", subst)] fn_level_instantiate.body
        (Result.val (encodeLevel l')) ∧
      ∀ V : Val → Nat, l'.eval V = l.eval (fun n => (σ n).eval V) :=
  ⟨l.subst σ, O_LVL_2_level_instantiate l subst σ hσ, fun V => MLevel.eval_subst V σ l⟩

/-- Empty-substitution fast path of `instantiate-levels` (`kernel/subst.kc`). -/
theorem O_LVL_2_instantiate_levels_nil (e : Val) :
    Eval prog [("e", e), ("subst", Val.con "Nil" [])] fn_instantiate_levels.body (Result.val e) := by
  unfold fn_instantiate_levels; dsimp only
  apply Eval.matchE (v := Val.con "Nil" []); · exact Eval.var _ _ _ rfl
  apply MatchClause.conHit (vargs := [])
  · rfl
  · rfl
  · exact Eval.var _ _ _ rfl

end Lean4Lisp.Proofs.O_LVL_2
