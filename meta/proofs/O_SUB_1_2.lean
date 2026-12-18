-- meta/proofs/O_SUB_1_2.lean -- Mechanised Lean 4 proofs of obligations O-SUB-1
-- and O-SUB-2 directly over the auto-exported KC AST of kernel/expr.kc and
-- kernel/subst.kc.
--
-- Proves (sorry-free, checked against Lean4Lisp.Kernel.prog):
--   1. MExpr.instantiateAt_eq_of_bvarsBelow: mathematical O-SUB-3
--   2. MExpr.instantiateAt_abstractAt:       mathematical O-SUB-2
--   3. bvars_below_refines:    bvars-below?   refines MExpr.bvarsBelow
--   4. abstract_at_refines:    abstract-at    refines MExpr.abstractAt
--   5. O_SUB_1_instantiate_at: instantiate-at refines MExpr.instantiateAt
--   6. O_SUB_1_instantiate:    instantiate    refines MExpr.instantiateAt · · 0
--   7. O_SUB_2_open_abstract:  for closed e, abstract e k ⇓ e' ∧ open-body e' k ⇓ e

import KCSlice
import O_SUB_3

namespace Lean4Lisp.Proofs.O_SUB_1_2

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.Slice Lean4Lisp.Proofs.O_SUB_3

/-! ### 1. Program lookup lemmas -/

section Lookups
set_option maxRecDepth 4096

theorem lookup_abstract_at :
    lookupProg prog "abstract-at" = some fn_abstract_at := by
  rfl

theorem lookup_abstract :
    lookupProg prog "abstract" = some fn_abstract := by
  rfl

theorem lookup_open_body :
    lookupProg prog "open-body" = some fn_open_body := by
  rfl

end Lookups

/-! ### 2. Mathematical locally nameless expressions and substitution -/

/-- Mathematical Lean 4 expression syntax (`kernel/expr.kc`). -/
inductive MExpr where
  | bvar   (i : Int)
  | fvar   (k : Int)
  | sort   (l : Val)
  | const  (c ls : Val)
  | app    (f a : MExpr)
  | lam    (d b : MExpr)
  | pi     (d b : MExpr)
  | letE   (t x b : MExpr)
  | natLit (n : Val)
  | strLit (cs : Val)
  | proj   (s i : Val) (x : MExpr)

/-- Encoding of `MExpr` into KC `Expr` values (`kernel/expr.kc`). -/
def encodeExpr : MExpr → Val
  | .bvar i      => Val.con "BVar" [Val.int i]
  | .fvar k      => Val.con "FVar" [Val.int k]
  | .sort l      => Val.con "Sort" [l]
  | .const c ls  => Val.con "Const" [c, ls]
  | .app f a     => Val.con "App" [encodeExpr f, encodeExpr a]
  | .lam d b     => Val.con "Lam" [encodeExpr d, encodeExpr b]
  | .pi d b      => Val.con "Pi" [encodeExpr d, encodeExpr b]
  | .letE t x b  => Val.con "Let" [encodeExpr t, encodeExpr x, encodeExpr b]
  | .natLit n    => Val.con "NatLit" [n]
  | .strLit cs   => Val.con "StrLit" [cs]
  | .proj s i x  => Val.con "Proj" [s, i, encodeExpr x]

/-- Mathematical `bvars-below?`: every loose bound variable index is `< off`. -/
def MExpr.bvarsBelow : MExpr → Int → Bool
  | .bvar i, off      => decide (i < off)
  | .app f a, off     => f.bvarsBelow off && a.bvarsBelow off
  | .lam d b, off     => d.bvarsBelow off && b.bvarsBelow (off + 1)
  | .pi d b, off      => d.bvarsBelow off && b.bvarsBelow (off + 1)
  | .letE t x b, off  => t.bvarsBelow off && (x.bvarsBelow off && b.bvarsBelow (off + 1))
  | .proj _ _ x, off  => x.bvarsBelow off
  | _, _              => true

/-- Mathematical `abstract-at`: replace `(FVar k)` by `(BVar off)` under `off` binders. -/
def MExpr.abstractAt : MExpr → Int → Int → MExpr
  | .fvar j, k, off     => if j == k then .bvar off else .fvar j
  | .app f a, k, off    => .app (f.abstractAt k off) (a.abstractAt k off)
  | .lam d b, k, off    => .lam (d.abstractAt k off) (b.abstractAt k (off + 1))
  | .pi d b, k, off     => .pi (d.abstractAt k off) (b.abstractAt k (off + 1))
  | .letE t x b, k, off => .letE (t.abstractAt k off) (x.abstractAt k off) (b.abstractAt k (off + 1))
  | .proj s i x, k, off => .proj s i (x.abstractAt k off)
  | e, _, _             => e

/-- Mathematical `instantiate-at`: replace loose `(BVar off)` by `v` and lower `> off`. -/
def MExpr.instantiateAt : MExpr → MExpr → Int → MExpr
  | .bvar i, v, off     => if i == off then v else if off < i then .bvar (i - 1) else .bvar i
  | .app f a, v, off    => .app (f.instantiateAt v off) (a.instantiateAt v off)
  | .lam d b, v, off    => .lam (d.instantiateAt v off) (b.instantiateAt v (off + 1))
  | .pi d b, v, off     => .pi (d.instantiateAt v off) (b.instantiateAt v (off + 1))
  | .letE t x b, v, off => .letE (t.instantiateAt v off) (x.instantiateAt v off) (b.instantiateAt v (off + 1))
  | .proj s i x, v, off => .proj s i (x.instantiateAt v off)
  | e, _, _             => e

/-- Mathematical O-SUB-3: if `bvarsBelow e off = true`, then `instantiateAt e v off = e`. -/
theorem MExpr.instantiateAt_eq_of_bvarsBelow (e v : MExpr) (off : Int)
    (h : e.bvarsBelow off = true) :
    e.instantiateAt v off = e := by
  induction e generalizing off with
  | bvar i =>
    simp only [MExpr.bvarsBelow, decide_eq_true_eq] at h
    have h1 : (i == off) = false := by simp [beq_eq_false_iff_ne]; omega
    have h2 : ¬(off < i) := by omega
    simp [MExpr.instantiateAt, h1, h2]
  | app f a ihf iha =>
    simp only [MExpr.bvarsBelow, Bool.and_eq_true] at h
    simp [MExpr.instantiateAt, ihf off h.1, iha off h.2]
  | lam d b ihd ihb =>
    simp only [MExpr.bvarsBelow, Bool.and_eq_true] at h
    simp [MExpr.instantiateAt, ihd off h.1, ihb (off + 1) h.2]
  | pi d b ihd ihb =>
    simp only [MExpr.bvarsBelow, Bool.and_eq_true] at h
    simp [MExpr.instantiateAt, ihd off h.1, ihb (off + 1) h.2]
  | letE t x b iht ihx ihb =>
    simp only [MExpr.bvarsBelow, Bool.and_eq_true] at h
    simp [MExpr.instantiateAt, iht off h.1, ihx off h.2.1, ihb (off + 1) h.2.2]
  | proj s i x ihx =>
    simp only [MExpr.bvarsBelow] at h
    simp [MExpr.instantiateAt, ihx off h]
  | fvar _ | sort _ | const _ _ | natLit _ | strLit _ =>
    rfl

/-- Mathematical O-SUB-2: opening with `FVar k` is left-inverse to `abstractAt · k off`
    on terms with all loose bound variables `< off`. -/
theorem MExpr.instantiateAt_abstractAt (e : MExpr) (k off : Int)
    (h : e.bvarsBelow off = true) :
    (e.abstractAt k off).instantiateAt (.fvar k) off = e := by
  induction e generalizing off with
  | bvar i =>
    simp only [MExpr.bvarsBelow, decide_eq_true_eq] at h
    have h1 : (i == off) = false := by simp [beq_eq_false_iff_ne]; omega
    have h2 : ¬(off < i) := by omega
    simp [MExpr.abstractAt, MExpr.instantiateAt, h1, h2]
  | fvar j =>
    by_cases hjk : j = k
    · subst hjk
      simp [MExpr.abstractAt, MExpr.instantiateAt]
    · have hneq : (j == k) = false := by simp [beq_eq_false_iff_ne, hjk]
      simp [MExpr.abstractAt, MExpr.instantiateAt, hneq]
  | app f a ihf iha =>
    simp only [MExpr.bvarsBelow, Bool.and_eq_true] at h
    simp [MExpr.abstractAt, MExpr.instantiateAt, ihf off h.1, iha off h.2]
  | lam d b ihd ihb =>
    simp only [MExpr.bvarsBelow, Bool.and_eq_true] at h
    simp [MExpr.abstractAt, MExpr.instantiateAt, ihd off h.1, ihb (off + 1) h.2]
  | pi d b ihd ihb =>
    simp only [MExpr.bvarsBelow, Bool.and_eq_true] at h
    simp [MExpr.abstractAt, MExpr.instantiateAt, ihd off h.1, ihb (off + 1) h.2]
  | letE t x b iht ihx ihb =>
    simp only [MExpr.bvarsBelow, Bool.and_eq_true] at h
    simp [MExpr.abstractAt, MExpr.instantiateAt, iht off h.1, ihx off h.2.1, ihb (off + 1) h.2.2]
  | proj s i x ihx =>
    simp only [MExpr.bvarsBelow] at h
    simp [MExpr.abstractAt, MExpr.instantiateAt, ihx off h]
  | sort _ | const _ _ | natLit _ | strLit _ =>
    rfl

/-! ### 3. KC evaluation helpers -/

private theorem mk_off_plus_one {env : Env} {off : Int}
    (hl : lookupEnv env "off" = some (Val.int off)) :
    Eval prog env (Expr.prim "+" [Expr.var "off", Expr.int 1]) (Result.val (Val.int (off + 1))) := by
  apply Eval.prim (vs := [Val.int off, Val.int 1])
  · apply EvalList.cons; · exact Eval.var _ _ _ hl
    apply EvalList.cons; · exact Eval.int _ 1
    exact EvalList.nil _
  · rfl

private theorem mk_and_eval {env : Env} {ea eb : Expr} {ba bb : Bool}
    (ha : Eval prog env ea (Result.val (boolVal ba)))
    (hb : Eval prog env eb (Result.val (boolVal bb))) :
    Eval prog env
      (Expr.matchE ea
        [Clause.con "True" [] eb,
         Clause.con "False" [] (Expr.con "False" [])])
      (Result.val (boolVal (ba && bb))) := by
  cases ba with
  | true =>
    simp only [Bool.true_and]
    apply Eval.matchE (v := Val.con "True" [])
    · exact ha
    · apply MatchClause.conHit (vargs := [])
      · rfl
      · rfl
      · exact hb
  | false =>
    simp only [Bool.false_and]
    apply Eval.matchE (v := Val.con "False" [])
    · exact ha
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [])
      · rfl
      · rfl
      · apply Eval.con; exact EvalList.nil _

private theorem call_bvars_below {env : Env} {ee eoff : Expr} {e : MExpr} {off : Int}
    (he : Eval prog env ee (Result.val (encodeExpr e)))
    (hoff : Eval prog env eoff (Result.val (Val.int off)))
    (hb : Eval prog [("e", encodeExpr e), ("off", Val.int off)] fn_bvars_below_p.body
            (Result.val (boolVal (e.bvarsBelow off)))) :
    Eval prog env (Expr.global "bvars-below?" [ee, eoff])
      (Result.val (boolVal (e.bvarsBelow off))) := by
  apply Eval.global (vs := [encodeExpr e, Val.int off]) (d := fn_bvars_below_p)
  · apply EvalList.cons; · exact he
    apply EvalList.cons; · exact hoff
    exact EvalList.nil _
  · exact lookup_bvars_below
  · rfl
  · exact hb

private theorem call_abstract_at {env : Env} {ee ek eoff : Expr} {e : MExpr} {k off : Int}
    (he : Eval prog env ee (Result.val (encodeExpr e)))
    (hk : Eval prog env ek (Result.val (Val.int k)))
    (hoff : Eval prog env eoff (Result.val (Val.int off)))
    (hb : Eval prog [("e", encodeExpr e), ("k", Val.int k), ("off", Val.int off)]
            fn_abstract_at.body (Result.val (encodeExpr (e.abstractAt k off)))) :
    Eval prog env (Expr.global "abstract-at" [ee, ek, eoff])
      (Result.val (encodeExpr (e.abstractAt k off))) := by
  apply Eval.global (vs := [encodeExpr e, Val.int k, Val.int off]) (d := fn_abstract_at)
  · apply EvalList.cons; · exact he
    apply EvalList.cons; · exact hk
    apply EvalList.cons; · exact hoff
    exact EvalList.nil _
  · exact lookup_abstract_at
  · rfl
  · exact hb

private theorem call_instantiate_at {env : Env} {ee ev eoff : Expr} {e v : MExpr} {off : Int}
    (he : Eval prog env ee (Result.val (encodeExpr e)))
    (hv : Eval prog env ev (Result.val (encodeExpr v)))
    (hoff : Eval prog env eoff (Result.val (Val.int off)))
    (hb : Eval prog [("e", encodeExpr e), ("v", encodeExpr v), ("off", Val.int off)]
            fn_instantiate_at.body (Result.val (encodeExpr (e.instantiateAt v off)))) :
    Eval prog env (Expr.global "instantiate-at" [ee, ev, eoff])
      (Result.val (encodeExpr (e.instantiateAt v off))) := by
  apply Eval.global (vs := [encodeExpr e, encodeExpr v, Val.int off]) (d := fn_instantiate_at)
  · apply EvalList.cons; · exact he
    apply EvalList.cons; · exact hv
    apply EvalList.cons; · exact hoff
    exact EvalList.nil _
  · exact lookup_instantiate_at
  · rfl
  · exact hb

/-! ### 4. Refinement of `bvars-below?`, `abstract-at`, and `instantiate-at` -/

/-- `bvars-below?` in `kernel/expr.kc` refines `MExpr.bvarsBelow`. -/
theorem bvars_below_refines (e : MExpr) (off : Int) :
    Eval prog [("e", encodeExpr e), ("off", Val.int off)] fn_bvars_below_p.body
      (Result.val (boolVal (e.bvarsBelow off))) := by
  induction e generalizing off with
  | bvar i =>
    unfold fn_bvars_below_p; dsimp only
    apply Eval.matchE (v := Val.con "BVar" [Val.int i]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conHit (vargs := [Val.int i])
    · rfl
    · rfl
    · apply Eval.prim (vs := [Val.int i, Val.int off])
      · apply EvalList.cons; · exact Eval.var _ _ _ rfl
        apply EvalList.cons; · exact Eval.var _ _ _ rfl
        exact EvalList.nil _
      · rfl
  | app f a ihf iha =>
    unfold fn_bvars_below_p; dsimp only
    apply Eval.matchE (v := Val.con "App" [encodeExpr f, encodeExpr a]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeExpr f, encodeExpr a])
    · rfl
    · rfl
    · exact mk_and_eval
        (call_bvars_below (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihf off))
        (call_bvars_below (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (iha off))
  | lam d b ihd ihb =>
    unfold fn_bvars_below_p; dsimp only
    apply Eval.matchE (v := Val.con "Lam" [encodeExpr d, encodeExpr b]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeExpr d, encodeExpr b])
    · rfl
    · rfl
    · exact mk_and_eval
        (call_bvars_below (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihd off))
        (call_bvars_below (Eval.var _ _ _ rfl) (mk_off_plus_one rfl) (ihb (off + 1)))
  | pi d b ihd ihb =>
    unfold fn_bvars_below_p; dsimp only
    apply Eval.matchE (v := Val.con "Pi" [encodeExpr d, encodeExpr b]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeExpr d, encodeExpr b])
    · rfl
    · rfl
    · exact mk_and_eval
        (call_bvars_below (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihd off))
        (call_bvars_below (Eval.var _ _ _ rfl) (mk_off_plus_one rfl) (ihb (off + 1)))
  | letE t x b iht ihx ihb =>
    unfold fn_bvars_below_p; dsimp only
    apply Eval.matchE (v := Val.con "Let" [encodeExpr t, encodeExpr x, encodeExpr b])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [encodeExpr t, encodeExpr x, encodeExpr b])
      · rfl
      · rfl
      · exact mk_and_eval
          (call_bvars_below (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (iht off))
          (mk_and_eval
            (call_bvars_below (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihx off))
            (call_bvars_below (Eval.var _ _ _ rfl) (mk_off_plus_one rfl) (ihb (off + 1))))
  | proj s i x ihx =>
    unfold fn_bvars_below_p; dsimp only
    apply Eval.matchE (v := Val.con "Proj" [s, i, encodeExpr x]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [s, i, encodeExpr x])
    · rfl
    · rfl
    · simp only [MExpr.bvarsBelow]
      exact call_bvars_below (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihx off)
  | fvar _ | sort _ | const _ _ | natLit _ | strLit _ =>
    unfold fn_bvars_below_p; dsimp only
    apply Eval.matchE (v := encodeExpr _); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.default
    apply Eval.con; exact EvalList.nil _

/-- `abstract-at` in `kernel/subst.kc` refines `MExpr.abstractAt`. -/
theorem abstract_at_refines (e : MExpr) (k off : Int) :
    Eval prog [("e", encodeExpr e), ("k", Val.int k), ("off", Val.int off)]
      fn_abstract_at.body (Result.val (encodeExpr (e.abstractAt k off))) := by
  induction e generalizing off with
  | fvar j =>
    unfold fn_abstract_at; dsimp only
    apply Eval.matchE (v := Val.con "FVar" [Val.int j]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conHit (vargs := [Val.int j])
    · rfl
    · rfl
    · by_cases hjk : j = k
      · subst hjk
        simp only [MExpr.abstractAt, beq_self_eq_true, ↓reduceIte, encodeExpr]
        apply Eval.matchE (v := Val.con "True" [])
        · apply Eval.prim (vs := [Val.int j, Val.int j])
          · apply EvalList.cons; · exact Eval.var _ _ _ rfl
            apply EvalList.cons; · exact Eval.var _ _ _ rfl
            exact EvalList.nil _
          · simp [evalPrim, boolVal]
        · apply MatchClause.conHit (vargs := [])
          · rfl
          · rfl
          · apply Eval.con
            apply EvalList.cons; · exact Eval.var _ _ _ rfl
            exact EvalList.nil _
      · have hneq : (j == k) = false := by simp [beq_eq_false_iff_ne, hjk]
        simp only [MExpr.abstractAt, hneq, Bool.false_eq_true, ↓reduceIte, encodeExpr]
        apply Eval.matchE (v := Val.con "False" [])
        · apply Eval.prim (vs := [Val.int j, Val.int k])
          · apply EvalList.cons; · exact Eval.var _ _ _ rfl
            apply EvalList.cons; · exact Eval.var _ _ _ rfl
            exact EvalList.nil _
          · simp [evalPrim, boolVal, hneq]
        · apply MatchClause.conMiss; · intro _ h; simp at h
          apply MatchClause.conHit (vargs := [])
          · rfl
          · rfl
          · exact Eval.var _ _ _ rfl
  | app f a ihf iha =>
    unfold fn_abstract_at; dsimp only
    apply Eval.matchE (v := Val.con "App" [encodeExpr f, encodeExpr a]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeExpr f, encodeExpr a])
    · rfl
    · rfl
    · apply Eval.con
      apply EvalList.cons
      · exact call_abstract_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihf off)
      · apply EvalList.cons
        · exact call_abstract_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (iha off)
        · exact EvalList.nil _
  | lam d b ihd ihb =>
    unfold fn_abstract_at; dsimp only
    apply Eval.matchE (v := Val.con "Lam" [encodeExpr d, encodeExpr b]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeExpr d, encodeExpr b])
    · rfl
    · rfl
    · apply Eval.con
      apply EvalList.cons
      · exact call_abstract_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihd off)
      · apply EvalList.cons
        · exact call_abstract_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (mk_off_plus_one rfl) (ihb (off + 1))
        · exact EvalList.nil _
  | pi d b ihd ihb =>
    unfold fn_abstract_at; dsimp only
    apply Eval.matchE (v := Val.con "Pi" [encodeExpr d, encodeExpr b]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeExpr d, encodeExpr b])
    · rfl
    · rfl
    · apply Eval.con
      apply EvalList.cons
      · exact call_abstract_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihd off)
      · apply EvalList.cons
        · exact call_abstract_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (mk_off_plus_one rfl) (ihb (off + 1))
        · exact EvalList.nil _
  | letE t x b iht ihx ihb =>
    unfold fn_abstract_at; dsimp only
    apply Eval.matchE (v := Val.con "Let" [encodeExpr t, encodeExpr x, encodeExpr b])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [encodeExpr t, encodeExpr x, encodeExpr b])
      · rfl
      · rfl
      · apply Eval.con
        apply EvalList.cons
        · exact call_abstract_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (iht off)
        · apply EvalList.cons
          · exact call_abstract_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihx off)
          · apply EvalList.cons
            · exact call_abstract_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (mk_off_plus_one rfl) (ihb (off + 1))
            · exact EvalList.nil _
  | proj s i x ihx =>
    unfold fn_abstract_at; dsimp only
    apply Eval.matchE (v := Val.con "Proj" [s, i, encodeExpr x]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [s, i, encodeExpr x])
    · rfl
    · rfl
    · apply Eval.con
      apply EvalList.cons; · exact Eval.var _ _ _ rfl
      apply EvalList.cons; · exact Eval.var _ _ _ rfl
      apply EvalList.cons
      · exact call_abstract_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihx off)
      · exact EvalList.nil _
  | bvar _ | sort _ | const _ _ | natLit _ | strLit _ =>
    unfold fn_abstract_at; dsimp only
    apply Eval.matchE (v := encodeExpr _); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.conMiss; · intro _ h; simp [encodeExpr] at h
    apply MatchClause.default; exact Eval.var _ _ _ rfl

/-- Helper: reduce `instantiate-at` to `instantiate-at-node` when `bvarsBelow = false`. -/
private theorem instantiate_at_step (e v : MExpr) (off : Int)
    (hnode : e.bvarsBelow off = false →
      Eval prog [("e", encodeExpr e), ("v", encodeExpr v), ("off", Val.int off)]
        fn_instantiate_at_node.body (Result.val (encodeExpr (e.instantiateAt v off)))) :
    Eval prog [("e", encodeExpr e), ("v", encodeExpr v), ("off", Val.int off)]
      fn_instantiate_at.body (Result.val (encodeExpr (e.instantiateAt v off))) := by
  cases hbb : e.bvarsBelow off with
  | true =>
    rw [MExpr.instantiateAt_eq_of_bvarsBelow e v off hbb]
    have hb := bvars_below_refines e off
    rw [hbb] at hb
    exact O_SUB_3_short_circuit _ _ _ hb
  | false =>
    have hb := bvars_below_refines e off
    rw [hbb] at hb
    unfold fn_instantiate_at; dsimp only
    apply Eval.matchE (v := Val.con "False" [])
    · apply Eval.global (vs := [encodeExpr e, Val.int off]) (d := fn_bvars_below_p)
      · apply EvalList.cons; · exact Eval.var _ _ _ rfl
        apply EvalList.cons; · exact Eval.var _ _ _ rfl
        exact EvalList.nil _
      · exact lookup_bvars_below
      · rfl
      · exact hb
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [])
      · rfl
      · rfl
      · apply Eval.global (vs := [encodeExpr e, encodeExpr v, Val.int off])
          (d := fn_instantiate_at_node)
        · apply EvalList.cons; · exact Eval.var _ _ _ rfl
          apply EvalList.cons; · exact Eval.var _ _ _ rfl
          apply EvalList.cons; · exact Eval.var _ _ _ rfl
          exact EvalList.nil _
        · exact lookup_instantiate_at_node
        · rfl
        · exact hnode hbb

/-- O-SUB-1: `instantiate-at` in `kernel/subst.kc` refines `MExpr.instantiateAt`. -/
theorem O_SUB_1_instantiate_at (e v : MExpr) (off : Int) :
    Eval prog [("e", encodeExpr e), ("v", encodeExpr v), ("off", Val.int off)]
      fn_instantiate_at.body (Result.val (encodeExpr (e.instantiateAt v off))) := by
  induction e generalizing off with
  | bvar i =>
    apply instantiate_at_step; intro hbb
    simp only [MExpr.bvarsBelow, decide_eq_false_iff_not] at hbb
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "BVar" [Val.int i]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conHit (vargs := [Val.int i])
    · rfl
    · rfl
    · by_cases heq : i = off
      · subst heq
        simp only [MExpr.instantiateAt, beq_self_eq_true, ↓reduceIte]
        apply Eval.matchE (v := Val.con "True" [])
        · apply Eval.prim (vs := [Val.int i, Val.int i])
          · apply EvalList.cons; · exact Eval.var _ _ _ rfl
            apply EvalList.cons; · exact Eval.var _ _ _ rfl
            exact EvalList.nil _
          · simp [evalPrim, boolVal]
        · apply MatchClause.conHit (vargs := [])
          · rfl
          · rfl
          · exact Eval.var _ _ _ rfl
      · have hneq : (i == off) = false := by simp [beq_eq_false_iff_ne, heq]
        have hgt : off < i := by omega
        simp only [MExpr.instantiateAt, hneq, Bool.false_eq_true, ↓reduceIte, hgt, encodeExpr]
        apply Eval.matchE (v := Val.con "False" [])
        · apply Eval.prim (vs := [Val.int i, Val.int off])
          · apply EvalList.cons; · exact Eval.var _ _ _ rfl
            apply EvalList.cons; · exact Eval.var _ _ _ rfl
            exact EvalList.nil _
          · simp [evalPrim, boolVal, hneq]
        · apply MatchClause.conMiss; · intro _ h; simp at h
          apply MatchClause.conHit (vargs := [])
          · rfl
          · rfl
          · apply Eval.matchE (v := Val.con "True" [])
            · apply Eval.prim (vs := [Val.int off, Val.int i])
              · apply EvalList.cons; · exact Eval.var _ _ _ rfl
                apply EvalList.cons; · exact Eval.var _ _ _ rfl
                exact EvalList.nil _
              · simp [evalPrim, boolVal, hgt]
            · apply MatchClause.conHit (vargs := [])
              · rfl
              · rfl
              · apply Eval.con
                apply EvalList.cons
                · apply Eval.prim (vs := [Val.int i, Val.int 1])
                  · apply EvalList.cons; · exact Eval.var _ _ _ rfl
                    apply EvalList.cons; · exact Eval.int _ 1
                    exact EvalList.nil _
                  · rfl
                · exact EvalList.nil _
  | app f a ihf iha =>
    apply instantiate_at_step; intro _
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "App" [encodeExpr f, encodeExpr a]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeExpr f, encodeExpr a])
    · rfl
    · rfl
    · apply Eval.con
      apply EvalList.cons
      · exact call_instantiate_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihf off)
      · apply EvalList.cons
        · exact call_instantiate_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (iha off)
        · exact EvalList.nil _
  | lam d b ihd ihb =>
    apply instantiate_at_step; intro _
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "Lam" [encodeExpr d, encodeExpr b]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeExpr d, encodeExpr b])
    · rfl
    · rfl
    · apply Eval.con
      apply EvalList.cons
      · exact call_instantiate_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihd off)
      · apply EvalList.cons
        · exact call_instantiate_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (mk_off_plus_one rfl) (ihb (off + 1))
        · exact EvalList.nil _
  | pi d b ihd ihb =>
    apply instantiate_at_step; intro _
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "Pi" [encodeExpr d, encodeExpr b]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [encodeExpr d, encodeExpr b])
    · rfl
    · rfl
    · apply Eval.con
      apply EvalList.cons
      · exact call_instantiate_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihd off)
      · apply EvalList.cons
        · exact call_instantiate_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (mk_off_plus_one rfl) (ihb (off + 1))
        · exact EvalList.nil _
  | letE t x b iht ihx ihb =>
    apply instantiate_at_step; intro _
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "Let" [encodeExpr t, encodeExpr x, encodeExpr b])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [encodeExpr t, encodeExpr x, encodeExpr b])
      · rfl
      · rfl
      · apply Eval.con
        apply EvalList.cons
        · exact call_instantiate_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (iht off)
        · apply EvalList.cons
          · exact call_instantiate_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihx off)
          · apply EvalList.cons
            · exact call_instantiate_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (mk_off_plus_one rfl) (ihb (off + 1))
            · exact EvalList.nil _
  | proj s i x ihx =>
    apply instantiate_at_step; intro _
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "Proj" [s, i, encodeExpr x]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conHit (vargs := [s, i, encodeExpr x])
    · rfl
    · rfl
    · apply Eval.con
      apply EvalList.cons; · exact Eval.var _ _ _ rfl
      apply EvalList.cons; · exact Eval.var _ _ _ rfl
      apply EvalList.cons
      · exact call_instantiate_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (ihx off)
      · exact EvalList.nil _
  | fvar _ | sort _ | const _ _ | natLit _ | strLit _ =>
    apply instantiate_at_step; intro hbb
    simp [MExpr.bvarsBelow] at hbb

/-! ### 5. Top-level O-SUB-1 and O-SUB-2 theorems -/

/-- O-SUB-1: `instantiate` in `kernel/subst.kc` decodes to capture-avoiding substitution. -/
theorem O_SUB_1_instantiate (body v : MExpr) :
    Eval prog [("body", encodeExpr body), ("v", encodeExpr v)] fn_instantiate.body
      (Result.val (encodeExpr (body.instantiateAt v 0))) := by
  unfold fn_instantiate; dsimp only
  exact call_instantiate_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.int _ 0)
    (O_SUB_1_instantiate_at body v 0)

/-- O-SUB-2: `open-body` with `(FVar k)` is the exact left inverse of `abstract`
    for every closed expression `e` (`e.bvarsBelow 0 = true`). -/
theorem O_SUB_2_open_abstract (e : MExpr) (k : Int) (hclosed : e.bvarsBelow 0 = true) :
    ∃ e' : Val,
      Eval prog [("e", encodeExpr e), ("k", Val.int k)] fn_abstract.body (Result.val e') ∧
      Eval prog [("body", e'), ("k", Val.int k)] fn_open_body.body (Result.val (encodeExpr e)) := by
  refine ⟨encodeExpr (e.abstractAt k 0), ?_, ?_⟩
  · unfold fn_abstract; dsimp only
    exact call_abstract_at (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) (Eval.int _ 0)
      (abstract_at_refines e k 0)
  · unfold fn_open_body; dsimp only
    have hinv := MExpr.instantiateAt_abstractAt e k 0 hclosed
    have hinst := O_SUB_1_instantiate (e.abstractAt k 0) (.fvar k)
    rw [hinv] at hinst
    apply Eval.global (vs := [encodeExpr (e.abstractAt k 0), encodeExpr (.fvar k)])
      (d := fn_instantiate)
    · apply EvalList.cons; · exact Eval.var _ _ _ rfl
      apply EvalList.cons
      · apply Eval.con
        apply EvalList.cons; · exact Eval.var _ _ _ rfl
        exact EvalList.nil _
      · exact EvalList.nil _
    · exact lookup_instantiate
    · rfl
    · exact hinst

end Lean4Lisp.Proofs.O_SUB_1_2
