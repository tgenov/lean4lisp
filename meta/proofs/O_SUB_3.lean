-- meta/proofs/O_SUB_3.lean -- Mechanised Lean 4 proof of obligation O-SUB-3
-- directly over the auto-exported KC AST of kernel/expr.kc and kernel/subst.kc.
--
-- Obligations proved (sorry-free, checked against Lean4Lisp.Kernel.prog):
--   1. O_SUB_3_short_circuit:
--        bvars-below? e off ⇓ True  →  instantiate-at e v off ⇓ e
--   2. O_SUB_3_instantiate_closed:
--        bvars-below? body 0 ⇓ True →  instantiate body v ⇓ body
--   3. O_SUB_3_node_identity:
--        For every well-formed Expr value e and integer off,
--        bvars-below? e off ⇓ True  →  instantiate-at-node e v off ⇓ e
--        (proved by structural induction on e, matching doc/proofs/O-SUB.md).

import KCSlice

namespace Lean4Lisp.Proofs.O_SUB_3

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.Slice

/-! ### 1. Program lookup lemmas (by reflection on the exported `prog`) -/

theorem lookup_bvar_range :
    lookupProg prog "bvar-range" = some fn_bvar_range := by
  rfl

theorem lookup_int_max :
    lookupProg prog "int-max" = some fn_int_max := by
  rfl

theorem lookup_not :
    lookupProg prog "not" = some fn_not := by
  rfl

theorem lookup_bvars_below :
    lookupProg prog "bvars-below?" = some fn_bvars_below_p := by
  rfl

theorem lookup_instantiate_at :
    lookupProg prog "instantiate-at" = some fn_instantiate_at := by
  rfl

theorem lookup_instantiate_at_node :
    lookupProg prog "instantiate-at-node" = some fn_instantiate_at_node := by
  rfl

theorem lookup_instantiate :
    lookupProg prog "instantiate" = some fn_instantiate := by
  rfl

/-! ### 2. Direct short-circuit soundness of `instantiate-at` and `instantiate` -/

/-- Convenience abbreviation: global call `g args ⇓ r` in `Lean4Lisp.Kernel.prog`. -/
def CallEval (g : String) (args : List Val) (r : Result) : Prop :=
  ∃ d, lookupProg prog g = some d ∧ d.params.length = args.length ∧
       Eval prog (List.zip d.params args) d.body r

/-- O-SUB-3 (short-circuit): if `bvars-below? e off ⇓ True`, then
    `instantiate-at e v off ⇓ e` directly on `fn_instantiate_at`. -/
theorem O_SUB_3_short_circuit (e v off : Val)
    (hb : Eval prog [("e", e), ("off", off)] fn_bvars_below_p.body
            (Result.val (Val.con "True" []))) :
    Eval prog [("e", e), ("v", v), ("off", off)] fn_instantiate_at.body (Result.val e) := by
  unfold fn_instantiate_at
  dsimp only
  apply Eval.matchE (v := Val.con "True" [])
  · apply Eval.global (vs := [e, off]) (d := fn_bvars_below_p)
    · apply EvalList.cons
      · exact Eval.var _ _ _ rfl
      · apply EvalList.cons
        · exact Eval.var _ _ _ rfl
        · exact EvalList.nil _
    · exact lookup_bvars_below
    · rfl
    · exact hb
  · apply MatchClause.conHit (vargs := [])
    · rfl
    · rfl
    · exact Eval.var _ _ _ rfl

/-- Corollary for `instantiate` (`kernel/subst.kc`): substituting any value `v`
    into a closed expression `body` (`bvars-below? body 0 ⇓ True`) yields `body`. -/
theorem O_SUB_3_instantiate_closed (body v : Val)
    (hb : Eval prog [("e", body), ("off", Val.int 0)] fn_bvars_below_p.body
            (Result.val (Val.con "True" []))) :
    Eval prog [("body", body), ("v", v)] fn_instantiate.body (Result.val body) := by
  unfold fn_instantiate
  dsimp only
  apply Eval.global (vs := [body, v, Val.int 0]) (d := fn_instantiate_at)
  · apply EvalList.cons
    · exact Eval.var _ _ _ rfl
    · apply EvalList.cons
      · exact Eval.var _ _ _ rfl
      · apply EvalList.cons
        · exact Eval.int _ 0
        · exact EvalList.nil _
  · exact lookup_instantiate_at
  · rfl
  · exact O_SUB_3_short_circuit body v (Val.int 0) hb

/-! ### 3. Well-formed Expr encoding & inversion lemmas for `bvars-below?` -/

/-- Well-formed KC encoding of `Expr` values (`kernel/expr.kc`). -/
inductive IsExpr : Val → Prop where
  | bvar (i : Int) : IsExpr (Val.con "BVar" [Val.int i])
  | fvar (k : Val) : IsExpr (Val.con "FVar" [k])
  | sort (l : Val) : IsExpr (Val.con "Sort" [l])
  | const (c ls : Val) : IsExpr (Val.con "Const" [c, ls])
  | app (f a : Val) : IsExpr f → IsExpr a → IsExpr (Val.con "App" [f, a])
  | lam (d b : Val) : IsExpr d → IsExpr b → IsExpr (Val.con "Lam" [d, b])
  | pi (d b : Val) : IsExpr d → IsExpr b → IsExpr (Val.con "Pi" [d, b])
  | letE (t x b : Val) : IsExpr t → IsExpr x → IsExpr b → IsExpr (Val.con "Let" [t, x, b])
  | natLit (n : Val) : IsExpr (Val.con "NatLit" [n])
  | strLit (cs : Val) : IsExpr (Val.con "StrLit" [cs])
  | proj (s i x : Val) : IsExpr x → IsExpr (Val.con "Proj" [s, i, x])

/-- Helper: inverting `Eval prog env (Expr.var x) (Result.val v)` when `lookupEnv env x = some w`. -/
private theorem eval_var_eq {env : Env} {x : String} {v w : Val}
    (h : Eval prog env (Expr.var x) (Result.val v))
    (hl : lookupEnv env x = some w) : v = w := by
  cases h with
  | var _ _ _ h' =>
    rw [hl] at h'
    exact Option.some.inj h'.symm

/-- Helper: inverting `Eval prog env (Expr.int n) (Result.val v)`. -/
private theorem eval_int_eq {env : Env} {n : Int} {v : Val}
    (h : Eval prog env (Expr.int n) (Result.val v)) : v = Val.int n := by
  cases h; rfl

/-- Helper: inverting `Eval prog env (Expr.prim "+" [Expr.var "off", Expr.int 1])`. -/
private theorem eval_off_plus_one {env : Env} {off : Int} {v : Val}
    (hl : lookupEnv env "off" = some (Val.int off))
    (h : Eval prog env (Expr.prim "+" [Expr.var "off", Expr.int 1]) (Result.val v)) :
    v = Val.int (off + 1) := by
  cases h with
  | prim _ _ _ vs _ hlist hprim =>
    cases hlist with
    | cons _ _ _ v1 _ h1 hrest =>
      cases hrest with
      | cons _ _ _ v2 _ h2 hnil =>
        cases hnil
        have hv1 := eval_var_eq h1 hl
        have hv2 := eval_int_eq h2
        subst hv1; subst hv2
        simp [evalPrim] at hprim
        exact hprim.symm

/-- Helper: evaluating `(off + 1)` under any env mapping `"off"` to `Val.int off`. -/
private theorem mk_eval_off_plus_one {env : Env} {off : Int}
    (hl : lookupEnv env "off" = some (Val.int off)) :
    Eval prog env (Expr.prim "+" [Expr.var "off", Expr.int 1]) (Result.val (Val.int (off + 1))) := by
  apply Eval.prim (vs := [Val.int off, Val.int 1])
  · apply EvalList.cons
    · exact Eval.var _ _ _ hl
    · apply EvalList.cons
      · exact Eval.int _ 1
      · exact EvalList.nil _
  · rfl

/-- Helper: inverting `and`-desugared `(match a ((True) b) ((False) (False))) ⇓ True`. -/
private theorem invert_and_true {env : Env} {ea eb : Expr}
    (h : Eval prog env
      (Expr.matchE ea
        [Clause.con "True" [] eb,
         Clause.con "False" [] (Expr.con "False" [])])
      (Result.val (Val.con "True" []))) :
    Eval prog env ea (Result.val (Val.con "True" [])) ∧
    Eval prog env eb (Result.val (Val.con "True" [])) := by
  cases h with
  | matchE _ _ _ v _ ha hcl =>
    cases hcl with
    | conHit _ _ _ _ _ _ vargs _ hv _ hb =>
      cases vargs with
      | nil => exact ⟨hv ▸ ha, hb⟩
      | cons _ _ => contradiction
    | conMiss _ _ _ _ _ _ _ _ hcl2 =>
      cases hcl2 with
      | conHit _ _ _ _ _ _ vargs _ _ _ hfalse =>
        generalize hres : Result.val (Val.con "True" []) = r at hfalse
        cases hfalse
        simp at hres
      | conMiss _ _ _ _ _ _ _ _ hcl3 =>
        cases hcl3

/-- Helper: inverting a call to `bvars-below?` on two expressions. -/
private theorem invert_bvars_call {env : Env} {e1 e2 : Expr} {v1 v2 : Val}
    (h : Eval prog env (Expr.global "bvars-below?" [e1, e2]) (Result.val (Val.con "True" [])))
    (he1 : ∀ r, Eval prog env e1 (Result.val r) → r = v1)
    (he2 : ∀ r, Eval prog env e2 (Result.val r) → r = v2) :
    Eval prog [("e", v1), ("off", v2)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
  cases h with
  | global _ _ _ vs d _ hlist hlook _ hbody =>
    rw [lookup_bvars_below] at hlook
    cases hlook
    cases hlist with
    | cons _ _ _ r1 _ hr1 hrest =>
      cases hrest with
      | cons _ _ _ r2 _ hr2 hnil =>
        cases hnil
        have h1 := he1 r1 hr1
        have h2 := he2 r2 hr2
        subst h1; subst h2
        exact hbody

/-- Helper: build `Eval prog env (Expr.global "instantiate-at" [ex, Expr.var "v", eoff]) (Result.val x)`
    from `bvars-below? x off ⇓ True`. -/
private theorem mk_eval_instantiate_at {env : Env} {ex eoff : Expr} {x v off : Val}
    (hx : Eval prog env ex (Result.val x))
    (hv : lookupEnv env "v" = some v)
    (hoff : Eval prog env eoff (Result.val off))
    (hb : Eval prog [("e", x), ("off", off)] fn_bvars_below_p.body
            (Result.val (Val.con "True" []))) :
    Eval prog env (Expr.global "instantiate-at" [ex, Expr.var "v", eoff]) (Result.val x) := by
  apply Eval.global (vs := [x, v, off]) (d := fn_instantiate_at)
  · apply EvalList.cons
    · exact hx
    · apply EvalList.cons
      · exact Eval.var _ _ _ hv
      · apply EvalList.cons
        · exact hoff
        · exact EvalList.nil _
  · exact lookup_instantiate_at
  · rfl
  · exact O_SUB_3_short_circuit x v off hb

/-! ### 4. Main theorem: `O-SUB-3` structural identity for `instantiate-at-node` -/

private theorem eval_not_true_inv {v : Val}
    (h : Eval prog [("b", v)] fn_not.body (Result.val (Val.con "True" []))) :
    v = Val.con "False" [] := by
  unfold fn_not at h; dsimp only at h
  cases h with
  | matchE _ _ _ sv _ hsv hcl =>
    have hv := eval_var_eq hsv rfl; subst hv
    cases hcl with
    | conHit _ _ _ _ _ _ _ _ hveq _ hb =>
      cases hveq
      generalize hr : Result.val (Val.con "True" []) = res at hb
      cases hb; simp at hr
    | conMiss _ _ _ _ _ _ _ _ hcl2 =>
      cases hcl2 with
      | conHit _ _ _ _ _ _ _ _ hveq hlen _ =>
        cases hveq
        have hnil := List.eq_nil_of_length_eq_zero hlen.symm
        simp [hnil]
      | conMiss _ _ _ _ _ _ _ _ hcl3 => cases hcl3

private theorem eval_bvars_below_true_iff {e : Val} {off : Int} :
    Eval prog [("e", e), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ↔
    ∃ r : Int, Eval prog [("e", e)] fn_bvar_range.body (Result.val (Val.int r)) ∧ r ≤ off := by
  constructor
  · intro hb
    unfold fn_bvars_below_p at hb; dsimp only at hb
    cases hb with
    | global _ _ _ vs d _ hargs hl _ hbody =>
      rw [lookup_not] at hl; injection hl with hd; subst hd
      cases hargs with
      | cons _ _ _ v1 _ h1 hnil =>
        cases hnil
        have hv1 := eval_not_true_inv hbody; subst hv1
        cases h1 with
        | prim _ _ _ pvs _ hplist hprim =>
          cases hplist with
          | cons _ _ _ a1 _ ha1 hr1 =>
            cases hr1 with
            | cons _ _ _ a2 _ ha2 hnil2 =>
              cases hnil2
              have ha1' := eval_var_eq ha1 rfl; subst ha1'
              cases ha2 with
              | global _ _ _ rvs rd _ hrargs hrl _ hrbody =>
                rw [lookup_bvar_range] at hrl; injection hrl with hrd; subst hrd
                cases hrargs with
                | cons _ _ _ re _ hre hnil3 =>
                  cases hnil3
                  have hre' := eval_var_eq hre rfl; subst hre'
                  cases a2 with
                  | int r =>
                    simp [evalPrim, boolVal] at hprim
                    exact ⟨r, hrbody, by omega⟩
                  | con _ _ => simp [evalPrim, typeError] at hprim
                  | closure _ _ _ => simp [evalPrim, typeError] at hprim
  · rintro ⟨r, hr, hle⟩
    unfold fn_bvars_below_p; dsimp only
    apply Eval.global (vs := [Val.con "False" []]) (d := fn_not)
    · apply EvalList.cons
      · apply Eval.prim (vs := [Val.int off, Val.int r])
        · apply EvalList.cons
          · exact Eval.var _ _ _ rfl
          · apply EvalList.cons
            · apply Eval.global (vs := [e]) (d := fn_bvar_range)
              · apply EvalList.cons
                · exact Eval.var _ _ _ rfl
                · exact EvalList.nil _
              · exact lookup_bvar_range
              · rfl
              · exact hr
            · exact EvalList.nil _
        · have hlt : ¬(off < r) := by omega
          simp [evalPrim, boolVal, hlt]
      · exact EvalList.nil _
    · exact lookup_not
    · rfl
    · unfold fn_not; dsimp only
      apply Eval.matchE (v := Val.con "False" [])
      · exact Eval.var _ _ _ rfl
      · apply MatchClause.conMiss
        · intro _ h; injection h with htag; simp at htag
        · apply MatchClause.conHit (vargs := [])
          · rfl
          · rfl
          · exact Eval.con _ _ _ _ (EvalList.nil _)

private theorem eval_int_max_inv {x y : Val} {r : Int}
    (h : Eval prog [("a", x), ("b", y)] fn_int_max.body (Result.val (Val.int r))) :
    ∃ ix iy : Int, x = Val.int ix ∧ y = Val.int iy ∧ r = max ix iy := by
  unfold fn_int_max at h; dsimp only at h
  cases h with
  | matchE _ _ _ sv _ hsv hcl =>
    cases hsv with
    | prim _ _ _ pvs _ hplist hprim =>
      cases hplist with
      | cons _ _ _ a1 _ ha1 hr1 =>
        cases hr1 with
        | cons _ _ _ a2 _ ha2 hnil =>
          cases hnil
          have ha1' := eval_var_eq ha1 rfl; subst ha1'
          have ha2' := eval_var_eq ha2 rfl; subst ha2'
          cases a1 with
          | int ix =>
            cases a2 with
            | int iy =>
              simp [evalPrim, boolVal] at hprim
              subst hprim
              cases hcl with
              | conHit _ _ _ _ _ _ _ _ hveq _ hb =>
                have hlt : ix < iy := by
                  by_cases h : ix < iy
                  · exact h
                  · simp [h] at hveq
                have hr := eval_var_eq hb rfl; injection hr with hr'
                exact ⟨ix, iy, rfl, rfl, by omega⟩
              | conMiss _ _ _ _ _ _ _ hmiss hcl2 =>
                cases hcl2 with
                | conHit _ _ _ _ _ _ _ _ hveq _ hb =>
                  have hge : ¬(ix < iy) := by
                    intro hlt; simp [hlt] at hveq
                  have hr := eval_var_eq hb rfl; injection hr with hr'
                  exact ⟨ix, iy, rfl, rfl, by omega⟩
                | conMiss _ _ _ _ _ _ _ _ hcl3 => cases hcl3
            | con _ _ => simp [evalPrim, typeError] at hprim
            | closure _ _ _ => simp [evalPrim, typeError] at hprim
          | con _ _ => simp [evalPrim, typeError] at hprim
          | closure _ _ _ => simp [evalPrim, typeError] at hprim

private theorem eval_bvar_range_call_inv {env : Env} {ex : Expr} {x v : Val}
    (h : Eval prog env (Expr.global "bvar-range" [ex]) (Result.val v))
    (hx : ∀ w, Eval prog env ex (Result.val w) → w = x) :
    Eval prog [("e", x)] fn_bvar_range.body (Result.val v) := by
  cases h with
  | global _ _ _ vs d _ hargs hl _ hbody =>
    rw [lookup_bvar_range] at hl; injection hl with hd; subst hd
    cases hargs with
    | cons _ _ _ v1 _ h1 hnil =>
      cases hnil; have h1' := hx v1 h1; subst h1'; exact hbody

private theorem eval_int_max_call_inv {env : Env} {ea eb : Expr} {r : Int}
    (h : Eval prog env (Expr.global "int-max" [ea, eb]) (Result.val (Val.int r))) :
    ∃ ix iy : Int,
      Eval prog env ea (Result.val (Val.int ix)) ∧
      Eval prog env eb (Result.val (Val.int iy)) ∧
      r = max ix iy := by
  cases h with
  | global _ _ _ vs d _ hargs hl _ hbody =>
    rw [lookup_int_max] at hl; injection hl with hd; subst hd
    cases hargs with
    | cons _ _ _ v1 _ h1 hr1 =>
      cases hr1 with
      | cons _ _ _ v2 _ h2 hnil =>
        cases hnil
        rcases eval_int_max_inv hbody with ⟨ix, iy, rfl, rfl, hr⟩
        exact ⟨ix, iy, h1, h2, hr⟩

private theorem eval_sub_one_inv {env : Env} {ea : Expr} {r : Int}
    (h : Eval prog env (Expr.prim "-" [ea, Expr.int 1]) (Result.val (Val.int r))) :
    ∃ ix : Int, Eval prog env ea (Result.val (Val.int ix)) ∧ r = ix - 1 := by
  cases h with
  | prim _ _ _ vs _ hargs hprim =>
    cases hargs with
    | cons _ _ _ v1 _ h1 hr1 =>
      cases hr1 with
      | cons _ _ _ v2 _ h2 hnil =>
        cases hnil; cases h2
        cases v1 with
        | int ix => simp [evalPrim] at hprim; exact ⟨ix, h1, hprim.symm⟩
        | con _ _ => simp [evalPrim, typeError] at hprim
        | closure _ _ _ => simp [evalPrim, typeError] at hprim

/-- O-SUB-3 (full semantic identity, `doc/proofs/O-SUB.md`):
    For every well-formed `Expr` value `e`, every value `v`, and every integer `off`,
    if `bvars-below? e off ⇓ True` then `instantiate-at-node e v off ⇓ e`. -/
theorem O_SUB_3_node_identity (e : Val) (he : IsExpr e) (v : Val) (off : Int)
    (hb : Eval prog [("e", e), ("off", Val.int off)] fn_bvars_below_p.body
            (Result.val (Val.con "True" []))) :
    Eval prog [("e", e), ("v", v), ("off", Val.int off)] fn_instantiate_at_node.body
      (Result.val e) := by
  rcases eval_bvars_below_true_iff.mp hb with ⟨r, hr, hle⟩
  cases he with
  | bvar i =>
    have hi : i < off := by
      unfold fn_bvar_range at hr; dsimp only at hr
      cases hr with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl; subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ hveq _ hbody =>
          cases hveq
          cases hbody with
          | matchE _ _ _ sv2 _ hsv2 hcl2 =>
            cases hsv2 with
            | prim _ _ _ pvs _ hplist hprim =>
              cases hplist with
              | cons _ _ _ a1 _ ha1 hr1 =>
                cases hr1 with
                | cons _ _ _ a2 _ ha2 hnil =>
                  cases hnil; cases ha2
                  have ha1' := eval_var_eq ha1 rfl; subst ha1'
                  simp [evalPrim, boolVal] at hprim; subst hprim
                  cases hcl2 with
                  | conHit _ _ _ _ _ _ _ _ hveq2 _ hb2 =>
                    have hlt : i < 0 := by
                      by_cases h : i < 0
                      · exact h
                      · simp [h] at hveq2
                    cases hb2; omega
                  | conMiss _ _ _ _ _ _ _ _ hcl3 =>
                    cases hcl3 with
                    | conHit _ _ _ _ _ _ _ _ hveq2 _ hb2 =>
                      have hge : ¬(i < 0) := by intro hlt; simp [hlt] at hveq2
                      cases hb2 with
                      | prim _ _ _ pvs2 _ hplist2 hprim2 =>
                        cases hplist2 with
                        | cons _ _ _ b1 _ hb1 hr2 =>
                          cases hr2 with
                          | cons _ _ _ b2 _ hb2' hnil2 =>
                            cases hnil2; cases hb2'
                            have hb1' := eval_var_eq hb1 rfl; subst hb1'
                            simp [evalPrim] at hprim2; omega
                    | conMiss _ _ _ _ _ _ _ _ hcl4 => cases hcl4
        | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [Val.int i] rfl)
    have hneq : (i == off) = false := by
      simp [beq_eq_false_iff_ne]
      omega
    have hnotgt : ¬(off < i) := by omega
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "BVar" [Val.int i])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conHit (vargs := [Val.int i])
      · rfl
      · rfl
      · -- (= i off) evaluates to False
        apply Eval.matchE (v := Val.con "False" [])
        · apply Eval.prim (vs := [Val.int i, Val.int off])
          · apply EvalList.cons
            · exact Eval.var _ _ _ rfl
            · apply EvalList.cons
              · exact Eval.var _ _ _ rfl
              · exact EvalList.nil _
          · simp [evalPrim, boolVal, hneq]
        · apply MatchClause.conMiss
          · intro _ h; simp at h
          · apply MatchClause.conHit (vargs := [])
            · rfl
            · rfl
            · -- (< off i) evaluates to False
              apply Eval.matchE (v := Val.con "False" [])
              · apply Eval.prim (vs := [Val.int off, Val.int i])
                · apply EvalList.cons
                  · exact Eval.var _ _ _ rfl
                  · apply EvalList.cons
                    · exact Eval.var _ _ _ rfl
                    · exact EvalList.nil _
                · simp [evalPrim, boolVal, hnotgt]
              · apply MatchClause.conMiss
                · intro _ h; simp at h
                · apply MatchClause.conHit (vargs := [])
                  · rfl
                  · rfl
                  · exact Eval.var _ _ _ rfl
  | app f a _ _ =>
    have ⟨hf, ha⟩ :
        Eval prog [("e", f), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∧
        Eval prog [("e", a), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
      unfold fn_bvar_range at hr; dsimp only at hr
      cases hr with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl; subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
        | conMiss _ _ _ _ _ _ _ _ hcl2 =>
          cases hcl2 with
          | conHit _ _ _ _ _ _ _ _ hveq _ hbody =>
            cases hveq
            rcases eval_int_max_call_inv hbody with ⟨rf, ra, hrf, hra, rfl⟩
            exact ⟨eval_bvars_below_true_iff.mpr ⟨rf, eval_bvar_range_call_inv hrf (fun _ h => eval_var_eq h rfl), by omega⟩,
                   eval_bvars_below_true_iff.mpr ⟨ra, eval_bvar_range_call_inv hra (fun _ h => eval_var_eq h rfl), by omega⟩⟩
          | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [f, a] rfl)
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "App" [f, a])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss
      · intro _ h; simp at h
      · apply MatchClause.conHit (vargs := [f, a])
        · rfl
        · rfl
        · apply Eval.con
          apply EvalList.cons
          · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) hf
          · apply EvalList.cons
            · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) ha
            · exact EvalList.nil _
  | lam d b _ _ =>
    have ⟨hd, hb'⟩ :
        Eval prog [("e", d), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∧
        Eval prog [("e", b), ("off", Val.int (off + 1))] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
      unfold fn_bvar_range at hr; dsimp only at hr
      cases hr with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl; subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
        | conMiss _ _ _ _ _ _ _ _ hcl2 =>
          cases hcl2 with
          | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
          | conMiss _ _ _ _ _ _ _ _ hcl3 =>
            cases hcl3 with
            | conHit _ _ _ _ _ _ _ _ hveq _ hbody =>
              cases hveq
              rcases eval_int_max_call_inv hbody with ⟨rd, rb0, hrd, hrb0, rfl⟩
              rcases eval_int_max_call_inv hrb0 with ⟨r0, rbm, hr0, hrbm, rfl⟩
              cases hr0
              rcases eval_sub_one_inv hrbm with ⟨rb, hrb, rfl⟩
              exact ⟨eval_bvars_below_true_iff.mpr ⟨rd, eval_bvar_range_call_inv hrd (fun _ h => eval_var_eq h rfl), by omega⟩,
                     eval_bvars_below_true_iff.mpr ⟨rb, eval_bvar_range_call_inv hrb (fun _ h => eval_var_eq h rfl), by omega⟩⟩
            | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [d, b] rfl)
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "Lam" [d, b])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [d, b])
      · rfl
      · rfl
      · apply Eval.con
        apply EvalList.cons
        · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) hd
        · apply EvalList.cons
          · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (mk_eval_off_plus_one rfl) hb'
          · exact EvalList.nil _
  | pi d b _ _ =>
    have ⟨hd, hb'⟩ :
        Eval prog [("e", d), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∧
        Eval prog [("e", b), ("off", Val.int (off + 1))] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
      unfold fn_bvar_range at hr; dsimp only at hr
      cases hr with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl; subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
        | conMiss _ _ _ _ _ _ _ _ hcl2 =>
          cases hcl2 with
          | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
          | conMiss _ _ _ _ _ _ _ _ hcl3 =>
            cases hcl3 with
            | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
            | conMiss _ _ _ _ _ _ _ _ hcl4 =>
              cases hcl4 with
              | conHit _ _ _ _ _ _ _ _ hveq _ hbody =>
                cases hveq
                rcases eval_int_max_call_inv hbody with ⟨rd, rb0, hrd, hrb0, rfl⟩
                rcases eval_int_max_call_inv hrb0 with ⟨r0, rbm, hr0, hrbm, rfl⟩
                cases hr0
                rcases eval_sub_one_inv hrbm with ⟨rb, hrb, rfl⟩
                exact ⟨eval_bvars_below_true_iff.mpr ⟨rd, eval_bvar_range_call_inv hrd (fun _ h => eval_var_eq h rfl), by omega⟩,
                       eval_bvars_below_true_iff.mpr ⟨rb, eval_bvar_range_call_inv hrb (fun _ h => eval_var_eq h rfl), by omega⟩⟩
              | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [d, b] rfl)
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "Pi" [d, b])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [d, b])
      · rfl
      · rfl
      · apply Eval.con
        apply EvalList.cons
        · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) hd
        · apply EvalList.cons
          · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (mk_eval_off_plus_one rfl) hb'
          · exact EvalList.nil _
  | letE t x b _ _ _ =>
    have ⟨ht, hx, hb'⟩ :
        Eval prog [("e", t), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∧
        Eval prog [("e", x), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∧
        Eval prog [("e", b), ("off", Val.int (off + 1))] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
      unfold fn_bvar_range at hr; dsimp only at hr
      cases hr with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl; subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
        | conMiss _ _ _ _ _ _ _ _ hcl2 =>
          cases hcl2 with
          | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
          | conMiss _ _ _ _ _ _ _ _ hcl3 =>
            cases hcl3 with
            | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
            | conMiss _ _ _ _ _ _ _ _ hcl4 =>
              cases hcl4 with
              | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
              | conMiss _ _ _ _ _ _ _ _ hcl5 =>
                cases hcl5 with
                | conHit _ _ _ _ _ _ _ _ hveq _ hbody =>
                  cases hveq
                  rcases eval_int_max_call_inv hbody with ⟨rt, rxb, hrt, hrxb, rfl⟩
                  rcases eval_int_max_call_inv hrxb with ⟨rx, rb0, hrx, hrb0, rfl⟩
                  rcases eval_int_max_call_inv hrb0 with ⟨r0, rbm, hr0, hrbm, rfl⟩
                  cases hr0
                  rcases eval_sub_one_inv hrbm with ⟨rb, hrb, rfl⟩
                  exact ⟨eval_bvars_below_true_iff.mpr ⟨rt, eval_bvar_range_call_inv hrt (fun _ h => eval_var_eq h rfl), by omega⟩,
                         eval_bvars_below_true_iff.mpr ⟨rx, eval_bvar_range_call_inv hrx (fun _ h => eval_var_eq h rfl), by omega⟩,
                         eval_bvars_below_true_iff.mpr ⟨rb, eval_bvar_range_call_inv hrb (fun _ h => eval_var_eq h rfl), by omega⟩⟩
                | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [t, x, b] rfl)
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "Let" [t, x, b])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [t, x, b])
      · rfl
      · rfl
      · apply Eval.con
        apply EvalList.cons
        · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) ht
        · apply EvalList.cons
          · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) hx
          · apply EvalList.cons
            · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (mk_eval_off_plus_one rfl) hb'
            · exact EvalList.nil _
  | proj s i x _ =>
    have hx :
        Eval prog [("e", x), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
      unfold fn_bvar_range at hr; dsimp only at hr
      cases hr with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl; subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
        | conMiss _ _ _ _ _ _ _ _ hcl2 =>
          cases hcl2 with
          | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
          | conMiss _ _ _ _ _ _ _ _ hcl3 =>
            cases hcl3 with
            | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
            | conMiss _ _ _ _ _ _ _ _ hcl4 =>
              cases hcl4 with
              | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
              | conMiss _ _ _ _ _ _ _ _ hcl5 =>
                cases hcl5 with
                | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
                | conMiss _ _ _ _ _ _ _ _ hcl6 =>
                  cases hcl6 with
                  | conHit _ _ _ _ _ _ _ _ hveq _ hbody =>
                    cases hveq
                    exact eval_bvars_below_true_iff.mpr ⟨r, eval_bvar_range_call_inv hbody (fun _ h => eval_var_eq h rfl), hle⟩
                  | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [s, i, x] rfl)
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "Proj" [s, i, x])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [s, i, x])
      · rfl
      · rfl
      · apply Eval.con
        apply EvalList.cons
        · exact Eval.var _ _ _ rfl
        · apply EvalList.cons
          · exact Eval.var _ _ _ rfl
          · apply EvalList.cons
            · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) hx
            · exact EvalList.nil _
  | fvar k =>
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "FVar" [k]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.default; exact Eval.var _ _ _ rfl
  | sort l =>
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "Sort" [l]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.default; exact Eval.var _ _ _ rfl
  | const c ls =>
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "Const" [c, ls]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.default; exact Eval.var _ _ _ rfl
  | natLit n =>
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "NatLit" [n]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.default; exact Eval.var _ _ _ rfl
  | strLit cs =>
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "StrLit" [cs]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.default; exact Eval.var _ _ _ rfl

end Lean4Lisp.Proofs.O_SUB_3
