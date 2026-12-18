-- meta/proofs/O_LVL_1.lean -- Mechanised Lean 4 proof of obligation O-LVL-1
-- directly over the auto-exported KC AST of kernel/level.kc.
--
-- Proves (sorry-free, checked against Lean4Lisp.Kernel.prog):
--   1. valEq_eq_some_true & valEq_ne_of_some_false: soundness of KC structural equality
--   2. zero_status_sound (SPEC §3.3 L-ZERO):
--        zero-status (encodeLevel l) ⇓ StZero → ∀ V, l.eval V = 0
--        zero-status (encodeLevel l) ⇓ StPos  → ∀ V, 1 ≤ l.eval V
--   3. normal_form_sound (SPEC §3.3 step 2):
--        normal-form (encodeLevel l) ⇓ v → ∃ nf, v = encodeNF nf ∧ ∀ V, nf.eval V = l.eval V
--   4. nf_leq_sound (SPEC §3.3 step 3):
--        nf<= (encodeNF a) (encodeNF b) ⇓ True → ∀ V, a.eval V ≤ b.eval V
--   5. level_split_sound (SPEC §3.3 step 1):
--        level-split ps (encodeLevel a) (encodeLevel b) ⇓ True → ∀ V, a.eval V ≤ b.eval V
--   6. O_LVL_1_level_leq_sound (SPEC §3.2, §3.3):
--        level<= (encodeLevel a) (encodeLevel b) ⇓ True → ∀ V, a.eval V ≤ b.eval V
--   7. O_LVL_1_level_equiv_sound (SPEC §3.2):
--        level-equiv (encodeLevel a) (encodeLevel b) ⇓ True → ∀ V, a.eval V = b.eval V

import KCSlice
import O_LVL_2

namespace Lean4Lisp.Proofs.O_LVL_1

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.Slice Lean4Lisp.Proofs.O_LVL_2

/-! ### 1. Program lookup lemmas (by reflection on `Lean4Lisp.Kernel.prog`) -/

section Lookups
set_option maxRecDepth 4096

theorem lookup_not : lookupProg prog "not" = some fn_not := rfl
theorem lookup_int_lt_eq : lookupProg prog "int<=" = some fn_int_lt_eq := rfl
theorem lookup_int_max : lookupProg prog "int-max" = some fn_int_max := rfl
theorem lookup_zero_status : lookupProg prog "zero-status" = some fn_zero_status := rfl
theorem lookup_shift_offsets : lookupProg prog "shift-offsets" = some fn_shift_offsets := rfl
theorem lookup_nf_shift : lookupProg prog "nf-shift" = some fn_nf_shift := rfl
theorem lookup_insert_offset : lookupProg prog "insert-offset" = some fn_insert_offset := rfl
theorem lookup_merge_offsets : lookupProg prog "merge-offsets" = some fn_merge_offsets := rfl
theorem lookup_nf_max : lookupProg prog "nf-max" = some fn_nf_max := rfl
theorem lookup_normal_form : lookupProg prog "normal-form" = some fn_normal_form := rfl
theorem lookup_max_offset : lookupProg prog "max-offset" = some fn_max_offset := rfl
theorem lookup_covered_p : lookupProg prog "covered?" = some fn_covered_p := rfl
theorem lookup_nf_lt_eq : lookupProg prog "nf<=" = some fn_nf_lt_eq := rfl
theorem lookup_level_split : lookupProg prog "level-split" = some fn_level_split := rfl
theorem lookup_level_lt_eq : lookupProg prog "level<=" = some fn_level_lt_eq := rfl
theorem lookup_level_equiv : lookupProg prog "level-equiv" = some fn_level_equiv := rfl

end Lookups

/-! ### 2. Structural equality soundness (`valEq`) and `encodeLevel` injectivity -/

mutual
  theorem valEq_eq_some_true : ∀ (a b : Val), valEq a b = some true → a = b
    | Val.int x, Val.int y, h => by
        simp [valEq] at h
        rw [h]
    | Val.con t1 a1, Val.con t2 a2, h => by
        simp only [valEq] at h
        cases hcond : (t1 != t2 || a1.length != a2.length) with
        | true => simp [hcond] at h
        | false =>
          simp [hcond] at h
          have ht : t1 = t2 := by
            have h1 : (t1 == t2) = true := by
              cases hb : (t1 == t2) <;> simp [bne, hb] at hcond ⊢
            exact eq_of_beq h1
          have ha : a1 = a2 := valListEq_eq_some_true a1 a2 h
          rw [ht, ha]
    | Val.closure _ _ _, _, h => by simp [valEq] at h
    | Val.int _, Val.closure _ _ _, h => by simp [valEq] at h
    | Val.con _ _, Val.closure _ _ _, h => by simp [valEq] at h
    | Val.int _, Val.con _ _, h => by simp [valEq] at h
    | Val.con _ _, Val.int _, h => by simp [valEq] at h

  theorem valListEq_eq_some_true : ∀ (xs ys : List Val), valListEq xs ys = some true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
        simp only [valListEq] at h
        cases hxy : valEq x y with
        | none => rw [hxy] at h; cases h
        | some b =>
          cases b with
          | false => rw [hxy] at h; cases h
          | true =>
            rw [hxy] at h
            rw [valEq_eq_some_true x y hxy, valListEq_eq_some_true xs ys h]
    | [], _ :: _, h => by simp [valListEq] at h
    | _ :: _, [], h => by simp [valListEq] at h
end

mutual
  theorem valEq_self_ne_false : ∀ (a : Val), valEq a a ≠ some false
    | Val.int x => by simp [valEq]
    | Val.con t xs => by
        simp only [valEq, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact valListEq_self_ne_false xs
    | Val.closure _ _ _ => by simp [valEq]

  theorem valListEq_self_ne_false : ∀ (xs : List Val), valListEq xs xs ≠ some false
    | [] => by simp [valListEq]
    | x :: xs => by
        simp only [valListEq]
        cases hx : valEq x x with
        | none => simp
        | some b =>
          cases b with
          | false => exact absurd hx (valEq_self_ne_false x)
          | true => exact valListEq_self_ne_false xs
end

theorem valEq_ne_of_some_false {a b : Val} (h : valEq a b = some false) : a ≠ b := by
  intro heq
  subst heq
  exact valEq_self_ne_false a h

theorem encodeLevel_injective : ∀ {a b : MLevel}, encodeLevel a = encodeLevel b → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => by
      simp [encodeLevel] at h
      rw [encodeLevel_injective h]
  | .max a1 a2, .max b1 b2, h => by
      simp [encodeLevel] at h
      rw [encodeLevel_injective h.1, encodeLevel_injective h.2]
  | .imax a1 a2, .imax b1 b2, h => by
      simp [encodeLevel] at h
      rw [encodeLevel_injective h.1, encodeLevel_injective h.2]
  | .param n1, .param n2, h => by
      simp [encodeLevel] at h
      rw [h]
  | .zero, .succ _, h | .zero, .max _ _, h | .zero, .imax _ _, h | .zero, .param _, h
  | .succ _, .zero, h | .succ _, .max _ _, h | .succ _, .imax _ _, h | .succ _, .param _, h
  | .max _ _, .zero, h | .max _ _, .succ _, h | .max _ _, .imax _ _, h | .max _ _, .param _, h
  | .imax _ _, .zero, h | .imax _ _, .succ _, h | .imax _ _, .max _ _, h | .imax _ _, .param _, h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max _ _, h | .param _, .imax _ _, h => by
      simp [encodeLevel] at h

/-! ### 3. Big-step `Eval` & `MatchClause` inversion helpers -/

private theorem eval_var_inv {env : Env} {x : String} {r : Result}
    (h : Eval prog env (Expr.var x) r) :
    ∃ v, lookupEnv env x = some v ∧ r = Result.val v := by
  cases h with
  | var _ _ v hv => exact ⟨v, hv, rfl⟩

private theorem eval_var_eq {env : Env} {x : String} {v w : Val}
    (h : Eval prog env (Expr.var x) (Result.val w))
    (hl : lookupEnv env x = some v) : w = v := by
  rcases eval_var_inv h with ⟨v', hl', he⟩
  rw [hl] at hl'; injection hl' with hv; injection he with he'; rw [he', hv]

private theorem eval_int_inv {env : Env} {n : Int} {r : Result}
    (h : Eval prog env (Expr.int n) r) :
    r = Result.val (Val.int n) := by
  cases h; rfl

private theorem eval_con_inv {env : Env} {tag : String} {args : List Expr} {r : Result}
    (h : Eval prog env (Expr.con tag args) r) :
    ∃ vs, EvalList prog env args vs ∧ r = Result.val (Val.con tag vs) := by
  cases h with
  | con _ _ _ vs hvs => exact ⟨vs, hvs, rfl⟩

private theorem eval_prim_inv {env : Env} {op : String} {args : List Expr} {r : Result}
    (h : Eval prog env (Expr.prim op args) r) :
    ∃ vs, EvalList prog env args vs ∧ evalPrim op vs = r := by
  cases h with
  | prim _ _ _ vs _ hvs hp => exact ⟨vs, hvs, hp⟩

private theorem eval_global_inv {env : Env} {g : String} {args : List Expr} {r : Result}
    (h : Eval prog env (Expr.global g args) r) :
    ∃ vs d, EvalList prog env args vs ∧ lookupProg prog g = some d ∧
      d.params.length = vs.length ∧ Eval prog (List.zip d.params vs) d.body r := by
  cases h with
  | global _ _ _ vs d _ hvs hlook hlen hbody => exact ⟨vs, d, hvs, hlook, hlen, hbody⟩

private theorem eval_letE_inv {env : Env} {x : String} {e1 e2 : Expr} {r : Result}
    (h : Eval prog env (Expr.letE x e1 e2) r) :
    ∃ v, Eval prog env e1 (Result.val v) ∧ Eval prog ((x, v) :: env) e2 r := by
  cases h with
  | letE _ _ _ _ v _ h1 h2 => exact ⟨v, h1, h2⟩

private theorem eval_matchE_inv {env : Env} {scrut : Expr} {clauses : List Clause} {r : Result}
    (h : Eval prog env (Expr.matchE scrut clauses) r) :
    ∃ v, Eval prog env scrut (Result.val v) ∧ MatchClause prog env v clauses r := by
  cases h with
  | matchE _ _ _ v _ hs hm => exact ⟨v, hs, hm⟩

private theorem eval_abort_val_false {env : Env} {te pe : Expr} {v : Val}
    (h : Eval prog env (Expr.abort te pe) (Result.val v)) : False := by
  cases h

private theorem evalList_nil_inv {env : Env} {vs : List Val}
    (h : EvalList prog env [] vs) : vs = [] := by
  cases h; rfl

private theorem evalList_cons_inv {env : Env} {e : Expr} {es : List Expr} {vs : List Val}
    (h : EvalList prog env (e :: es) vs) :
    ∃ v vs', vs = v :: vs' ∧ Eval prog env e (Result.val v) ∧ EvalList prog env es vs' := by
  cases h with
  | cons _ _ _ v vs' he hes => exact ⟨v, vs', rfl, he, hes⟩

private theorem evalList_1_inv {env : Env} {e1 : Expr} {vs : List Val}
    (h : EvalList prog env [e1] vs) :
    ∃ v1, vs = [v1] ∧ Eval prog env e1 (Result.val v1) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rw [evalList_nil_inv hrest]
  exact ⟨v1, rfl, h1⟩

private theorem evalList_2_inv {env : Env} {e1 e2 : Expr} {vs : List Val}
    (h : EvalList prog env [e1, e2] vs) :
    ∃ v1 v2, vs = [v1, v2] ∧ Eval prog env e1 (Result.val v1) ∧ Eval prog env e2 (Result.val v2) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rcases evalList_1_inv hrest with ⟨v2, rfl, h2⟩
  exact ⟨v1, v2, rfl, h1, h2⟩

private theorem evalList_3_inv {env : Env} {e1 e2 e3 : Expr} {vs : List Val}
    (h : EvalList prog env [e1, e2, e3] vs) :
    ∃ v1 v2 v3, vs = [v1, v2, v3] ∧
      Eval prog env e1 (Result.val v1) ∧
      Eval prog env e2 (Result.val v2) ∧
      Eval prog env e3 (Result.val v3) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rcases evalList_2_inv hrest with ⟨v2, v3, rfl, h2, h3⟩
  exact ⟨v1, v2, v3, rfl, h1, h2, h3⟩

private theorem matchClause_con_hit {env : Env} {tag : String} {vars : List String} {body : Expr}
    {rest : List Clause} {vargs : List Val} {r : Result}
    (hlen : vars.length = vargs.length)
    (h : MatchClause prog env (Val.con tag vargs) (Clause.con tag vars body :: rest) r) :
    Eval prog (List.zip vars vargs ++ env) body r := by
  cases h with
  | conHit _ _ _ _ _ _ _ _ heq _ hbody =>
    injection heq with _ hv; subst hv; exact hbody
  | conMiss _ _ _ _ _ _ _ hmiss _ =>
    exact absurd hlen (hmiss vargs rfl)

private theorem matchClause_con_miss {env : Env} {t1 t2 : String} {vargs : List Val}
    {vars : List String} {body : Expr} {rest : List Clause} {r : Result}
    (hne : t1 ≠ t2)
    (h : MatchClause prog env (Val.con t1 vargs) (Clause.con t2 vars body :: rest) r) :
    MatchClause prog env (Val.con t1 vargs) rest r := by
  cases h with
  | conHit _ _ _ _ _ _ _ _ heq _ _ =>
    injection heq with ht; exact absurd ht hne
  | conMiss _ _ _ _ _ _ _ _ hrest => exact hrest

private theorem matchClause_nil_false {env : Env} {v : Val} {r : Result}
    (h : MatchClause prog env v [] r) : False := by
  cases h

private theorem vargs_nil_of_len0 {vargs : List Val} (h : ([] : List String).length = vargs.length) :
    vargs = [] := by
  cases vargs with
  | nil => rfl
  | cons _ _ => simp at h

/-! ### 4. Primitive / helper inversion (`not`, `int<=`, `int-max`) -/

private theorem eval_not_inv {b : Bool} {r : Val}
    (h : Eval prog [("b", boolVal b)] fn_not.body (Result.val r)) :
    r = boolVal (!b) := by
  unfold fn_not at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨v, hv, hm⟩
  cases eval_var_eq hv rfl
  cases b with
  | true =>
    have hbody := matchClause_con_hit rfl hm
    rcases eval_con_inv hbody with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr
    injection hr
  | false =>
    have hm2 := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm2
    rcases eval_con_inv hbody with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr
    injection hr

private theorem eval_int_lt_eq_true_inv {a b : Int}
    (h : Eval prog [("a", Val.int a), ("b", Val.int b)] fn_int_lt_eq.body
      (Result.val (Val.con "True" []))) :
    a ≤ b := by
  unfold fn_int_lt_eq at h; dsimp only at h
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [lookup_not] at hlook; injection hlook with hd; subst hd
  rcases evalList_1_inv hvs with ⟨v1, rfl, hv1⟩
  rcases eval_prim_inv hv1 with ⟨pvs, hpvs, hp⟩
  rcases evalList_2_inv hpvs with ⟨pb, pa, rfl, hpb, hpa⟩
  cases eval_var_eq hpb rfl; cases eval_var_eq hpa rfl
  simp [evalPrim] at hp; subst hp
  have hnot := eval_not_inv hbody
  cases hlt : decide (b < a) with
  | true => simp [hlt, boolVal] at hnot
  | false =>
    have : ¬ (b < a) := of_decide_eq_false hlt
    omega

private theorem eval_int_max_inv {a b : Nat} {r : Val}
    (h : Eval prog [("a", Val.int (a : Int)), ("b", Val.int (b : Int))] fn_int_max.body
      (Result.val r)) :
    r = Val.int ((Nat.max a b : Nat) : Int) := by
  unfold fn_int_max at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨v, hv, hm⟩
  rcases eval_prim_inv hv with ⟨pvs, hpvs, hp⟩
  rcases evalList_2_inv hpvs with ⟨pa, pb, rfl, hpa, hpb⟩
  cases eval_var_eq hpa rfl; cases eval_var_eq hpb rfl
  simp [evalPrim] at hp; subst hp
  cases hlt : decide (a < b) with
  | true =>
    rw [hlt] at hm
    have hbody := matchClause_con_hit rfl hm
    cases eval_var_eq hbody rfl
    have hab : a < b := of_decide_eq_true hlt
    congr 1; unfold Nat.max; omega
  | false =>
    rw [hlt] at hm
    have hm2 := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm2
    cases eval_var_eq hbody rfl
    have hab : ¬ (a < b) := of_decide_eq_false hlt
    congr 1; unfold Nat.max; omega

/-! ### 5. Soundness of `zero-status` (SPEC §3.3, lemma L-ZERO) -/

theorem zero_status_sound (l : MLevel) :
    ∀ {r : Val},
      Eval prog [("l", encodeLevel l)] fn_zero_status.body (Result.val r) →
      (r = Val.con "StZero" [] → ∀ V, l.eval V = 0) ∧
      (r = Val.con "StPos" [] → ∀ V, 1 ≤ l.eval V) := by
  induction l with
  | zero =>
    intro r h
    unfold fn_zero_status at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hbody := matchClause_con_hit rfl hm
    rcases eval_con_inv hbody with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
    exact ⟨fun _ _ => rfl, fun h => by simp at h⟩
  | succ a _ =>
    intro r h
    unfold fn_zero_status at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_con_inv hbody with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
    exact ⟨(fun h => by simp at h), (fun _ V => by simp [MLevel.eval])⟩
  | max a b iha ihb =>
    intro r h
    unfold fn_zero_status at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hbody with ⟨va, hva, hma⟩
    rcases eval_global_inv hva with ⟨avs, ad, havs, halook, _, habody⟩
    rw [lookup_zero_status] at halook; injection halook with had; subst had
    rcases evalList_1_inv havs with ⟨a', rfl, ha'⟩
    cases eval_var_eq ha' rfl
    have hza := iha habody
    cases hma with
    | conHit _ _ _ _ _ _ vargs _ heqa hlen hba =>
      rw [vargs_nil_of_len0 hlen] at heqa; subst heqa
      rcases eval_con_inv hba with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
      refine ⟨(fun h => by simp at h), fun _ V => ?_⟩
      have := hza.2 rfl V
      simp only [MLevel.eval]; unfold Nat.max; omega
    | conMiss _ _ _ _ _ _ _ _ hma2 =>
      cases hma2 with
      | conHit _ _ _ _ _ _ vargs _ heqa hlen hba =>
        rw [vargs_nil_of_len0 hlen] at heqa; subst heqa
        rcases eval_global_inv hba with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
        rw [lookup_zero_status] at hblook; injection hblook with hbd; subst hbd
        rcases evalList_1_inv hbvs with ⟨b', rfl, hb'⟩
        cases eval_var_eq hb' rfl
        have hzb := ihb hbbody
        refine ⟨fun hr V => ?_, fun hr V => ?_⟩
        · have ha0 := hza.1 rfl V
          have hb0 := hzb.1 hr V
          simp [MLevel.eval, ha0, hb0]
        · have hb1 := hzb.2 hr V
          simp only [MLevel.eval]; unfold Nat.max; omega
      | conMiss _ _ _ _ _ _ _ _ hma3 =>
        cases hma3 with
        | conHit _ _ _ _ _ _ vargs _ heqa hlen hba =>
          rw [vargs_nil_of_len0 hlen] at heqa; subst heqa
          rcases eval_matchE_inv hba with ⟨vb, hvb, hmb⟩
          rcases eval_global_inv hvb with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
          rw [lookup_zero_status] at hblook; injection hblook with hbd; subst hbd
          rcases evalList_1_inv hbvs with ⟨b', rfl, hb'⟩
          cases eval_var_eq hb' rfl
          have hzb := ihb hbbody
          cases hmb with
          | conHit _ _ _ _ _ _ bvargs _ heqb hlenb hbb =>
            rw [vargs_nil_of_len0 hlenb] at heqb; subst heqb
            rcases eval_con_inv hbb with ⟨vs, hvs, hr⟩
            rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
            refine ⟨(fun h => by simp at h), fun _ V => ?_⟩
            have hb1 := hzb.2 rfl V
            simp only [MLevel.eval]; unfold Nat.max; omega
          | conMiss _ _ _ _ _ _ _ _ hmb2 =>
            cases hmb2 with
            | conHit _ _ _ _ _ _ _ _ _ _ hbb =>
              rcases eval_con_inv hbb with ⟨vs, hvs, hr⟩
              rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
              exact ⟨(fun h => by simp at h), (fun h => by simp at h)⟩
            | conMiss _ _ _ _ _ _ _ _ hmb3 =>
              cases hmb3 with
              | conHit _ _ _ _ _ _ _ _ _ _ hbb =>
                rcases eval_con_inv hbb with ⟨vs, hvs, hr⟩
                rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
                exact ⟨(fun h => by simp at h), (fun h => by simp at h)⟩
              | conMiss _ _ _ _ _ _ _ _ hmb4 => exact absurd hmb4 matchClause_nil_false
        | conMiss _ _ _ _ _ _ _ _ hma4 => exact absurd hma4 matchClause_nil_false
  | imax a b _ ihb =>
    intro r h
    unfold fn_zero_status at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_global_inv hbody with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
    rw [lookup_zero_status] at hblook; injection hblook with hbd; subst hbd
    rcases evalList_1_inv hbvs with ⟨b', rfl, hb'⟩
    cases eval_var_eq hb' rfl
    have hzb := ihb hbbody
    refine ⟨fun hr V => ?_, fun hr V => ?_⟩
    · have hb0 := hzb.1 hr V
      simp [MLevel.eval, hb0]
    · have hb1 := hzb.2 hr V
      have hne : (b.eval V == 0) = false := by
        cases h : (b.eval V == 0) with
        | false => rfl
        | true => simp at h; omega
      simp only [MLevel.eval, hne, Bool.false_eq_true, ↓reduceIte]; unfold Nat.max; omega
  | param n =>
    intro r h
    unfold fn_zero_status at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_con_inv hbody with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
    exact ⟨(fun h => by simp at h), (fun h => by simp at h)⟩

/-! ### 6. Normal forms (`MNF`) and soundness of `normal-form` (SPEC §3.3 step 2) -/

/-- Mathematical normal form: `max(c, p₁ + k₁, ..., pₙ + kₙ)`. -/
structure MNF where
  c  : Nat
  os : List (Val × Nat)

def encodeOffsets : List (Val × Nat) → Val
  | [] => Val.con "Nil" []
  | (p, k) :: rest =>
      Val.con "Cons" [Val.con "MkPair" [p, Val.int (k : Int)], encodeOffsets rest]

def encodeNF (nf : MNF) : Val :=
  Val.con "MkNF" [Val.int (nf.c : Int), encodeOffsets nf.os]

def evalOffsets (V : Val → Nat) : List (Val × Nat) → Nat
  | [] => 0
  | (p, k) :: rest => Nat.max (V p + k) (evalOffsets V rest)

def MNF.eval (V : Val → Nat) (nf : MNF) : Nat :=
  Nat.max nf.c (evalOffsets V nf.os)

private theorem nat_max_assoc (a b c : Nat) : Nat.max (Nat.max a b) c = Nat.max a (Nat.max b c) := by
  unfold Nat.max; omega

private theorem nat_max_add_right (a b k : Nat) : Nat.max a b + k = Nat.max (a + k) (b + k) := by
  unfold Nat.max; omega

private theorem evalOffsets_shift (os : List (Val × Nat)) (k : Nat) (V : Val → Nat) (base : Nat) :
    Nat.max (base + k) (evalOffsets V (os.map fun pk => (pk.1, pk.2 + k))) =
    Nat.max base (evalOffsets V os) + k := by
  induction os generalizing base with
  | nil => simp [evalOffsets]
  | cons pk rest ih =>
    rcases pk with ⟨p, m⟩
    simp only [List.map, evalOffsets]
    rw [← nat_max_assoc, ← nat_max_assoc]
    have h1 := ih (Nat.max base (V p + m))
    have h2 : Nat.max base (V p + m) + k = Nat.max (base + k) (V p + (m + k)) := by
      rw [nat_max_add_right, Nat.add_assoc]
    rw [h2] at h1
    exact h1

private theorem shift_offsets_inv (os : List (Val × Nat)) (k : Nat) :
    ∀ {r : Val},
      Eval prog [("os", encodeOffsets os), ("k", Val.int (k : Int))] fn_shift_offsets.body
        (Result.val r) →
      r = encodeOffsets (os.map fun pk => (pk.1, pk.2 + k)) := by
  induction os with
  | nil =>
    intro r h
    unfold fn_shift_offsets at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hbody := matchClause_con_hit rfl hm
    rcases eval_con_inv hbody with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr
  | cons pk rest ih =>
    rcases pk with ⟨p, m⟩
    intro r h
    unfold fn_shift_offsets at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hbody with ⟨ve, hve, hme⟩
    cases eval_var_eq hve rfl
    have hbodye := matchClause_con_hit rfl hme
    rcases eval_con_inv hbodye with ⟨cvs, hcvs, hr⟩
    rcases evalList_2_inv hcvs with ⟨ch, ct, rfl, hch, hct⟩
    rcases eval_con_inv hch with ⟨pvs, hpvs, hch_eq⟩
    rcases evalList_2_inv hpvs with ⟨vp, vm, rfl, hvp, hvm⟩
    cases eval_var_eq hvp rfl
    rcases eval_prim_inv hvm with ⟨mvs, hmvs, hmp⟩
    rcases evalList_2_inv hmvs with ⟨vm1, vm2, rfl, hvm1, hvm2⟩
    cases eval_var_eq hvm1 rfl; cases eval_var_eq hvm2 rfl
    simp [evalPrim] at hmp; subst hmp
    rcases eval_global_inv hct with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
    rw [lookup_shift_offsets] at hrlook; injection hrlook with hrd; subst hrd
    rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
    cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
    have hrest := ih hrbody
    injection hr with hr'; subst hr'
    injection hch_eq with hch_eq'; subst hch_eq'
    rw [hrest]
    simp only [List.map, encodeOffsets, Int.natCast_add]

private theorem nf_shift_inv {nf : MNF} {k : Nat} {r : Val}
    (h : Eval prog [("nf", encodeNF nf), ("k", Val.int (k : Int))] fn_nf_shift.body
      (Result.val r)) :
    ∃ nf' : MNF, r = encodeNF nf' ∧ ∀ V, nf'.eval V = nf.eval V + k := by
  unfold fn_nf_shift at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨v, hv, hm⟩
  cases eval_var_eq hv rfl
  have hbody := matchClause_con_hit rfl hm
  rcases eval_con_inv hbody with ⟨cvs, hcvs, hr⟩
  rcases evalList_2_inv hcvs with ⟨vc, vos, rfl, hvc, hvos⟩
  rcases eval_prim_inv hvc with ⟨pvs, hpvs, hp⟩
  rcases evalList_2_inv hpvs with ⟨pc, pk, rfl, hpc, hpk⟩
  cases eval_var_eq hpc rfl; cases eval_var_eq hpk rfl
  simp [evalPrim] at hp; subst hp
  rcases eval_global_inv hvos with ⟨svs, sd, hsvs, hslook, _, hsbody⟩
  rw [lookup_shift_offsets] at hslook; injection hslook with hsd; subst hsd
  rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
  cases eval_var_eq hs1 rfl; cases eval_var_eq hs2 rfl
  have hsh := shift_offsets_inv nf.os k hsbody
  injection hr with hr'; subst hr'; subst hsh
  refine ⟨⟨nf.c + k, nf.os.map fun pk => (pk.1, pk.2 + k)⟩, ?_, fun V => ?_⟩
  · simp only [encodeNF, Int.natCast_add]
  · exact evalOffsets_shift nf.os k V nf.c

private theorem insert_offset_inv (p : Val) (k : Nat) (os : List (Val × Nat)) :
    ∀ {r : Val},
      Eval prog [("p", p), ("k", Val.int (k : Int)), ("os", encodeOffsets os)]
        fn_insert_offset.body (Result.val r) →
      ∃ os' : List (Val × Nat), r = encodeOffsets os' ∧
        ∀ V, evalOffsets V os' = Nat.max (V p + k) (evalOffsets V os) := by
  induction os with
  | nil =>
    intro r h
    unfold fn_insert_offset at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hbody := matchClause_con_hit rfl hm
    rcases eval_con_inv hbody with ⟨cvs, hcvs, hr⟩
    rcases evalList_2_inv hcvs with ⟨ch, ct, rfl, hch, hct⟩
    rcases eval_con_inv hch with ⟨pvs, hpvs, hch_eq⟩
    rcases evalList_2_inv hpvs with ⟨vp, vk, rfl, hvp, hvk⟩
    cases eval_var_eq hvp rfl; cases eval_var_eq hvk rfl
    rcases eval_con_inv hct with ⟨nvs, hnvs, hct_eq⟩
    rw [evalList_nil_inv hnvs] at hct_eq
    injection hr with hr'; subst hr'
    injection hch_eq with hch_eq'; subst hch_eq'
    injection hct_eq with hct_eq'; subst hct_eq'
    exact ⟨[(p, k)], rfl, fun V => by simp [evalOffsets]⟩
  | cons qm rest ih =>
    rcases qm with ⟨q, m⟩
    intro r h
    unfold fn_insert_offset at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hbody with ⟨ve, hve, hme⟩
    cases eval_var_eq hve rfl
    have hbodye := matchClause_con_hit rfl hme
    rcases eval_matchE_inv hbodye with ⟨veq, hveq, hmeq⟩
    rcases eval_prim_inv hveq with ⟨eqvs, heqvs, heqp⟩
    rcases evalList_2_inv heqvs with ⟨ep, eq, rfl, hep, heq'⟩
    cases eval_var_eq hep rfl; cases eval_var_eq heq' rfl
    simp only [evalPrim] at heqp
    cases hveq_res : valEq p q with
    | none => rw [hveq_res] at heqp; simp [typeError] at heqp
    | some b =>
      rw [hveq_res] at heqp; injection heqp with heqp'; subst heqp'
      cases b with
      | true =>
        have hpq : p = q := valEq_eq_some_true p q hveq_res
        have hbt := matchClause_con_hit rfl hmeq
        rcases eval_con_inv hbt with ⟨cvs, hcvs, hr⟩
        rcases evalList_2_inv hcvs with ⟨ch, ct, rfl, hch, hct⟩
        rcases eval_con_inv hch with ⟨pvs, hpvs, hch_eq⟩
        rcases evalList_2_inv hpvs with ⟨vq, vmax, rfl, hvq, hvmax⟩
        cases eval_var_eq hvq rfl
        rcases eval_global_inv hvmax with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
        rw [lookup_int_max] at hmlook; injection hmlook with hmd; subst hmd
        rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2'⟩
        cases eval_var_eq hm1 rfl; cases eval_var_eq hm2' rfl
        have hmax := eval_int_max_inv hmbody
        cases eval_var_eq hct rfl
        injection hr with hr'; subst hr'
        injection hch_eq with hch_eq'; subst hch_eq'
        subst hmax
        refine ⟨(q, Nat.max m k) :: rest, rfl, fun V => ?_⟩
        subst hpq; simp only [evalOffsets]; unfold Nat.max; omega
      | false =>
        have hmeq2 := matchClause_con_miss (by decide) hmeq
        have hbf := matchClause_con_hit rfl hmeq2
        rcases eval_con_inv hbf with ⟨cvs, hcvs, hr⟩
        rcases evalList_2_inv hcvs with ⟨ch, ct, rfl, hch, hct⟩
        cases eval_var_eq hch rfl
        rcases eval_global_inv hct with ⟨ivs, id, hivs, hilook, _, hibody⟩
        rw [lookup_insert_offset] at hilook; injection hilook with hid; subst hid
        rcases evalList_3_inv hivs with ⟨i1, i2, i3, rfl, hi1, hi2, hi3⟩
        cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl; cases eval_var_eq hi3 rfl
        rcases ih hibody with ⟨rest', hrest', heval'⟩
        injection hr with hr'; subst hr'; subst hrest'
        refine ⟨(q, m) :: rest', rfl, fun V => ?_⟩
        simp only [evalOffsets, heval']; unfold Nat.max; omega

private theorem merge_offsets_inv (os : List (Val × Nat)) :
    ∀ (acc : List (Val × Nat)) {r : Val},
      Eval prog [("os", encodeOffsets os), ("acc", encodeOffsets acc)]
        fn_merge_offsets.body (Result.val r) →
      ∃ res : List (Val × Nat), r = encodeOffsets res ∧
        ∀ V, evalOffsets V res = Nat.max (evalOffsets V os) (evalOffsets V acc) := by
  induction os with
  | nil =>
    intro acc r h
    unfold fn_merge_offsets at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hbody := matchClause_con_hit rfl hm
    cases eval_var_eq hbody rfl
    exact ⟨acc, rfl, fun V => by simp [evalOffsets]⟩
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    intro acc r h
    unfold fn_merge_offsets at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hbody with ⟨ve, hve, hme⟩
    cases eval_var_eq hve rfl
    have hbodye := matchClause_con_hit rfl hme
    rcases eval_global_inv hbodye with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
    rw [lookup_merge_offsets] at hmlook; injection hmlook with hmd; subst hmd
    rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2'⟩
    cases eval_var_eq hm1 rfl
    rcases eval_global_inv hm2' with ⟨ivs, id, hivs, hilook, _, hibody⟩
    rw [lookup_insert_offset] at hilook; injection hilook with hid; subst hid
    rcases evalList_3_inv hivs with ⟨i1, i2, i3, rfl, hi1, hi2, hi3⟩
    cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl; cases eval_var_eq hi3 rfl
    rcases insert_offset_inv p k acc hibody with ⟨acc', hacc', heval_acc'⟩
    subst hacc'
    rcases ih acc' hmbody with ⟨res, hres, heval_res⟩
    refine ⟨res, hres, fun V => ?_⟩
    rw [heval_res V, heval_acc' V]
    simp only [evalOffsets]; unfold Nat.max; omega

private theorem nf_max_inv {a b : MNF} {r : Val}
    (h : Eval prog [("a", encodeNF a), ("b", encodeNF b)] fn_nf_max.body (Result.val r)) :
    ∃ nf : MNF, r = encodeNF nf ∧ ∀ V, nf.eval V = Nat.max (a.eval V) (b.eval V) := by
  unfold fn_nf_max at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨va, hva, hma⟩
  cases eval_var_eq hva rfl
  have hba := matchClause_con_hit rfl hma
  rcases eval_matchE_inv hba with ⟨vb, hvb, hmb⟩
  cases eval_var_eq hvb rfl
  have hbb := matchClause_con_hit rfl hmb
  rcases eval_con_inv hbb with ⟨cvs, hcvs, hr⟩
  rcases evalList_2_inv hcvs with ⟨vc, vos, rfl, hvc, hvos⟩
  rcases eval_global_inv hvc with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
  rw [lookup_int_max] at hmlook; injection hmlook with hmd; subst hmd
  rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2⟩
  cases eval_var_eq hm1 rfl; cases eval_var_eq hm2 rfl
  have hmax := eval_int_max_inv hmbody
  rcases eval_global_inv hvos with ⟨ovs, od, hovs, holook, _, hobody⟩
  rw [lookup_merge_offsets] at holook; injection holook with hod; subst hod
  rcases evalList_2_inv hovs with ⟨o1, o2, rfl, ho1, ho2⟩
  cases eval_var_eq ho1 rfl; cases eval_var_eq ho2 rfl
  rcases merge_offsets_inv b.os a.os hobody with ⟨os', hos', heval'⟩
  injection hr with hr'; subst hr'; subst hmax; subst hos'
  refine ⟨⟨Nat.max a.c b.c, os'⟩, rfl, fun V => ?_⟩
  simp only [MNF.eval, heval' V]; unfold Nat.max; omega

theorem normal_form_sound (l : MLevel) :
    ∀ {r : Val},
      Eval prog [("l", encodeLevel l)] fn_normal_form.body (Result.val r) →
      ∃ nf : MNF, r = encodeNF nf ∧ ∀ V, nf.eval V = l.eval V := by
  induction l with
  | zero =>
    intro r h
    unfold fn_normal_form at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hbody := matchClause_con_hit rfl hm
    rcases eval_con_inv hbody with ⟨cvs, hcvs, hr⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    have h1 := eval_int_inv hc1; injection h1 with h1'; subst h1'
    rcases eval_con_inv hc2 with ⟨nvs, hnvs, h2⟩
    rw [evalList_nil_inv hnvs] at h2; injection h2 with h2'; subst h2'
    injection hr with hr'; subst hr'
    exact ⟨⟨0, []⟩, rfl, fun _ => rfl⟩
  | succ a ih =>
    intro r h
    unfold fn_normal_form at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_global_inv hbody with ⟨svs, sd, hsvs, hslook, _, hsbody⟩
    rw [lookup_nf_shift] at hslook; injection hslook with hsd; subst hsd
    rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
    have h2 := eval_int_inv hs2; injection h2 with h2'; subst h2'
    rcases eval_global_inv hs1 with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
    rw [lookup_normal_form] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalList_1_inv hnvs with ⟨a', rfl, ha'⟩
    cases eval_var_eq ha' rfl
    rcases ih hnbody with ⟨nfa, hnfa, hevala⟩
    subst hnfa
    rcases nf_shift_inv (k := 1) hsbody with ⟨nf', hnf', heval'⟩
    refine ⟨nf', hnf', fun V => ?_⟩
    rw [heval' V, hevala V]; rfl
  | max a b iha ihb =>
    intro r h
    unfold fn_normal_form at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_global_inv hbody with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
    rw [lookup_nf_max] at hmlook; injection hmlook with hmd; subst hmd
    rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2⟩
    rcases eval_global_inv hm1 with ⟨avs, ad, havs, halook, _, habody⟩
    rw [lookup_normal_form] at halook; injection halook with had; subst had
    rcases evalList_1_inv havs with ⟨a', rfl, ha'⟩
    cases eval_var_eq ha' rfl
    rcases eval_global_inv hm2 with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
    rw [lookup_normal_form] at hblook; injection hblook with hbd; subst hbd
    rcases evalList_1_inv hbvs with ⟨b', rfl, hb'⟩
    cases eval_var_eq hb' rfl
    rcases iha habody with ⟨nfa, hnfa, hevala⟩
    rcases ihb hbbody with ⟨nfb, hnfb, hevalb⟩
    subst hnfa; subst hnfb
    rcases nf_max_inv hmbody with ⟨nf', hnf', heval'⟩
    refine ⟨nf', hnf', fun V => ?_⟩
    rw [heval' V, hevala V, hevalb V]; rfl
  | imax a b iha ihb =>
    intro r h
    unfold fn_normal_form at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hbody with ⟨vz, hvz, hmz⟩
    rcases eval_global_inv hvz with ⟨zvs, zd, hzvs, hzlook, _, hzbody⟩
    rw [lookup_zero_status] at hzlook; injection hzlook with hzd; subst hzd
    rcases evalList_1_inv hzvs with ⟨b', rfl, hb'⟩
    cases eval_var_eq hb' rfl
    have hzb := zero_status_sound b hzbody
    cases hmz with
    | conHit _ _ _ _ _ _ zvargs _ heqz hlenz hbz =>
      rw [vargs_nil_of_len0 hlenz] at heqz; subst heqz
      rcases eval_con_inv hbz with ⟨cvs, hcvs, hr⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      have h1 := eval_int_inv hc1; injection h1 with h1'; subst h1'
      rcases eval_con_inv hc2 with ⟨nvs, hnvs, h2⟩
      rw [evalList_nil_inv hnvs] at h2; injection h2 with h2'; subst h2'
      injection hr with hr'; subst hr'
      refine ⟨⟨0, []⟩, rfl, fun V => ?_⟩
      have hb0 := hzb.1 rfl V
      simp [MNF.eval, evalOffsets, MLevel.eval, hb0]
    | conMiss _ _ _ _ _ _ _ _ hmz2 =>
      cases hmz2 with
      | conHit _ _ _ _ _ _ zvargs _ heqz hlenz hbz =>
        rw [vargs_nil_of_len0 hlenz] at heqz; subst heqz
        rcases eval_global_inv hbz with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
        rw [lookup_nf_max] at hmlook; injection hmlook with hmd; subst hmd
        rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2⟩
        rcases eval_global_inv hm1 with ⟨avs, ad, havs, halook, _, habody⟩
        rw [lookup_normal_form] at halook; injection halook with had; subst had
        rcases evalList_1_inv havs with ⟨a', rfl, ha'⟩
        cases eval_var_eq ha' rfl
        rcases eval_global_inv hm2 with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
        rw [lookup_normal_form] at hblook; injection hblook with hbd; subst hbd
        rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1⟩
        cases eval_var_eq hb1 rfl
        rcases iha habody with ⟨nfa, hnfa, hevala⟩
        rcases ihb hbbody with ⟨nfb, hnfb, hevalb⟩
        subst hnfa; subst hnfb
        rcases nf_max_inv hmbody with ⟨nf', hnf', heval'⟩
        refine ⟨nf', hnf', fun V => ?_⟩
        have hb1_pos := hzb.2 rfl V
        have hne : (b.eval V == 0) = false := by
          cases h : (b.eval V == 0) with
          | false => rfl
          | true => simp at h; omega
        rw [heval' V, hevala V, hevalb V]
        simp [MLevel.eval, hne]
      | conMiss _ _ _ _ _ _ _ _ hmz3 =>
        cases hmz3 with
        | conHit _ _ _ _ _ _ _ _ _ _ hbz =>
          exact absurd hbz eval_abort_val_false
        | conMiss _ _ _ _ _ _ _ _ hmz4 => exact absurd hmz4 matchClause_nil_false
  | param n =>
    intro r h
    unfold fn_normal_form at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_con_inv hbody with ⟨cvs, hcvs, hr⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    have h1 := eval_int_inv hc1; injection h1 with h1'; subst h1'
    rcases eval_con_inv hc2 with ⟨lvs, hlvs, h2⟩
    rcases evalList_2_inv hlvs with ⟨lh, lt, rfl, hlh, hlt⟩
    rcases eval_con_inv hlh with ⟨pvs, hpvs, hph⟩
    rcases evalList_2_inv hpvs with ⟨pn, pz, rfl, hpn, hpz⟩
    cases eval_var_eq hpn rfl
    have hz := eval_int_inv hpz; injection hz with hz'; subst hz'
    rcases eval_con_inv hlt with ⟨nvs, hnvs, hnt⟩
    rw [evalList_nil_inv hnvs] at hnt
    injection hr with hr'; subst hr'
    injection h2 with h2'; subst h2'
    injection hph with hph'; subst hph'
    injection hnt with hnt'; subst hnt'
    exact ⟨⟨0, [(n, 0)]⟩, rfl, fun V => by simp [MNF.eval, evalOffsets, MLevel.eval]⟩

/-! ### 7. Soundness of `nf<=` (SPEC §3.3 step 3) -/

private theorem max_offset_inv (os : List (Val × Nat)) :
    ∀ (acc : Nat) {r : Val},
      Eval prog [("os", encodeOffsets os), ("acc", Val.int (acc : Int))]
        fn_max_offset.body (Result.val r) →
      ∃ m : Nat, r = Val.int (m : Int) ∧ ∀ V, m ≤ Nat.max acc (evalOffsets V os) := by
  induction os with
  | nil =>
    intro acc r h
    unfold fn_max_offset at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hbody := matchClause_con_hit rfl hm
    cases eval_var_eq hbody rfl
    exact ⟨acc, rfl, fun _ => by simp [evalOffsets]⟩
  | cons pm rest ih =>
    rcases pm with ⟨p, m⟩
    intro acc r h
    unfold fn_max_offset at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hbody with ⟨ve, hve, hme⟩
    cases eval_var_eq hve rfl
    have hbodye := matchClause_con_hit rfl hme
    rcases eval_global_inv hbodye with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
    rw [lookup_max_offset] at hmlook; injection hmlook with hmd; subst hmd
    rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2'⟩
    cases eval_var_eq hm1 rfl
    rcases eval_global_inv hm2' with ⟨ivs, id, hivs, hilook, _, hibody⟩
    rw [lookup_int_max] at hilook; injection hilook with hid; subst hid
    rcases evalList_2_inv hivs with ⟨i1, i2, rfl, hi1, hi2⟩
    cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl
    have hmax := eval_int_max_inv hibody
    subst hmax
    rcases ih (Nat.max acc m) hmbody with ⟨res, hres, hle'⟩
    refine ⟨res, hres, fun V => ?_⟩
    have h1 := hle' V
    simp only [evalOffsets] at h1 ⊢
    unfold Nat.max at h1 ⊢; omega

private theorem lookup_offsets_some_inv (p : Val) (qs : List (Val × Nat)) :
    ∀ {v : Val},
      Eval prog [("k", p), ("alist", encodeOffsets qs)] fn_lookup.body
        (Result.val (Val.con "Some" [v])) →
      ∃ m : Nat, v = Val.int (m : Int) ∧ ∀ V, V p + m ≤ evalOffsets V qs := by
  induction qs with
  | nil =>
    intro v h
    unfold fn_lookup at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨va, hva, hma⟩
    cases eval_var_eq hva rfl
    have hbody := matchClause_con_hit rfl hma
    rcases eval_con_inv hbody with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; simp at hr
  | cons qm rest ih =>
    rcases qm with ⟨q, m⟩
    intro v h
    unfold fn_lookup at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨va, hva, hma⟩
    cases eval_var_eq hva rfl
    have hma := matchClause_con_miss (by decide) hma
    have hbody := matchClause_con_hit rfl hma
    rcases eval_matchE_inv hbody with ⟨ve, hve, hme⟩
    cases eval_var_eq hve rfl
    have hbodye := matchClause_con_hit rfl hme
    rcases eval_matchE_inv hbodye with ⟨veq, hveq, hmeq⟩
    rcases eval_prim_inv hveq with ⟨eqvs, heqvs, heqp⟩
    rcases evalList_2_inv heqvs with ⟨ep, eq, rfl, hep, heq'⟩
    cases eval_var_eq hep rfl; cases eval_var_eq heq' rfl
    simp only [evalPrim] at heqp
    cases hveq_res : valEq p q with
    | none => rw [hveq_res] at heqp; simp [typeError] at heqp
    | some b =>
      rw [hveq_res] at heqp; injection heqp with heqp'; subst heqp'
      cases b with
      | true =>
        have hpq : p = q := valEq_eq_some_true p q hveq_res
        have hbt := matchClause_con_hit rfl hmeq
        rcases eval_con_inv hbt with ⟨svs, hsvs, hr⟩
        rcases evalList_1_inv hsvs with ⟨sv, rfl, hsv⟩
        cases eval_var_eq hsv rfl
        simp at hr; subst hr; subst hpq
        exact ⟨m, rfl, fun V => by simp only [evalOffsets]; unfold Nat.max; omega⟩
      | false =>
        have hmeq2 := matchClause_con_miss (by decide) hmeq
        have hbf := matchClause_con_hit rfl hmeq2
        rcases eval_global_inv hbf with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
        rw [lookup_lookup] at hllook; injection hllook with hld; subst hld
        rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
        cases eval_var_eq hl1 rfl; cases eval_var_eq hl2 rfl
        rcases ih hlbody with ⟨m', hm', hle'⟩
        exact ⟨m', hm', fun V => by
          have := hle' V; simp only [evalOffsets]; unfold Nat.max; omega⟩

private theorem covered_sound (os qs : List (Val × Nat)) :
    Eval prog [("os", encodeOffsets os), ("qs", encodeOffsets qs)] fn_covered_p.body
      (Result.val (Val.con "True" [])) →
    ∀ V, evalOffsets V os ≤ evalOffsets V qs := by
  induction os with
  | nil =>
    intro _ V; simp [evalOffsets]
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    intro h V
    unfold fn_covered_p at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vo, hvo, hmo⟩
    cases eval_var_eq hvo rfl
    have hmo := matchClause_con_miss (by decide) hmo
    have hbody := matchClause_con_hit rfl hmo
    rcases eval_matchE_inv hbody with ⟨ve, hve, hme⟩
    cases eval_var_eq hve rfl
    have hbodye := matchClause_con_hit rfl hme
    rcases eval_matchE_inv hbodye with ⟨vc, hvc, hmc⟩
    cases hmc with
    | conHit _ _ _ _ _ _ cvargs _ heqc hlenc hrest =>
      rw [vargs_nil_of_len0 hlenc] at heqc; subst heqc
      rcases eval_matchE_inv hvc with ⟨vl, hvl, hml⟩
      rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [lookup_lookup] at hllook; injection hllook with hld; subst hld
      rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
      cases eval_var_eq hl1 rfl; cases eval_var_eq hl2 rfl
      have hpk : V p + k ≤ evalOffsets V qs := by
        cases hml with
        | conHit _ _ _ _ _ _ _ _ _ _ hnone =>
          rcases eval_con_inv hnone with ⟨nvs, hnvs, hr⟩
          rw [evalList_nil_inv hnvs] at hr; simp at hr
        | conMiss _ _ _ _ _ _ _ _ hml2 =>
          cases hml2 with
          | conHit _ _ _ _ _ _ svargs _ heqs hlen hsome =>
            cases svargs with
            | nil => simp at hlen
            | cons mv restv =>
              cases restv with
              | cons _ _ => simp at hlen
              | nil =>
                subst heqs
                rcases lookup_offsets_some_inv p qs hlbody with ⟨m, rfl, hm_le⟩
                rcases eval_global_inv hsome with ⟨ivs, id, hivs, hilook, _, hibody⟩
                rw [lookup_int_lt_eq] at hilook; injection hilook with hid; subst hid
                rcases evalList_2_inv hivs with ⟨i1, i2, rfl, hi1, hi2⟩
                cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl
                have hkm : (k : Int) ≤ (m : Int) := eval_int_lt_eq_true_inv hibody
                have := hm_le V
                omega
          | conMiss _ _ _ _ _ _ _ _ hml3 => exact absurd hml3 matchClause_nil_false
      rcases eval_global_inv hrest with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
      rw [lookup_covered_p] at hclook; injection hclook with hcd; subst hcd
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
      have hrest_le := ih hcbody V
      simp only [evalOffsets]; unfold Nat.max; omega
    | conMiss _ _ _ _ _ _ _ _ hmc2 =>
      cases hmc2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hfalse =>
        rcases eval_con_inv hfalse with ⟨fvs, hfvs, hr⟩
        rw [evalList_nil_inv hfvs] at hr; simp at hr
      | conMiss _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClause_nil_false

theorem nf_leq_sound {a b : MNF}
    (h : Eval prog [("a", encodeNF a), ("b", encodeNF b)] fn_nf_lt_eq.body
      (Result.val (Val.con "True" []))) :
    ∀ V, a.eval V ≤ b.eval V := by
  unfold fn_nf_lt_eq at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨va, hva, hma⟩
  cases eval_var_eq hva rfl
  have hba := matchClause_con_hit rfl hma
  rcases eval_matchE_inv hba with ⟨vb, hvb, hmb⟩
  cases eval_var_eq hvb rfl
  have hbb := matchClause_con_hit rfl hmb
  rcases eval_matchE_inv hbb with ⟨vc, hvc, hmc⟩
  cases hmc with
  | conHit _ _ _ _ _ _ cvargs _ heqc hlenc hcov =>
    rw [vargs_nil_of_len0 hlenc] at heqc; subst heqc
    rcases eval_global_inv hvc with ⟨ivs, id, hivs, hilook, _, hibody⟩
    rw [lookup_int_lt_eq] at hilook; injection hilook with hid; subst hid
    rcases evalList_2_inv hivs with ⟨i1, i2, rfl, hi1, hi2⟩
    cases eval_var_eq hi1 rfl
    rcases eval_global_inv hi2 with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
    rw [lookup_max_offset] at hmlook; injection hmlook with hmd; subst hmd
    rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2⟩
    cases eval_var_eq hm1 rfl; cases eval_var_eq hm2 rfl
    rcases max_offset_inv b.os b.c hmbody with ⟨m, rfl, hm_le⟩
    have hcm : (a.c : Int) ≤ (m : Int) := eval_int_lt_eq_true_inv hibody
    rcases eval_global_inv hcov with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
    rw [lookup_covered_p] at hclook; injection hclook with hcd; subst hcd
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
    have hcov_le := covered_sound a.os b.os hcbody
    intro V
    have h1 := hm_le V
    have h2 := hcov_le V
    simp only [MNF.eval] at h1 ⊢
    unfold Nat.max at h1 ⊢; omega
  | conMiss _ _ _ _ _ _ _ _ hmc2 =>
    cases hmc2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hfalse =>
      rcases eval_con_inv hfalse with ⟨fvs, hfvs, hr⟩
      rw [evalList_nil_inv hfvs] at hr; simp at hr
    | conMiss _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClause_nil_false

/-! ### 8. Singleton substitution inversion & `level-split` soundness (SPEC §3.3 step 1) -/

private theorem lookup_singleton_inv (n p u : Val) {r : Val}
    (h : Eval prog
      [("k", n), ("alist", Val.con "Cons" [Val.con "MkPair" [p, u], Val.con "Nil" []])]
      fn_lookup.body (Result.val r)) :
    (r = Val.con "None" [] ∧ n ≠ p) ∨ (r = Val.con "Some" [u] ∧ n = p) := by
  unfold fn_lookup at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨va, hva, hma⟩
  cases eval_var_eq hva rfl
  have hma := matchClause_con_miss (by decide) hma
  have hbody := matchClause_con_hit rfl hma
  rcases eval_matchE_inv hbody with ⟨ve, hve, hme⟩
  cases eval_var_eq hve rfl
  have hbodye := matchClause_con_hit rfl hme
  rcases eval_matchE_inv hbodye with ⟨veq, hveq, hmeq⟩
  rcases eval_prim_inv hveq with ⟨eqvs, heqvs, heqp⟩
  rcases evalList_2_inv heqvs with ⟨ep, eq, rfl, hep, heq'⟩
  cases eval_var_eq hep rfl; cases eval_var_eq heq' rfl
  simp only [evalPrim] at heqp
  cases hveq_res : valEq n p with
  | none => rw [hveq_res] at heqp; simp [typeError] at heqp
  | some b =>
    rw [hveq_res] at heqp; injection heqp with heqp'; subst heqp'
    cases b with
    | true =>
      have hnp : n = p := valEq_eq_some_true n p hveq_res
      have hbt := matchClause_con_hit rfl hmeq
      rcases eval_con_inv hbt with ⟨svs, hsvs, hr⟩
      rcases evalList_1_inv hsvs with ⟨sv, rfl, hsv⟩
      cases eval_var_eq hsv rfl
      injection hr with hr'; subst hr'
      exact Or.inr ⟨rfl, hnp⟩
    | false =>
      have hne : n ≠ p := valEq_ne_of_some_false hveq_res
      have hmeq2 := matchClause_con_miss (by decide) hmeq
      have hbf := matchClause_con_hit rfl hmeq2
      rcases eval_global_inv hbf with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [lookup_lookup] at hllook; injection hllook with hld; subst hld
      rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
      cases eval_var_eq hl1 rfl; cases eval_var_eq hl2 rfl
      unfold fn_lookup at hlbody; dsimp only at hlbody
      rcases eval_matchE_inv hlbody with ⟨vn, hvn, hmn⟩
      cases eval_var_eq hvn rfl
      have hbn := matchClause_con_hit rfl hmn
      rcases eval_con_inv hbn with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hr'; subst hr'
      exact Or.inl ⟨rfl, hne⟩

private theorem level_instantiate_singleton_inv (l : MLevel) (p : Val) (u : MLevel) :
    ∀ {r : Val},
      Eval prog
        [("l", encodeLevel l),
         ("subst", Val.con "Cons" [Val.con "MkPair" [p, encodeLevel u], Val.con "Nil" []])]
        fn_level_instantiate.body (Result.val r) →
      ∃ l' : MLevel, r = encodeLevel l' ∧
        ∀ V, l'.eval V = l.eval (fun n => open Classical in if n = p then u.eval V else V n) := by
  induction l with
  | zero =>
    intro r h
    unfold fn_level_instantiate at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hbody := matchClause_con_hit rfl hm
    cases eval_var_eq hbody rfl
    exact ⟨.zero, rfl, fun _ => rfl⟩
  | succ a ih =>
    intro r h
    unfold fn_level_instantiate at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_con_inv hbody with ⟨cvs, hcvs, hr⟩
    rcases evalList_1_inv hcvs with ⟨c1, rfl, hc1⟩
    rcases eval_global_inv hc1 with ⟨ivs, id, hivs, hilook, _, hibody⟩
    rw [lookup_level_instantiate] at hilook; injection hilook with hid; subst hid
    rcases evalList_2_inv hivs with ⟨i1, i2, rfl, hi1, hi2⟩
    cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl
    rcases ih hibody with ⟨a', ha', heva⟩
    injection hr with hr'; subst hr'; subst ha'
    exact ⟨.succ a', rfl, fun V => by simp [MLevel.eval, heva V]⟩
  | max a b iha ihb =>
    intro r h
    unfold fn_level_instantiate at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_con_inv hbody with ⟨cvs, hcvs, hr⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    rcases eval_global_inv hc1 with ⟨avs, ad, havs, halook, _, habody⟩
    rw [lookup_level_instantiate] at halook; injection halook with had; subst had
    rcases evalList_2_inv havs with ⟨a1, a2, rfl, ha1, ha2⟩
    cases eval_var_eq ha1 rfl; cases eval_var_eq ha2 rfl
    rcases eval_global_inv hc2 with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
    rw [lookup_level_instantiate] at hblook; injection hblook with hbd; subst hbd
    rcases evalList_2_inv hbvs with ⟨b1, b2, rfl, hb1, hb2⟩
    cases eval_var_eq hb1 rfl; cases eval_var_eq hb2 rfl
    rcases iha habody with ⟨a', ha', heva⟩
    rcases ihb hbbody with ⟨b', hb', hevb⟩
    injection hr with hr'; subst hr'; subst ha'; subst hb'
    exact ⟨.max a' b', rfl, fun V => by simp [MLevel.eval, heva V, hevb V]⟩
  | imax a b iha ihb =>
    intro r h
    unfold fn_level_instantiate at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_con_inv hbody with ⟨cvs, hcvs, hr⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    rcases eval_global_inv hc1 with ⟨avs, ad, havs, halook, _, habody⟩
    rw [lookup_level_instantiate] at halook; injection halook with had; subst had
    rcases evalList_2_inv havs with ⟨a1, a2, rfl, ha1, ha2⟩
    cases eval_var_eq ha1 rfl; cases eval_var_eq ha2 rfl
    rcases eval_global_inv hc2 with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
    rw [lookup_level_instantiate] at hblook; injection hblook with hbd; subst hbd
    rcases evalList_2_inv hbvs with ⟨b1, b2, rfl, hb1, hb2⟩
    cases eval_var_eq hb1 rfl; cases eval_var_eq hb2 rfl
    rcases iha habody with ⟨a', ha', heva⟩
    rcases ihb hbbody with ⟨b', hb', hevb⟩
    injection hr with hr'; subst hr'; subst ha'; subst hb'
    exact ⟨.imax a' b', rfl, fun V => by simp [MLevel.eval, heva V, hevb V]⟩
  | param n =>
    intro r h
    unfold fn_level_instantiate at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨v, hv, hm⟩
    cases eval_var_eq hv rfl
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hbody with ⟨vl, hvl, hml⟩
    rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [lookup_lookup] at hllook; injection hllook with hld; subst hld
    rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
    cases eval_var_eq hl1 rfl; cases eval_var_eq hl2 rfl
    cases lookup_singleton_inv n p (encodeLevel u) hlbody with
    | inl hnone =>
      rcases hnone with ⟨rfl, hne⟩
      have hbn := matchClause_con_hit rfl hml
      cases eval_var_eq hbn rfl
      exact ⟨.param n, rfl, fun V => by simp [MLevel.eval, hne]⟩
    | inr hsome =>
      rcases hsome with ⟨rfl, heq_np⟩
      have hml2 := matchClause_con_miss (by decide) hml
      have hbs := matchClause_con_hit rfl hml2
      cases eval_var_eq hbs rfl
      exact ⟨u, rfl, fun V => by simp [MLevel.eval, heq_np]⟩

private def listLen : Val → Nat
  | Val.con "Cons" [_, t] => listLen t + 1
  | _ => 0

private theorem level_split_sound_aux :
    ∀ (n : Nat) (ps : Val) (a b : MLevel),
      listLen ps ≤ n →
      Eval prog [("ps", ps), ("a", encodeLevel a), ("b", encodeLevel b)]
        fn_level_split.body (Result.val (Val.con "True" [])) →
      ∀ V, a.eval V ≤ b.eval V := by
  intro n
  induction n with
  | zero =>
    intro ps a b hlen0 h
    unfold fn_level_split at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vps, hvps, hmps⟩
    cases eval_var_eq hvps rfl
    cases hmps with
    | conHit _ _ _ _ _ _ pvargs _ heq hlen hbody =>
      rw [vargs_nil_of_len0 hlen] at heq
      rcases eval_global_inv hbody with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [lookup_nf_lt_eq] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_2_inv hnvs with ⟨n1, n2, rfl, hn1, hn2⟩
      rcases eval_global_inv hn1 with ⟨avs, ad, havs, halook, _, habody⟩
      rw [lookup_normal_form] at halook; injection halook with had; subst had
      rcases evalList_1_inv havs with ⟨a', rfl, ha'⟩
      cases eval_var_eq ha' rfl
      rcases eval_global_inv hn2 with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
      rw [lookup_normal_form] at hblook; injection hblook with hbd; subst hbd
      rcases evalList_1_inv hbvs with ⟨b', rfl, hb'⟩
      cases eval_var_eq hb' rfl
      rcases normal_form_sound a habody with ⟨nfa, hnfa, hevala⟩
      rcases normal_form_sound b hbbody with ⟨nfb, hnfb, hevalb⟩
      subst hnfa; subst hnfb
      intro V
      rw [← hevala V, ← hevalb V]
      exact nf_leq_sound hnbody V
    | conMiss _ _ _ _ _ _ _ _ hmps2 =>
      cases hmps2 with
      | conHit _ _ _ _ _ _ pvargs _ heq hlen _ =>
        cases pvargs with
        | nil => simp at hlen
        | cons p rest_args =>
          cases rest_args with
          | nil => simp at hlen
          | cons rest tail_args =>
            cases tail_args with
            | cons _ _ => simp at hlen
            | nil =>
              subst heq; simp [listLen] at hlen0
      | conMiss _ _ _ _ _ _ _ _ hmps3 => exact absurd hmps3 matchClause_nil_false
  | succ n ih =>
    intro ps a b hlen_ps h
    unfold fn_level_split at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vps, hvps, hmps⟩
    cases eval_var_eq hvps rfl
    cases hmps with
    | conHit _ _ _ _ _ _ pvargs _ heq hlen hbody =>
      rw [vargs_nil_of_len0 hlen] at heq
      rcases eval_global_inv hbody with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [lookup_nf_lt_eq] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_2_inv hnvs with ⟨n1, n2, rfl, hn1, hn2⟩
      rcases eval_global_inv hn1 with ⟨avs, ad, havs, halook, _, habody⟩
      rw [lookup_normal_form] at halook; injection halook with had; subst had
      rcases evalList_1_inv havs with ⟨a', rfl, ha'⟩
      cases eval_var_eq ha' rfl
      rcases eval_global_inv hn2 with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
      rw [lookup_normal_form] at hblook; injection hblook with hbd; subst hbd
      rcases evalList_1_inv hbvs with ⟨b', rfl, hb'⟩
      cases eval_var_eq hb' rfl
      rcases normal_form_sound a habody with ⟨nfa, hnfa, hevala⟩
      rcases normal_form_sound b hbbody with ⟨nfb, hnfb, hevalb⟩
      subst hnfa; subst hnfb
      intro V
      rw [← hevala V, ← hevalb V]
      exact nf_leq_sound hnbody V
    | conMiss _ _ _ _ _ _ _ _ hmps2 =>
      cases hmps2 with
      | conHit _ _ _ _ _ _ pvargs _ heq hlen hbody =>
        cases pvargs with
        | nil => simp at hlen
        | cons p rest_args =>
          cases rest_args with
          | nil => simp at hlen
          | cons rest tail_args =>
            cases tail_args with
            | cons _ _ => simp at hlen
            | nil =>
              have hlen_rest : listLen rest ≤ n := by
                subst heq; simp [listLen] at hlen_ps; omega
              rcases eval_letE_inv hbody with ⟨vzero, hvzero, hbody2⟩
              have hz_eq : vzero = Val.con "Cons" [Val.con "MkPair" [p, encodeLevel .zero], Val.con "Nil" []] := by
                rcases eval_con_inv hvzero with ⟨zvs, hzvs, hz1⟩
                rcases evalList_2_inv hzvs with ⟨zh, zt, rfl, hzh, hzt⟩
                rcases eval_con_inv hzh with ⟨pvs, hpvs, hzh1⟩
                rcases evalList_2_inv hpvs with ⟨zp, zl, rfl, hzp, hzl⟩
                cases eval_var_eq hzp rfl
                rcases eval_con_inv hzl with ⟨zlvs, hzlvs, hzl1⟩
                rw [evalList_nil_inv hzlvs] at hzl1; injection hzl1 with hzl1'; subst hzl1'
                rcases eval_con_inv hzt with ⟨ztvs, hztvs, hzt1⟩
                rw [evalList_nil_inv hztvs] at hzt1; injection hzt1 with hzt1'; subst hzt1'
                injection hzh1 with hzh1'; subst hzh1'
                injection hz1
              subst hz_eq
              rcases eval_letE_inv hbody2 with ⟨vsucc, hvsucc, hbody3⟩
              have hs_eq : vsucc = Val.con "Cons" [Val.con "MkPair" [p, encodeLevel (.succ (.param p))], Val.con "Nil" []] := by
                rcases eval_con_inv hvsucc with ⟨svs, hsvs, hs1⟩
                rcases evalList_2_inv hsvs with ⟨sh, st, rfl, hsh, hst⟩
                rcases eval_con_inv hsh with ⟨pvs, hpvs, hsh1⟩
                rcases evalList_2_inv hpvs with ⟨sp, sl, rfl, hsp, hsl⟩
                cases eval_var_eq hsp rfl
                rcases eval_con_inv hsl with ⟨slvs, hslvs, hsl1⟩
                rcases evalList_1_inv hslvs with ⟨sl1, rfl, hsl1'⟩
                rcases eval_con_inv hsl1' with ⟨spvs, hspvs, hsp1⟩
                rcases evalList_1_inv hspvs with ⟨sp1, rfl, hsp1'⟩
                cases eval_var_eq hsp1' rfl
                rcases eval_con_inv hst with ⟨stvs, hstvs, hst1⟩
                rw [evalList_nil_inv hstvs] at hst1; injection hst1 with hst1'; subst hst1'
                injection hsp1 with hsp1''; subst hsp1''
                injection hsl1 with hsl1''; subst hsl1''
                injection hsh1 with hsh1'; subst hsh1'
                injection hs1
              subst hs_eq
              rcases eval_matchE_inv hbody3 with ⟨vb1, hvb1, hmb1⟩
              cases hmb1 with
              | conHit _ _ _ _ _ _ bvargs _ heqb1 hlenb1 hb2 =>
                rw [vargs_nil_of_len0 hlenb1] at heqb1; subst heqb1
                rcases eval_global_inv hvb1 with ⟨zvs, zd, hzvs, hzlook, _, hzbody⟩
                rw [lookup_level_split] at hzlook; injection hzlook with hzd; subst hzd
                rcases evalList_3_inv hzvs with ⟨zr, za, zb, rfl, hzr, hza, hzb⟩
                cases eval_var_eq hzr rfl
                rcases eval_global_inv hza with ⟨zavs, zad, hzavs, hzalook, _, hzabody⟩
                rw [lookup_level_instantiate] at hzalook; injection hzalook with hzad; subst hzad
                rcases evalList_2_inv hzavs with ⟨za1, za2, rfl, hza1, hza2⟩
                cases eval_var_eq hza1 rfl; cases eval_var_eq hza2 rfl
                rcases eval_global_inv hzb with ⟨zbvs, zbd, hzbvs, hzblook, _, hzbbody⟩
                rw [lookup_level_instantiate] at hzblook; injection hzblook with hzbd; subst hzbd
                rcases evalList_2_inv hzbvs with ⟨zb1, zb2, rfl, hzb1, hzb2⟩
                cases eval_var_eq hzb1 rfl; cases eval_var_eq hzb2 rfl
                rcases level_instantiate_singleton_inv a p .zero hzabody with ⟨a0, ha0, heva0⟩
                rcases level_instantiate_singleton_inv b p .zero hzbbody with ⟨b0, hb0, hevb0⟩
                subst ha0; subst hb0
                rcases eval_global_inv hb2 with ⟨svs, sd, hsvs, hslook, _, hsbody⟩
                rw [lookup_level_split] at hslook; injection hslook with hsd; subst hsd
                rcases evalList_3_inv hsvs with ⟨sr, sa, sb, rfl, hsr, hsa, hsb⟩
                cases eval_var_eq hsr rfl
                rcases eval_global_inv hsa with ⟨savs, sad, hsavs, hsalook, _, hsabody⟩
                rw [lookup_level_instantiate] at hsalook; injection hsalook with hsad; subst hsad
                rcases evalList_2_inv hsavs with ⟨sa1, sa2, rfl, hsa1, hsa2⟩
                cases eval_var_eq hsa1 rfl; cases eval_var_eq hsa2 rfl
                rcases eval_global_inv hsb with ⟨sbvs, sbd, hsbvs, hsblook, _, hsbbody⟩
                rw [lookup_level_instantiate] at hsblook; injection hsblook with hsbd; subst hsbd
                rcases evalList_2_inv hsbvs with ⟨sb1, sb2, rfl, hsb1, hsb2⟩
                cases eval_var_eq hsb1 rfl; cases eval_var_eq hsb2 rfl
                rcases level_instantiate_singleton_inv a p (.succ (.param p)) hsabody with ⟨a1, ha1, heva1⟩
                rcases level_instantiate_singleton_inv b p (.succ (.param p)) hsbbody with ⟨b1, hb1, hevb1⟩
                subst ha1; subst hb1
                have hle0 := ih rest a0 b0 hlen_rest hzbody
                have hle1 := ih rest a1 b1 hlen_rest hsbody
                intro V
                cases hVp : V p with
                | zero =>
                  have hstep := hle0 V
                  rw [heva0 V, hevb0 V] at hstep
                  have hVeq : (fun n => open Classical in if n = p then MLevel.zero.eval V else V n) = V := by
                    funext n
                    by_cases hnp : n = p
                    · subst hnp; simp [MLevel.eval, hVp]
                    · simp [hnp]
                  rwa [hVeq] at hstep
                | succ k =>
                  let W : Val → Nat := fun n => open Classical in if n = p then k else V n
                  have hstep := hle1 W
                  rw [heva1 W, hevb1 W] at hstep
                  have hVeq : (fun n => open Classical in if n = p then (MLevel.succ (.param p)).eval W else W n) = V := by
                    funext n
                    by_cases hnp : n = p
                    · subst hnp; simp [W, MLevel.eval, hVp]
                    · simp [W, hnp]
                  rwa [hVeq] at hstep
              | conMiss _ _ _ _ _ _ _ _ hmb2 =>
                cases hmb2 with
                | conHit _ _ _ _ _ _ _ _ _ _ hfalse =>
                  rcases eval_con_inv hfalse with ⟨fvs, hfvs, hr⟩
                  rw [evalList_nil_inv hfvs] at hr; simp at hr
                | conMiss _ _ _ _ _ _ _ _ hmb3 => exact absurd hmb3 matchClause_nil_false
      | conMiss _ _ _ _ _ _ _ _ hmps3 => exact absurd hmps3 matchClause_nil_false

theorem level_split_sound (ps : Val) (a b : MLevel)
    (h : Eval prog [("ps", ps), ("a", encodeLevel a), ("b", encodeLevel b)]
      fn_level_split.body (Result.val (Val.con "True" []))) :
    ∀ V, a.eval V ≤ b.eval V :=
  level_split_sound_aux (listLen ps) ps a b (Nat.le_refl _) h

/-! ### 9. Main O-LVL-1 theorems (`level<=` and `level-equiv`) -/

/-- O-LVL-1 (`level<=` soundness): if `level<=` returns `(True)` on `a` and `b`,
    then `⟦a⟧_V ≤ ⟦b⟧_V` for every valuation `V` (SPEC §3.2, §3.3). -/
theorem O_LVL_1_level_leq_sound (a b : MLevel)
    (h : Eval prog [("a", encodeLevel a), ("b", encodeLevel b)] fn_level_lt_eq.body
      (Result.val (Val.con "True" []))) :
    ∀ V, a.eval V ≤ b.eval V := by
  unfold fn_level_lt_eq at h; dsimp only at h
  rcases eval_letE_inv h with ⟨ps, _, hbody⟩
  rcases eval_matchE_inv hbody with ⟨vc, _, hmc⟩
  cases hmc with
  | conHit _ _ _ _ _ _ _ _ _ _ habort =>
    exact absurd habort eval_abort_val_false
  | conMiss _ _ _ _ _ _ _ _ hmc2 =>
    cases hmc2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hsplit =>
      rcases eval_global_inv hsplit with ⟨svs, sd, hsvs, hslook, _, hsbody⟩
      rw [lookup_level_split] at hslook; injection hslook with hsd; subst hsd
      rcases evalList_3_inv hsvs with ⟨s1, s2, s3, rfl, hs1, hs2, hs3⟩
      cases eval_var_eq hs1 rfl; cases eval_var_eq hs2 rfl; cases eval_var_eq hs3 rfl
      exact level_split_sound ps a b hsbody
    | conMiss _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClause_nil_false

/-- O-LVL-1 (`level-equiv` soundness): if `level-equiv` returns `(True)` on `a` and `b`,
    then `⟦a⟧_V = ⟦b⟧_V` for every valuation `V` (SPEC §3.2). -/
theorem O_LVL_1_level_equiv_sound (a b : MLevel)
    (h : Eval prog [("a", encodeLevel a), ("b", encodeLevel b)] fn_level_equiv.body
      (Result.val (Val.con "True" []))) :
    ∀ V, a.eval V = b.eval V := by
  unfold fn_level_equiv at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨veq, hveq, hmeq⟩
  rcases eval_prim_inv hveq with ⟨eqvs, heqvs, heqp⟩
  rcases evalList_2_inv heqvs with ⟨ea, eb, rfl, hea, heb⟩
  cases eval_var_eq hea rfl; cases eval_var_eq heb rfl
  simp only [evalPrim] at heqp
  cases hres : valEq (encodeLevel a) (encodeLevel b) with
  | none => rw [hres] at heqp; simp [typeError] at heqp
  | some eq =>
    rw [hres] at heqp; injection heqp with heqp'; subst heqp'
    cases eq with
    | true =>
      have hab : a = b := encodeLevel_injective (valEq_eq_some_true _ _ hres)
      subst hab; intro V; rfl
    | false =>
      have hmeq2 := matchClause_con_miss (by decide) hmeq
      have hbf := matchClause_con_hit rfl hmeq2
      rcases eval_matchE_inv hbf with ⟨v1, hv1, hm1⟩
      cases hm1 with
      | conHit _ _ _ _ _ _ vargs1 _ heq1 hlen1 h2 =>
        rw [vargs_nil_of_len0 hlen1] at heq1; subst heq1
        rcases eval_global_inv hv1 with ⟨vs1, d1, hvs1, hl1, _, hb1⟩
        rw [lookup_level_lt_eq] at hl1; injection hl1 with hd1; subst hd1
        rcases evalList_2_inv hvs1 with ⟨a1, b1, rfl, ha1, hb1'⟩
        cases eval_var_eq ha1 rfl; cases eval_var_eq hb1' rfl
        rcases eval_global_inv h2 with ⟨vs2, d2, hvs2, hl2, _, hb2⟩
        rw [lookup_level_lt_eq] at hl2; injection hl2 with hd2; subst hd2
        rcases evalList_2_inv hvs2 with ⟨b2, a2, rfl, hb2', ha2⟩
        cases eval_var_eq hb2' rfl; cases eval_var_eq ha2 rfl
        have hle1 := O_LVL_1_level_leq_sound a b hb1
        have hle2 := O_LVL_1_level_leq_sound b a hb2
        intro V
        exact Nat.le_antisymm (hle1 V) (hle2 V)
      | conMiss _ _ _ _ _ _ _ _ hm2 =>
        cases hm2 with
        | conHit _ _ _ _ _ _ _ _ _ _ hfalse =>
          rcases eval_con_inv hfalse with ⟨fvs, hfvs, hr⟩
          rw [evalList_nil_inv hfvs] at hr; simp at hr
        | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

end Lean4Lisp.Proofs.O_LVL_1
