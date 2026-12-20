-- meta/proofs/DeclTTBridge.lean -- Concrete instantiation of `O_CORE.TypeTheory`
-- and `O_END_TO_END.LiteralTheory` against the independently specified, `Eval`-free
-- declarative Lean 4 type theory `DeclTT` (`meta/proofs/DeclTT.lean`), yielding
-- the unparameterised top-level theorem `O_END_TO_END_concrete_kernel_sound`
-- (closing Finding 1).

import O_END_TO_END

namespace Lean4Lisp.Proofs.DeclTTBridge

open KC
open Lean4Lisp.Kernel
open Lean4Lisp.Proofs.DeclTT
open O_CORE (mkScope)
open Lean4Lisp.Proofs.O_CORE (EvalN EvalListN MatchClauseN evalN_to_eval eval_to_evalN evalN_mono)

set_option maxRecDepth 8192

/-! ### 1. Basic `Eval` / `EvalN` inversion helpers -/

private theorem eval_var_eq {env : Env} {x : String} {v w : Val}
    (h : Eval prog env (Expr.var x) (Result.val w))
    (hl : lookupEnv env x = some v) : w = v := by
  cases h with
  | var _ _ v' hl' => rw [hl] at hl'; injection hl' with heq; exact heq.symm

private theorem eval_int_eq {env : Env} {k : Int} {v : Val}
    (h : Eval prog env (Expr.int k) (Result.val v)) : v = Val.int k := by
  cases h; rfl

private theorem eval_con_inv {env : Env} {tag : String} {args : List Expr} {r : Val}
    (h : Eval prog env (Expr.con tag args) (Result.val r)) :
    ∃ vs, EvalList prog env args vs ∧ r = Val.con tag vs := by
  cases h with | con _ _ _ vs hvs => exact ⟨vs, hvs, rfl⟩

private theorem eval_prim_inv {env : Env} {op : String} {args : List Expr} {r : Result}
    (h : Eval prog env (Expr.prim op args) r) :
    ∃ vs, EvalList prog env args vs ∧ evalPrim op vs = r := by
  cases h with | prim _ _ _ vs _ hvs hp => exact ⟨vs, hvs, hp⟩

private theorem eval_global_inv {env : Env} {g : String} {args : List Expr} {r : Result}
    (h : Eval prog env (Expr.global g args) r) :
    ∃ vs d, EvalList prog env args vs ∧ lookupProg prog g = some d ∧
      d.params.length = vs.length ∧ Eval prog (List.zip d.params vs) d.body r := by
  cases h with
  | global _ _ _ vs d _ hvs hl hlen hb => exact ⟨vs, d, hvs, hl, hlen, hb⟩

private theorem eval_letE_inv {env : Env} {x : String} {e1 e2 : Expr} {r : Result}
    (h : Eval prog env (Expr.letE x e1 e2) r) :
    ∃ v, Eval prog env e1 (Result.val v) ∧ Eval prog ((x, v) :: env) e2 r := by
  cases h with | letE _ _ _ _ v _ h1 h2 => exact ⟨v, h1, h2⟩

private theorem eval_matchE_inv {env : Env} {scrut : Expr} {cls : List Clause} {r : Result}
    (h : Eval prog env (Expr.matchE scrut cls) r) :
    ∃ v, Eval prog env scrut (Result.val v) ∧ MatchClause prog env v cls r := by
  cases h with | matchE _ _ _ v _ hs hm => exact ⟨v, hs, hm⟩

private theorem evalList_0_inv {env : Env} {vs : List Val}
    (h : EvalList prog env [] vs) : vs = [] := by cases h; rfl

private theorem evalList_1_inv {env : Env} {e1 : Expr} {vs : List Val}
    (h : EvalList prog env [e1] vs) :
    ∃ v1, vs = [v1] ∧ Eval prog env e1 (Result.val v1) := by
  cases h with | cons _ _ _ v1 rest h1 hr => rw [evalList_0_inv hr]; exact ⟨v1, rfl, h1⟩

private theorem evalList_2_inv {env : Env} {e1 e2 : Expr} {vs : List Val}
    (h : EvalList prog env [e1, e2] vs) :
    ∃ v1 v2, vs = [v1, v2] ∧ Eval prog env e1 (Result.val v1) ∧ Eval prog env e2 (Result.val v2) := by
  cases h with
  | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_1_inv hr with ⟨v2, rfl, h2⟩
    exact ⟨v1, v2, rfl, h1, h2⟩

private theorem evalList_3_inv {env : Env} {e1 e2 e3 : Expr} {vs : List Val}
    (h : EvalList prog env [e1, e2, e3] vs) :
    ∃ v1 v2 v3, vs = [v1, v2, v3] ∧
      Eval prog env e1 (Result.val v1) ∧ Eval prog env e2 (Result.val v2) ∧ Eval prog env e3 (Result.val v3) := by
  cases h with
  | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_2_inv hr with ⟨v2, v3, rfl, h2, h3⟩
    exact ⟨v1, v2, v3, rfl, h1, h2, h3⟩

private theorem evalList_4_inv {env : Env} {e1 e2 e3 e4 : Expr} {vs : List Val}
    (h : EvalList prog env [e1, e2, e3, e4] vs) :
    ∃ v1 v2 v3 v4, vs = [v1, v2, v3, v4] ∧
      Eval prog env e1 (Result.val v1) ∧ Eval prog env e2 (Result.val v2) ∧
      Eval prog env e3 (Result.val v3) ∧ Eval prog env e4 (Result.val v4) := by
  cases h with
  | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_3_inv hr with ⟨v2, v3, v4, rfl, h2, h3, h4⟩
    exact ⟨v1, v2, v3, v4, rfl, h1, h2, h3, h4⟩

private theorem mc_hit {env : Env} {tag : String} {vars : List String} {body : Expr}
    {rest : List Clause} {vargs : List Val} {r : Result}
    (hlen : vars.length = vargs.length)
    (h : MatchClause prog env (Val.con tag vargs) (Clause.con tag vars body :: rest) r) :
    Eval prog (List.zip vars vargs ++ env) body r := by
  cases h with
  | conHit _ _ _ _ _ _ _ _ heq _ hb => injection heq with _ hv; subst hv; exact hb
  | conMiss _ _ _ _ _ _ _ hm _ => exact absurd hlen (hm vargs rfl)

private theorem mc_miss {env : Env} {t1 t2 : String} {vargs : List Val}
    {vars : List String} {body : Expr} {rest : List Clause} {r : Result}
    (hne : t1 ≠ t2)
    (h : MatchClause prog env (Val.con t1 vargs) (Clause.con t2 vars body :: rest) r) :
    MatchClause prog env (Val.con t1 vargs) rest r := by
  cases h with
  | conHit _ _ _ _ _ _ _ _ heq _ _ => injection heq with ht; exact absurd ht hne
  | conMiss _ _ _ _ _ _ _ _ hr => exact hr

private theorem vargs_0 {vargs : List Val} (h : ([] : List String).length = vargs.length) :
    vargs = [] := by cases vargs with | nil => rfl | cons _ _ => simp at h

private theorem vargs_1 {s1 : String} {vargs : List Val} (h : [s1].length = vargs.length) :
    ∃ a, vargs = [a] := by
  cases vargs with | nil => simp at h | cons a r => cases r with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at h

private theorem vargs_2 {s1 s2 : String} {vargs : List Val} (h : [s1, s2].length = vargs.length) :
    ∃ a b, vargs = [a, b] := by
  cases vargs with
  | nil => simp at h
  | cons a r => cases r with
    | nil => simp at h
    | cons b r2 => cases r2 with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at h

private theorem vargs_3 {s1 s2 s3 : String} {vargs : List Val} (h : [s1, s2, s3].length = vargs.length) :
    ∃ a b c, vargs = [a, b, c] := by
  cases vargs with
  | nil => simp at h
  | cons a r => cases r with
    | nil => simp at h
    | cons b r2 => cases r2 with
      | nil => simp at h
      | cons c r3 => cases r3 with | nil => exact ⟨a, b, c, rfl⟩ | cons _ _ => simp at h

private theorem vargs_9 {s1 s2 s3 s4 s5 s6 s7 s8 s9 : String} {vargs : List Val}
    (h : [s1, s2, s3, s4, s5, s6, s7, s8, s9].length = vargs.length) :
    ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9, vargs = [a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  cases vargs with | nil => simp at h | cons a1 r1 =>
  cases r1 with | nil => simp at h | cons a2 r2 =>
  cases r2 with | nil => simp at h | cons a3 r3 =>
  cases r3 with | nil => simp at h | cons a4 r4 =>
  cases r4 with | nil => simp at h | cons a5 r5 =>
  cases r5 with | nil => simp at h | cons a6 r6 =>
  cases r6 with | nil => simp at h | cons a7 r7 =>
  cases r7 with | nil => simp at h | cons a8 r8 =>
  cases r8 with | nil => simp at h | cons a9 r9 =>
  cases r9 with | cons _ _ => simp at h | nil => exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩

private theorem vargs_4 {vs : List Val} (h : 4 = vs.length) :
    ∃ a b c d, vs = [a, b, c, d] := by
  match vs, h with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

private theorem vargs_5 {vs : List Val} (h : 5 = vs.length) :
    ∃ a b c d e, vs = [a, b, c, d, e] := by
  match vs, h with | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩

/-! ### 2. `EvalN` inversion helpers for recursive bridge proofs -/

private theorem evalN_var_eq {n : Nat} {env : Env} {x : String} {v w : Val}
    (h : EvalN prog n env (Expr.var x) (Result.val w))
    (hl : lookupEnv env x = some v) : w = v :=
  eval_var_eq (evalN_to_eval h) hl

private theorem evalN_int_eq {n : Nat} {env : Env} {k : Int} {v : Val}
    (h : EvalN prog n env (Expr.int k) (Result.val v)) : v = Val.int k :=
  eval_int_eq (evalN_to_eval h)

private theorem evalN_con_inv {n : Nat} {env : Env} {tag : String} {args : List Expr} {r : Val}
    (h : EvalN prog n env (Expr.con tag args) (Result.val r)) :
    ∃ m, m < n ∧ ∃ vs, EvalListN prog m env args vs ∧ r = Val.con tag vs := by
  cases h with | con m _ _ _ vs hvs => exact ⟨m, Nat.lt_succ_self m, vs, hvs, rfl⟩

private theorem evalN_prim_inv {n : Nat} {env : Env} {op : String} {args : List Expr} {r : Result}
    (h : EvalN prog n env (Expr.prim op args) r) :
    ∃ m, m < n ∧ ∃ vs, EvalListN prog m env args vs ∧ evalPrim op vs = r := by
  cases h with | prim m _ _ _ vs _ hvs hp => exact ⟨m, Nat.lt_succ_self m, vs, hvs, hp⟩

private theorem evalN_global_inv {n : Nat} {env : Env} {g : String} {args : List Expr} {r : Result}
    (h : EvalN prog n env (Expr.global g args) r) :
    ∃ m, m < n ∧ ∃ vs d, EvalListN prog m env args vs ∧ lookupProg prog g = some d ∧
      d.params.length = vs.length ∧ EvalN prog m (List.zip d.params vs) d.body r := by
  cases h with
  | global m _ _ _ vs d _ hvs hl hlen hb => exact ⟨m, Nat.lt_succ_self m, vs, d, hvs, hl, hlen, hb⟩

private theorem evalN_letE_inv {n : Nat} {env : Env} {x : String} {e1 e2 : Expr} {r : Result}
    (h : EvalN prog n env (Expr.letE x e1 e2) r) :
    ∃ m, m < n ∧ ∃ v, EvalN prog m env e1 (Result.val v) ∧ EvalN prog m ((x, v) :: env) e2 r := by
  cases h with | letE m _ _ _ _ v _ h1 h2 => exact ⟨m, Nat.lt_succ_self m, v, h1, h2⟩

private theorem evalN_matchE_inv {n : Nat} {env : Env} {scrut : Expr} {cls : List Clause} {r : Result}
    (h : EvalN prog n env (Expr.matchE scrut cls) r) :
    ∃ m, m < n ∧ ∃ v, EvalN prog m env scrut (Result.val v) ∧ MatchClauseN prog m env v cls r := by
  cases h with | matchE m _ _ _ v _ hs hm => exact ⟨m, Nat.lt_succ_self m, v, hs, hm⟩

private theorem evalListN_0_inv {n : Nat} {env : Env} {vs : List Val}
    (h : EvalListN prog n env [] vs) : vs = [] := by cases h; rfl

private theorem evalListN_1_inv {n : Nat} {env : Env} {e1 : Expr} {vs : List Val}
    (h : EvalListN prog n env [e1] vs) :
    ∃ m, m < n ∧ ∃ v1, vs = [v1] ∧ EvalN prog m env e1 (Result.val v1) := by
  cases h with
  | cons m _ _ _ v1 rest h1 hr => rw [evalListN_0_inv hr]; exact ⟨m, Nat.lt_succ_self m, v1, rfl, h1⟩

private theorem evalListN_2_inv {n : Nat} {env : Env} {e1 e2 : Expr} {vs : List Val}
    (h : EvalListN prog n env [e1, e2] vs) :
    ∃ m1 m2, m1 < n ∧ m2 < n ∧ ∃ v1 v2, vs = [v1, v2] ∧
      EvalN prog m1 env e1 (Result.val v1) ∧ EvalN prog m2 env e2 (Result.val v2) := by
  cases h with
  | cons m _ _ _ v1 rest h1 hr =>
    rcases evalListN_1_inv hr with ⟨m2, hm2, v2, rfl, h2⟩
    exact ⟨m, m2, Nat.lt_succ_self m, Nat.lt_trans hm2 (Nat.lt_succ_self m), v1, v2, rfl, h1, h2⟩

private theorem evalListN_3_inv {n : Nat} {env : Env} {e1 e2 e3 : Expr} {vs : List Val}
    (h : EvalListN prog n env [e1, e2, e3] vs) :
    ∃ m1 m2 m3, m1 < n ∧ m2 < n ∧ m3 < n ∧ ∃ v1 v2 v3, vs = [v1, v2, v3] ∧
      EvalN prog m1 env e1 (Result.val v1) ∧ EvalN prog m2 env e2 (Result.val v2) ∧
      EvalN prog m3 env e3 (Result.val v3) := by
  cases h with
  | cons m _ _ _ v1 rest h1 hr =>
    rcases evalListN_2_inv hr with ⟨m2, m3, hm2, hm3, v2, v3, rfl, h2, h3⟩
    exact ⟨m, m2, m3, Nat.lt_succ_self m, Nat.lt_trans hm2 (Nat.lt_succ_self m),
      Nat.lt_trans hm3 (Nat.lt_succ_self m), v1, v2, v3, rfl, h1, h2, h3⟩

private theorem evalListN_4_inv {n : Nat} {env : Env} {e1 e2 e3 e4 : Expr} {vs : List Val}
    (h : EvalListN prog n env [e1, e2, e3, e4] vs) :
    ∃ m1 m2 m3 m4, m1 < n ∧ m2 < n ∧ m3 < n ∧ m4 < n ∧ ∃ v1 v2 v3 v4, vs = [v1, v2, v3, v4] ∧
      EvalN prog m1 env e1 (Result.val v1) ∧ EvalN prog m2 env e2 (Result.val v2) ∧
      EvalN prog m3 env e3 (Result.val v3) ∧ EvalN prog m4 env e4 (Result.val v4) := by
  cases h with
  | cons m _ _ _ v1 rest h1 hr =>
    rcases evalListN_3_inv hr with ⟨m2, m3, m4, hm2, hm3, hm4, v2, v3, v4, rfl, h2, h3, h4⟩
    exact ⟨m, m2, m3, m4, Nat.lt_succ_self m, Nat.lt_trans hm2 (Nat.lt_succ_self m),
      Nat.lt_trans hm3 (Nat.lt_succ_self m), Nat.lt_trans hm4 (Nat.lt_succ_self m),
      v1, v2, v3, v4, rfl, h1, h2, h3, h4⟩

/-! ### 3. Bridge lemmas: `Eval prog` → `DeclTT` pure mathematical relations -/

private theorem eval_equal_inv {env : Env} {e1 e2 : Expr} {v1 v2 r : Val}
    (h : Eval prog env (Expr.prim "equal" [e1, e2]) (Result.val r))
    (h1 : Eval prog env e1 (Result.val v1))
    (h2 : Eval prog env e2 (Result.val v2)) :
    (r = Val.con "True" [] ∧ v1 = v2) ∨ (r = Val.con "False" [] ∧ v1 ≠ v2) := by
  rcases eval_prim_inv h with ⟨vs, hvs, hp⟩
  rcases evalList_2_inv hvs with ⟨a, b, rfl, ha, hb⟩
  have := O_END_TO_END.eval_det ha h1; injection this with ha'; subst ha'
  have := O_END_TO_END.eval_det hb h2; injection this with hb'; subst hb'
  simp only [evalPrim] at hp
  cases heq : valEq a b with
  | none => rw [heq] at hp; simp [typeError] at hp
  | some eq =>
    rw [heq] at hp; injection hp with hr; subst hr
    cases eq with
    | true => exact Or.inl ⟨rfl, O_LVL_1.valEq_eq_some_true a b heq⟩
    | false => exact Or.inr ⟨rfl, O_LVL_1.valEq_ne_of_some_false heq⟩

theorem eval_member_to_decl {x xs : Val}
    (h : Eval prog [("x", x), ("xs", xs)] fn_member_p.body (Result.val (Val.con "True" []))) :
    DeclMember x xs := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    unfold fn_member_p at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vxs, hvxs, hmxs⟩
    cases evalN_var_eq hvxs rfl
    cases hmxs with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hnil =>
      rcases evalN_con_inv hnil with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hmxs2 =>
      cases hmxs2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hcons =>
        rcases vargs_2 hlen with ⟨hd, tl, rfl⟩; subst heq
        rcases evalN_matchE_inv hcons with ⟨m3, hm3, veq, hveq, hmeq⟩
        have heq_res := eval_equal_inv (evalN_to_eval hveq)
          (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl)
        rcases heq_res with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
        · exact DeclMember.head tl
        · cases hmeq with
          | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
          | conMiss _ _ _ _ _ _ _ _ _ hmeq2 =>
            cases hmeq2 with
            | conHit m4 _ _ _ _ _ _ _ _ _ _ hrec =>
              rcases evalN_global_inv hrec with ⟨m5, hm5, rvs, rd, hrvs, hrl, _, hrb⟩
              have h0 : lookupProg prog "member?" = some fn_member_p := rfl
              rw [h0] at hrl; injection hrl with hrd; subst hrd
              rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
              cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
              have hlt : m5 < n := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4)
                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3
                  (Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))))
              exact DeclMember.tail hd tl (ih m5 hlt hrb)
            | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3
      | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3

theorem eval_zip_pairs_to_decl {xsL ysL : List Val} {subst : Val}
    (hlen : xsL.length = ysL.length)
    (h : Eval prog [("xs", encodeValList xsL), ("ys", encodeValList ysL)] fn_zip_pairs.body (Result.val subst)) :
    DeclZipPairs (encodeValList xsL) (encodeValList ysL) subst := by
  induction xsL generalizing ysL subst with
  | nil =>
    cases ysL with
    | cons _ _ => simp at hlen
    | nil =>
      unfold fn_zip_pairs at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vxs, hvxs, hmxs⟩
      cases eval_var_eq hvxs rfl
      have hnil := mc_hit rfl hmxs
      rcases eval_con_inv hnil with ⟨nvs, hnvs, hr⟩
      rw [evalList_0_inv hnvs] at hr; subst hr
      exact DeclZipPairs.nil
  | cons x xs' ih =>
    cases ysL with
    | nil => simp at hlen
    | cons y ys' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      unfold fn_zip_pairs at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vxs, hvxs, hmxs⟩
      cases eval_var_eq hvxs rfl
      have hmxs2 := mc_miss (by decide) hmxs
      have hcons := mc_hit rfl hmxs2
      rcases eval_matchE_inv hcons with ⟨vys, hvys, hmys⟩
      cases eval_var_eq hvys rfl
      have hbc := mc_hit rfl hmys
      rcases eval_con_inv hbc with ⟨cvs, hcvs, hr⟩
      rcases evalList_2_inv hcvs with ⟨ch, ct, rfl, hch, hct⟩
      rcases eval_con_inv hch with ⟨pvs, hpvs, hch_eq⟩
      rcases evalList_2_inv hpvs with ⟨px, py, rfl, hpx, hpy⟩
      cases eval_var_eq hpx rfl; cases eval_var_eq hpy rfl
      rcases eval_global_inv hct with ⟨zvs, zd, hzvs, hzl, _, hzb⟩
      have h0 : lookupProg prog "zip-pairs" = some fn_zip_pairs := rfl
      rw [h0] at hzl; injection hzl with hzd; subst hzd
      rcases evalList_2_inv hzvs with ⟨z1, z2, rfl, hz1, hz2⟩
      cases eval_var_eq hz1 rfl; cases eval_var_eq hz2 rfl
      subst hr; subst hch_eq
      exact DeclZipPairs.cons x (encodeValList xs') y (encodeValList ys') ct (ih hlen hzb)

theorem eval_lookup_to_decl {k alist r : Val}
    (h : Eval prog [("k", k), ("alist", alist)] fn_lookup.body (Result.val r)) :
    (r = Val.con "None" [] ∧ DeclLookupAssoc k alist none) ∨
    (∃ v, r = Val.con "Some" [v] ∧ DeclLookupAssoc k alist (some v)) := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing alist r with
  | ind n ih =>
    unfold fn_lookup at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, va, hva, hma⟩
    cases evalN_var_eq hva rfl
    cases hma with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hnil =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases evalN_con_inv hnil with ⟨_, _, nvs, hnvs, hr⟩
      rw [evalListN_0_inv hnvs] at hr; subst hr
      exact Or.inl ⟨rfl, DeclLookupAssoc.nil⟩
    | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
      cases hma2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hcons =>
        rcases vargs_2 hlen with ⟨e, rest, rfl⟩; subst heq
        rcases evalN_matchE_inv hcons with ⟨m3, hm3, ve, hve, hme⟩
        cases evalN_var_eq hve rfl
        cases hme with
        | conHit m4 _ _ _ _ _ _ pvargs _ peq plen hpair =>
          rcases vargs_2 plen with ⟨key, v, rfl⟩; subst peq
          rcases evalN_matchE_inv hpair with ⟨m5, hm5, veq, hveq, hmeq⟩
          rcases eval_equal_inv (evalN_to_eval hveq) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) with
            ⟨rfl, rfl⟩ | ⟨rfl, hne⟩
          · cases hmeq with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hsome =>
              rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs, hr⟩
              rcases evalListN_1_inv hsvs with ⟨_, _, sv, rfl, hsv⟩
              cases evalN_var_eq hsv rfl; subst hr
              exact Or.inr ⟨v, rfl, DeclLookupAssoc.hit v rest⟩
            | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
          · cases hmeq with
            | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
            | conMiss _ _ _ _ _ _ _ _ _ hmeq2 =>
              cases hmeq2 with
              | conHit m6 _ _ _ _ _ _ _ _ _ _ hrec =>
                rcases evalN_global_inv hrec with ⟨m7, hm7, rvs, rd, hrvs, hrl, _, hrb⟩
                have h0 : lookupProg prog "lookup" = some fn_lookup := rfl
                rw [h0] at hrl; injection hrl with hrd; subst hrd
                rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
                cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
                have hlt : m7 < n := Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self m6)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5
                    (Nat.lt_trans (Nat.lt_succ_self m4) (Nat.lt_trans hm3
                      (Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))))))
                rcases ih m7 hlt hrb with ⟨rfl, hnone⟩ | ⟨v', rfl, hsome⟩
                · exact Or.inl ⟨rfl, DeclLookupAssoc.miss key v rest none hne hnone⟩
                · exact Or.inr ⟨v', rfl, DeclLookupAssoc.miss key v rest (some v') hne hsome⟩
              | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3
        | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3
      | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3

theorem eval_find_rule_to_decl {cn rules r : Val}
    (h : Eval prog [("cn", cn), ("rules", rules)] fn_find_rule.body (Result.val r)) :
    (r = Val.con "None" [] ∧ DeclFindRule cn rules none) ∨
    (∃ nf rhs, r = Val.con "Some" [Val.con "Rule" [cn, nf, rhs]] ∧
      DeclFindRule cn rules (some (Val.con "Rule" [cn, nf, rhs]))) := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing rules r with
  | ind n ih =>
    unfold fn_find_rule at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vr, hvr, hmr⟩
    cases evalN_var_eq hvr rfl
    cases hmr with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hnil =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases evalN_con_inv hnil with ⟨_, _, nvs, hnvs, hr⟩
      rw [evalListN_0_inv hnvs] at hr; subst hr
      exact Or.inl ⟨rfl, DeclFindRule.nil⟩
    | conMiss _ _ _ _ _ _ _ _ _ hmr2 =>
      cases hmr2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hcons =>
        rcases vargs_2 hlen with ⟨rl, rest, rfl⟩; subst heq
        rcases evalN_matchE_inv hcons with ⟨m3, hm3, vrl, hvrl, hmrl⟩
        cases evalN_var_eq hvrl rfl
        cases hmrl with
        | conHit m4 _ _ _ _ _ _ rvargs _ req rlen hrule =>
          rcases vargs_3 rlen with ⟨rc, rnf, rrhs, rfl⟩; subst req
          rcases evalN_matchE_inv hrule with ⟨m5, hm5, veq, hveq, hmeq⟩
          rcases eval_equal_inv (evalN_to_eval hveq) (Eval.var _ _ _ rfl) (Eval.var _ _ _ rfl) with
            ⟨rfl, rfl⟩ | ⟨rfl, hne⟩
          · cases hmeq with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hsome =>
              rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs, hr⟩
              rcases evalListN_1_inv hsvs with ⟨_, _, sv, rfl, hsv⟩
              cases evalN_var_eq hsv rfl; subst hr
              exact Or.inr ⟨rnf, rrhs, rfl, DeclFindRule.hit rnf rrhs rest⟩
            | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
          · cases hmeq with
            | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
            | conMiss _ _ _ _ _ _ _ _ _ hmeq2 =>
              cases hmeq2 with
              | conHit m6 _ _ _ _ _ _ _ _ _ _ hrec =>
                rcases evalN_global_inv hrec with ⟨m7, hm7, rvs, rd, hrvs, hrl, _, hrb⟩
                have h0 : lookupProg prog "find-rule" = some fn_find_rule := rfl
                rw [h0] at hrl; injection hrl with hrd; subst hrd
                rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
                cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
                have hlt : m7 < n := Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self m6)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5
                    (Nat.lt_trans (Nat.lt_succ_self m4) (Nat.lt_trans hm3
                      (Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))))))
                rcases ih m7 hlt hrb with ⟨rfl, hnone⟩ | ⟨nf', rhs', rfl, hsome⟩
                · exact Or.inl ⟨rfl, DeclFindRule.miss rc rnf rrhs rest none hne hnone⟩
                · exact Or.inr ⟨nf', rhs', rfl, DeclFindRule.miss rc rnf rrhs rest _ hne hsome⟩
              | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3
        | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3
      | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3

theorem eval_proj_list_to_decl {sname e : Val} {i nf : Int} {ps : List Val}
    (h : Eval prog [("sname", sname), ("i", Val.int i), ("n", Val.int nf), ("e", e)]
      fn_proj_list.body (Result.val (encodeValList ps))) :
    DeclProjList sname e i nf ps := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing i ps with
  | ind n ih =>
    unfold fn_proj_list at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vc, hvc, hmc⟩
    rcases evalN_prim_inv hvc with ⟨_, _, pvs, hpvs, hp⟩
    rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
    cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
    simp [evalPrim] at hp; subst hp
    cases hlt : decide (i < nf) with
    | true =>
      have hilt : i < nf := of_decide_eq_true hlt
      rw [hlt] at hmc
      cases hmc with
      | conHit m2 _ _ _ _ _ _ _ _ _ _ hstep =>
        rcases evalN_con_inv hstep with ⟨m3, hm3, cvs, hcvs, hr⟩
        rcases evalListN_2_inv hcvs with ⟨m4, m5, hm4, hm5, ch, ct, rfl, hch, hct⟩
        rcases evalN_con_inv hch with ⟨_, _, pv, hpv, hch_eq⟩
        rcases evalListN_3_inv hpv with ⟨_, _, _, _, _, _, s1, s2, s3, rfl, hs1, hs2, hs3⟩
        cases evalN_var_eq hs1 rfl; cases evalN_var_eq hs2 rfl; cases evalN_var_eq hs3 rfl
        rcases evalN_global_inv hct with ⟨m6, hm6, rvs, rd, hrvs, hrl, _, hrb⟩
        have h0 : lookupProg prog "proj-list" = some fn_proj_list := rfl
        rw [h0] at hrl; injection hrl with hrd; subst hrd
        rcases evalListN_4_inv hrvs with ⟨_, _, _, _, _, _, _, _, r1, r2, r3, r4, rfl, hr1, hr2, hr3, hr4⟩
        cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr3 rfl; cases evalN_var_eq hr4 rfl
        rcases evalN_prim_inv hr2 with ⟨_, _, avs, havs, hap⟩
        rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
        cases evalN_var_eq ha1 rfl; cases evalN_int_eq ha2
        simp [evalPrim] at hap; subst hap
        cases ps with
        | nil => simp [encodeValList] at hr
        | cons ph pt =>
          simp [encodeValList] at hr
          rcases hr with ⟨rfl, rfl⟩
          subst hch_eq
          have hlt' : m6 < n := Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans hm3
            (Nat.lt_trans (Nat.lt_succ_self m2) hm1)))
          exact DeclProjList.step i nf pt hilt (ih m6 hlt' hrb)
      | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
    | false =>
      have hnlt : ¬ (i < nf) := of_decide_eq_false hlt
      rw [hlt] at hmc
      cases hmc with
      | conHit _ _ _ _ _ _ _ _ _ heq _ _ => simp [boolVal] at heq
      | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
        cases hmc2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hnil =>
          rcases evalN_con_inv hnil with ⟨_, _, nvs, hnvs, hr⟩
          rw [evalListN_0_inv hnvs] at hr
          cases ps with
          | nil => exact DeclProjList.done i nf hnlt
          | cons _ _ => simp [encodeValList] at hr
        | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)

/-! #### 3a. Locally nameless substitution & binding bridges -/

private theorem evalN_bool_match_inv {n : Nat} {env : Env} {e1 e2 : Expr} {r : Val}
    (h : EvalN prog n env (Expr.matchE e1 [Clause.con "True" [] e2, Clause.con "False" [] (Expr.con "False" [])])
      (Result.val r)) :
    ∃ m1 m2, m1 < n ∧ m2 < n ∧
      ((EvalN prog m1 env e1 (Result.val (Val.con "True" [])) ∧ EvalN prog m2 env e2 (Result.val r)) ∨
       (EvalN prog m1 env e1 (Result.val (Val.con "False" [])) ∧ r = Val.con "False" [])) := by
  rcases evalN_matchE_inv h with ⟨m1, hm1, v1, hv1, hm⟩
  cases hm with
  | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
    rw [vargs_0 hlen] at heq; subst heq
    exact ⟨m2 + 1, m2, hm1, Nat.lt_trans (Nat.lt_succ_self m2) hm1, Or.inl ⟨hv1, hb⟩⟩
  | conMiss m1' _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hf =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases evalN_con_inv hf with ⟨_, _, nvs, hnvs, hr⟩
      rw [evalListN_0_inv hnvs] at hr; subst hr
      exact ⟨m2 + 1 + 1, m2, hm1, Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1),
        Or.inr ⟨hv1, rfl⟩⟩
    | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3

private theorem eval_not_true_inv {v : Val}
    (h : Eval prog [("b", v)] fn_not.body (Result.val (Val.con "True" []))) :
    v = Val.con "False" [] := by
  unfold fn_not at h; dsimp only at h
  cases h with
  | matchE _ _ _ sv _ hsv hcl =>
    cases eval_var_eq hsv rfl
    cases hcl with
    | conHit _ _ _ _ _ _ _ _ hveq _ hb =>
      cases hveq
      generalize hr : Result.val (Val.con "True" []) = res at hb
      cases hb; simp at hr
    | conMiss _ _ _ _ _ _ _ _ hcl2 =>
      cases hcl2 with
      | conHit _ _ _ _ _ _ vargs _ hveq hlen _ =>
        rw [vargs_0 hlen] at hveq; exact hveq
      | conMiss _ _ _ _ _ _ _ _ hcl3 => cases hcl3

private theorem evalN_int_max_inv {n : Nat} {x y : Val} {r : Val}
    (h : EvalN prog n [("a", x), ("b", y)] fn_int_max.body (Result.val r)) :
    ∃ ix iy : Int, x = Val.int ix ∧ y = Val.int iy ∧ r = Val.int (max ix iy) := by
  unfold fn_int_max at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, sv, hsv, hcl⟩
  rcases evalN_prim_inv hsv with ⟨_, _, pvs, hpvs, hp⟩
  rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
  cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
  cases x with
  | con _ _ => simp [evalPrim, typeError] at hp
  | closure _ _ _ => simp [evalPrim, typeError] at hp
  | int ix =>
    cases y with
    | con _ _ => simp [evalPrim, typeError] at hp
    | closure _ _ _ => simp [evalPrim, typeError] at hp
    | int iy =>
      simp [evalPrim, boolVal] at hp; subst hp
      by_cases hlt : ix < iy
      · simp only [hlt, ↓reduceIte] at hcl
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hb =>
          cases evalN_var_eq hb rfl
          exact ⟨ix, iy, rfl, rfl, congrArg Val.int (by omega)⟩
        | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
      · simp only [hlt, ↓reduceIte] at hcl
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ _ heq _ _ => simp at heq
        | conMiss _ _ _ _ _ _ _ _ _ hcl2 =>
          cases hcl2 with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hb =>
            cases evalN_var_eq hb rfl
            exact ⟨ix, iy, rfl, rfl, congrArg Val.int (by omega)⟩
          | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)

private theorem evalN_bvar_range_to_decl {n : Nat} {e : Val} {r : Val}
    (hn : EvalN prog n [("e", e)] fn_bvar_range.body (Result.val r)) :
    ∃ ri : Int, r = Val.int ri ∧ ∀ off : Int, ri ≤ off → DeclBvarsBelow e off true := by
  induction n using Nat.strongRecOn generalizing e r with
  | ind n ih =>
    unfold fn_bvar_range at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, ve, hve, hme⟩
    cases evalN_var_eq hve rfl
    have h0r : lookupProg prog "bvar-range" = some fn_bvar_range := rfl
    have h0m : lookupProg prog "int-max" = some fn_int_max := rfl
    cases hme with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_1 hlen with ⟨vi, rfl⟩; subst heq
      rcases evalN_matchE_inv hb with ⟨_, _, vc, hvc, hmc⟩
      rcases evalN_prim_inv hvc with ⟨_, _, pvs, hpvs, hp⟩
      rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
      cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2
      cases vi with
      | con _ _ => simp [evalPrim, typeError] at hp
      | closure _ _ _ => simp [evalPrim, typeError] at hp
      | int i =>
        simp [evalPrim, boolVal] at hp; subst hp
        by_cases hlt : i < 0
        · simp only [hlt, ↓reduceIte] at hmc
          cases hmc with
          | conHit _ _ _ _ _ _ _ _ _ _ _ h0 =>
            cases evalN_int_eq h0
            refine ⟨0, rfl, fun off hoff => ?_⟩
            have hi : decide (i < off) = true := by simp; omega
            rw [← hi]; exact DeclBvarsBelow.bvar i off
          | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
        · simp only [hlt, ↓reduceIte] at hmc
          cases hmc with
          | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
          | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
            cases hmc2 with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hadd =>
              rcases evalN_prim_inv hadd with ⟨_, _, avs, havs, hap⟩
              rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
              cases evalN_var_eq ha1 rfl; cases evalN_int_eq ha2
              simp [evalPrim] at hap; subst hap
              refine ⟨i + 1, rfl, fun off hoff => ?_⟩
              have hi : decide (i < off) = true := by simp; omega
              rw [← hi]; exact DeclBvarsBelow.bvar i off
            | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
    | conMiss _ _ _ _ _ _ _ _ hmiss1 hme2 =>
      cases hme2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2 hlen with ⟨f, a, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_global_inv hb with ⟨m3, hm3, mvs, md, hmvs, hml, _, hmb⟩
        rw [h0m] at hml; injection hml with hmd; subst hmd
        rcases evalListN_2_inv hmvs with ⟨mf, ma, hmf, hma, vf, va, rfl, hf, ha⟩
        rcases evalN_global_inv hf with ⟨mf1, hmf1, fvs, fd, hfvs, hfl, _, hfb⟩
        rw [h0r] at hfl; injection hfl with hfd; subst hfd
        rcases evalListN_1_inv hfvs with ⟨_, _, f1, rfl, hf1⟩; cases evalN_var_eq hf1 rfl
        rcases evalN_global_inv ha with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
        rw [h0r] at hal; injection hal with had; subst had
        rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
        rcases ih mf1 (Nat.lt_trans hmf1 (Nat.lt_trans hmf (Nat.lt_trans hm3 hbase))) hfb with ⟨rf, rfl, ihf⟩
        rcases ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma (Nat.lt_trans hm3 hbase))) hab with ⟨ra, rfl, iha⟩
        rcases evalN_int_max_inv hmb with ⟨ix, iy, hix, hiy, hr⟩
        injection hix with hix'; subst hix'; injection hiy with hiy'; subst hiy'
        exact ⟨max rf ra, hr, fun off hoff =>
          DeclBvarsBelow.app f a off true true (ihf off (by omega)) (iha off (by omega))⟩
      | conMiss _ _ _ _ _ _ _ _ hmiss2 hme3 =>
        cases hme3 with
        | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
          have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))
          rcases evalN_global_inv hb with ⟨m3, hm3, mvs, md, hmvs, hml, _, hmb⟩
          rw [h0m] at hml; injection hml with hmd; subst hmd
          rcases evalListN_2_inv hmvs with ⟨md1, mb0, hmd1, hmb0, vd, vb0, rfl, hd, hb0⟩
          rcases evalN_global_inv hd with ⟨md2, hmd2, dvs, dd, hdvs, hdl, _, hdb⟩
          rw [h0r] at hdl; injection hdl with hdd; subst hdd
          rcases evalListN_1_inv hdvs with ⟨_, _, d1, rfl, hd1⟩; cases evalN_var_eq hd1 rfl
          rcases evalN_global_inv hb0 with ⟨m4, hm4, m2vs, m2d, hm2vs, hm2l, _, hm2b⟩
          rw [h0m] at hm2l; injection hm2l with hm2d; subst hm2d
          rcases evalListN_2_inv hm2vs with ⟨_, mb1, _, hmb1, v0, vb1, rfl, h0, hb1⟩
          cases evalN_int_eq h0
          rcases evalN_prim_inv hb1 with ⟨m5, hm5, pvs, hpvs, hp⟩
          rcases evalListN_2_inv hpvs with ⟨mb2, _, hmb2, _, vb, v1, rfl, hgb, h1⟩
          cases evalN_int_eq h1
          rcases evalN_global_inv hgb with ⟨mb3, hmb3, bvs, bd, hbvs, hbl, _, hbb⟩
          rw [h0r] at hbl; injection hbl with hbd; subst hbd
          rcases evalListN_1_inv hbvs with ⟨_, _, b1, rfl, hb1'⟩; cases evalN_var_eq hb1' rfl
          rcases ih md2 (Nat.lt_trans hmd2 (Nat.lt_trans hmd1 (Nat.lt_trans hm3 hbase))) hdb with ⟨rd, rfl, ihd⟩
          rcases ih mb3 (Nat.lt_trans hmb3 (Nat.lt_trans hmb2 (Nat.lt_trans hm5 (Nat.lt_trans hmb1 (Nat.lt_trans hm4 (Nat.lt_trans hmb0 (Nat.lt_trans hm3 hbase))))))) hbb with ⟨rb, rfl, ihb⟩
          simp [evalPrim] at hp; subst hp
          rcases evalN_int_max_inv hm2b with ⟨_, _, h0eq, hb1eq, hvb0⟩
          injection h0eq with h0'; subst h0'; injection hb1eq with hb1'; subst hb1'; subst hvb0
          rcases evalN_int_max_inv hmb with ⟨_, _, hdeq, hbe2, hr⟩
          injection hdeq with hd'; subst hd'; injection hbe2 with hb2'; subst hb2'
          exact ⟨max rd (max 0 (rb - 1)), hr, fun off hoff =>
            DeclBvarsBelow.lam d b off true true (ihd off (by omega)) (ihb (off + 1) (by omega))⟩
        | conMiss _ _ _ _ _ _ _ _ hmiss3 hme4 =>
          cases hme4 with
          | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
            rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
            have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))
            rcases evalN_global_inv hb with ⟨m3, hm3, mvs, md, hmvs, hml, _, hmb⟩
            rw [h0m] at hml; injection hml with hmd; subst hmd
            rcases evalListN_2_inv hmvs with ⟨md1, mb0, hmd1, hmb0, vd, vb0, rfl, hd, hb0⟩
            rcases evalN_global_inv hd with ⟨md2, hmd2, dvs, dd, hdvs, hdl, _, hdb⟩
            rw [h0r] at hdl; injection hdl with hdd; subst hdd
            rcases evalListN_1_inv hdvs with ⟨_, _, d1, rfl, hd1⟩; cases evalN_var_eq hd1 rfl
            rcases evalN_global_inv hb0 with ⟨m4, hm4, m2vs, m2d, hm2vs, hm2l, _, hm2b⟩
            rw [h0m] at hm2l; injection hm2l with hm2d; subst hm2d
            rcases evalListN_2_inv hm2vs with ⟨_, mb1, _, hmb1, v0, vb1, rfl, h0, hb1⟩
            cases evalN_int_eq h0
            rcases evalN_prim_inv hb1 with ⟨m5, hm5, pvs, hpvs, hp⟩
            rcases evalListN_2_inv hpvs with ⟨mb2, _, hmb2, _, vb, v1, rfl, hgb, h1⟩
            cases evalN_int_eq h1
            rcases evalN_global_inv hgb with ⟨mb3, hmb3, bvs, bd, hbvs, hbl, _, hbb⟩
            rw [h0r] at hbl; injection hbl with hbd; subst hbd
            rcases evalListN_1_inv hbvs with ⟨_, _, b1, rfl, hb1'⟩; cases evalN_var_eq hb1' rfl
            rcases ih md2 (Nat.lt_trans hmd2 (Nat.lt_trans hmd1 (Nat.lt_trans hm3 hbase))) hdb with ⟨rd, rfl, ihd⟩
            rcases ih mb3 (Nat.lt_trans hmb3 (Nat.lt_trans hmb2 (Nat.lt_trans hm5 (Nat.lt_trans hmb1 (Nat.lt_trans hm4 (Nat.lt_trans hmb0 (Nat.lt_trans hm3 hbase))))))) hbb with ⟨rb, rfl, ihb⟩
            simp [evalPrim] at hp; subst hp
            rcases evalN_int_max_inv hm2b with ⟨_, _, h0eq, hb1eq, hvb0⟩
            injection h0eq with h0'; subst h0'; injection hb1eq with hb1'; subst hb1'; subst hvb0
            rcases evalN_int_max_inv hmb with ⟨_, _, hdeq, hbe2, hr⟩
            injection hdeq with hd'; subst hd'; injection hbe2 with hb2'; subst hb2'
            exact ⟨max rd (max 0 (rb - 1)), hr, fun off hoff =>
              DeclBvarsBelow.pi d b off true true (ihd off (by omega)) (ihb (off + 1) (by omega))⟩
          | conMiss _ _ _ _ _ _ _ _ hmiss4 hme5 =>
            cases hme5 with
            | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
              rcases vargs_3 hlen with ⟨t, v, b, rfl⟩; subst heq
              have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))))
              rcases evalN_global_inv hb with ⟨m3, hm3, mvs, md, hmvs, hml, _, hmb⟩
              rw [h0m] at hml; injection hml with hmd; subst hmd
              rcases evalListN_2_inv hmvs with ⟨mt1, mvb, hmt1, hmvb, vt, vvb, rfl, ht, hvb⟩
              rcases evalN_global_inv ht with ⟨mt2, hmt2, tvs, td, htvs, htl, _, htb⟩
              rw [h0r] at htl; injection htl with htd; subst htd
              rcases evalListN_1_inv htvs with ⟨_, _, t1, rfl, ht1⟩; cases evalN_var_eq ht1 rfl
              rcases evalN_global_inv hvb with ⟨m4, hm4, m2vs, m2d, hm2vs, hm2l, _, hm2b⟩
              rw [h0m] at hm2l; injection hm2l with hm2d; subst hm2d
              rcases evalListN_2_inv hm2vs with ⟨mv1, mb0, hmv1, hmb0, vv, vb0, rfl, hv, hb0⟩
              rcases evalN_global_inv hv with ⟨mv2, hmv2, vvs, vd, hvvs, hvl, _, hvb'⟩
              rw [h0r] at hvl; injection hvl with hvd; subst hvd
              rcases evalListN_1_inv hvvs with ⟨_, _, v1, rfl, hv1⟩; cases evalN_var_eq hv1 rfl
              rcases evalN_global_inv hb0 with ⟨m5, hm5, m3vs, m3d, hm3vs, hm3l, _, hm3b⟩
              rw [h0m] at hm3l; injection hm3l with hm3d; subst hm3d
              rcases evalListN_2_inv hm3vs with ⟨_, mb1, _, hmb1, v0, vb1, rfl, h0, hb1⟩
              cases evalN_int_eq h0
              rcases evalN_prim_inv hb1 with ⟨m6, hm6, pvs, hpvs, hp⟩
              rcases evalListN_2_inv hpvs with ⟨mb2, _, hmb2, _, vb, v1', rfl, hgb, h1⟩
              cases evalN_int_eq h1
              rcases evalN_global_inv hgb with ⟨mb3, hmb3, bvs, bd, hbvs, hbl, _, hbb⟩
              rw [h0r] at hbl; injection hbl with hbd; subst hbd
              rcases evalListN_1_inv hbvs with ⟨_, _, b1, rfl, hb1'⟩; cases evalN_var_eq hb1' rfl
              rcases ih mt2 (Nat.lt_trans hmt2 (Nat.lt_trans hmt1 (Nat.lt_trans hm3 hbase))) htb with ⟨rt, rfl, iht⟩
              rcases ih mv2 (Nat.lt_trans hmv2 (Nat.lt_trans hmv1 (Nat.lt_trans hm4 (Nat.lt_trans hmvb (Nat.lt_trans hm3 hbase))))) hvb' with ⟨rv, rfl, ihv⟩
              rcases ih mb3 (Nat.lt_trans hmb3 (Nat.lt_trans hmb2 (Nat.lt_trans hm6 (Nat.lt_trans hmb1 (Nat.lt_trans hm5 (Nat.lt_trans hmb0 (Nat.lt_trans hm4 (Nat.lt_trans hmvb (Nat.lt_trans hm3 hbase))))))))) hbb with ⟨rb, rfl, ihb⟩
              simp [evalPrim] at hp; subst hp
              rcases evalN_int_max_inv hm3b with ⟨_, _, h0eq, hb1eq, hvb0⟩
              injection h0eq with h0'; subst h0'; injection hb1eq with hb1'; subst hb1'; subst hvb0
              rcases evalN_int_max_inv hm2b with ⟨_, _, hveq, hbe2, hvvb⟩
              injection hveq with hv'; subst hv'; injection hbe2 with hb2'; subst hb2'; subst hvvb
              rcases evalN_int_max_inv hmb with ⟨_, _, hteq, hbe3, hr⟩
              injection hteq with ht'; subst ht'; injection hbe3 with hb3'; subst hb3'
              exact ⟨max rt (max rv (max 0 (rb - 1))), hr, fun off hoff =>
                DeclBvarsBelow.letE t v b off true true true (iht off (by omega)) (ihv off (by omega)) (ihb (off + 1) (by omega))⟩
            | conMiss _ _ _ _ _ _ _ _ hmiss5 hme6 =>
              cases hme6 with
              | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
                rcases vargs_3 hlen with ⟨sn, i, x, rfl⟩; subst heq
                rcases evalN_global_inv hb with ⟨m3, hm3, xvs, xd, hxvs, hxl, _, hxb⟩
                rw [h0r] at hxl; injection hxl with hxd; subst hxd
                rcases evalListN_1_inv hxvs with ⟨_, _, x1, rfl, hx1⟩; cases evalN_var_eq hx1 rfl
                have hlt : m3 < n := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self m2)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans (Nat.lt_succ_self _) hm1))))))
                rcases ih m3 hlt hxb with ⟨rx, hr, ihx⟩
                exact ⟨rx, hr, fun off hoff => DeclBvarsBelow.proj sn i x off true (ihx off hoff)⟩
              | conMiss _ _ _ _ _ _ _ _ hmiss6 hme7 =>
                cases hme7 with
                | default _ _ _ _ _ _ h0 =>
                  cases evalN_int_eq h0
                  exact ⟨0, rfl, fun off _ => DeclBvarsBelow.other e off
                    (fun i h => hmiss1 [i] h rfl)
                    (fun f a h => hmiss2 [f, a] h rfl)
                    (fun d b h => hmiss3 [d, b] h rfl)
                    (fun d b h => hmiss4 [d, b] h rfl)
                    (fun t v b h => hmiss5 [t, v, b] h rfl)
                    (fun sn i x h => hmiss6 [sn, i, x] h rfl)⟩

theorem eval_bvars_below_true_to_decl {e : Val} {off : Int}
    (h : Eval prog [("e", e), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" []))) :
    DeclBvarsBelow e off true := by
  unfold fn_bvars_below_p at h; dsimp only at h
  rcases eval_global_inv h with ⟨nvs, nd, hnvs, hnl, _, hnb⟩
  have h0n : lookupProg prog "not" = some fn_not := rfl
  rw [h0n] at hnl; injection hnl with hnd; subst hnd
  rcases evalList_1_inv hnvs with ⟨vc, rfl, hvc⟩
  have hvc' := eval_not_true_inv hnb; subst hvc'
  rcases eval_prim_inv hvc with ⟨pvs, hpvs, hp⟩
  rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
  cases eval_var_eq hp1 rfl
  rcases eval_global_inv hp2 with ⟨rvs, rd, hrvs, hrl, _, hrb⟩
  have h0r : lookupProg prog "bvar-range" = some fn_bvar_range := rfl
  rw [h0r] at hrl; injection hrl with hrd; subst hrd
  rcases evalList_1_inv hrvs with ⟨r1, rfl, hr1⟩; cases eval_var_eq hr1 rfl
  rcases eval_to_evalN hrb with ⟨n, hn⟩
  rcases evalN_bvar_range_to_decl hn with ⟨ri, rfl, hdecl⟩
  simp [evalPrim, boolVal] at hp
  exact hdecl off (by omega)

theorem eval_instantiate_at_to_decl {e v r : Val} {off : Int}
    (h : Eval prog [("e", e), ("v", v), ("off", Val.int off)] fn_instantiate_at.body (Result.val r)) :
    DeclInstantiateAt v e off r := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing e off r with
  | ind n ih =>
    unfold fn_instantiate_at at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vb, hvb, hmb⟩
    cases hmb with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen ht =>
      rw [vargs_0 hlen] at heq; subst heq
      cases evalN_var_eq ht rfl
      rcases evalN_global_inv hvb with ⟨_, _, bvs, bd, hbvs, hbl, _, hbb⟩
      have h0 : lookupProg prog "bvars-below?" = some fn_bvars_below_p := rfl
      rw [h0] at hbl; injection hbl with hbd; subst hbd
      rcases evalListN_2_inv hbvs with ⟨_, _, _, _, b1, b2, rfl, hb1, hb2⟩
      cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl
      exact DeclInstantiateAt.bvarsBelow e off (eval_bvars_below_true_to_decl (evalN_to_eval hbb))
    | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
      cases hmb2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hf =>
        rw [vargs_0 hlen] at heq; subst heq
        rcases evalN_global_inv hf with ⟨m3, hm3, nvs, nd, hnvs, hnl, _, hnb⟩
        have h0n : lookupProg prog "instantiate-at-node" = some fn_instantiate_at_node := rfl
        rw [h0n] at hnl; injection hnl with hnd; subst hnd
        rcases evalListN_3_inv hnvs with ⟨_, _, _, _, _, _, n1, n2, n3, rfl, hn1, hn2, hn3⟩
        cases evalN_var_eq hn1 rfl; cases evalN_var_eq hn2 rfl; cases evalN_var_eq hn3 rfl
        have hm3lt : m3 < n := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1))
        unfold fn_instantiate_at_node at hnb; dsimp only at hnb
        rcases evalN_matchE_inv hnb with ⟨m4, hm4, ve, hve, hme⟩
        cases evalN_var_eq hve rfl
        have h0i : lookupProg prog "instantiate-at" = some fn_instantiate_at := rfl
        cases hme with
        | conHit _ _ _ _ _ _ _ vargs _ heq hlen hbv =>
          rcases vargs_1 hlen with ⟨vi, rfl⟩; subst heq
          rcases evalN_matchE_inv hbv with ⟨_, _, veq, hveq, hmeq⟩
          rcases evalN_prim_inv hveq with ⟨_, _, pvs, hpvs, hp⟩
          rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
          cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
          cases vi with
          | con _ _ => simp [evalPrim, typeError] at hp
          | closure _ _ _ => simp [evalPrim, typeError] at hp
          | int i =>
            simp [evalPrim] at hp; subst hp
            by_cases hio : i = off
            · subst hio
              simp only [beq_self_eq_true, boolVal, ↓reduceIte] at hmeq
              cases hmeq with
              | conHit _ _ _ _ _ _ _ _ _ _ _ hhit =>
                cases evalN_var_eq hhit rfl; exact DeclInstantiateAt.bvarEq i
              | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
            · have hbeq : (i == off) = false := beq_false_of_ne hio
              simp only [hbeq, boolVal, Bool.false_eq_true, ↓reduceIte] at hmeq
              cases hmeq with
              | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
              | conMiss _ _ _ _ _ _ _ _ _ hmeq2 =>
                cases hmeq2 with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hlt_m =>
                  rcases evalN_matchE_inv hlt_m with ⟨_, _, vlt, hvlt, hmlt⟩
                  rcases evalN_prim_inv hvlt with ⟨_, _, lvs, hlvs, hlp⟩
                  rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
                  cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl
                  simp [evalPrim] at hlp; subst hlp
                  cases hdec : decide (off < i) with
                  | true =>
                    have hgt : off < i := of_decide_eq_true hdec
                    rw [hdec] at hmlt
                    cases hmlt with
                    | conHit _ _ _ _ _ _ _ _ _ _ _ hsub =>
                      rcases evalN_con_inv hsub with ⟨_, _, svs, hsvs, hr⟩
                      rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩
                      rcases evalN_prim_inv hs1 with ⟨_, _, pvs2, hpvs2, hp2⟩
                      rcases evalListN_2_inv hpvs2 with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
                      cases evalN_var_eq ha1 rfl; cases evalN_int_eq ha2
                      simp [evalPrim] at hp2; subst hp2; subst hr
                      exact DeclInstantiateAt.bvarGt i off hgt
                    | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
                  | false =>
                    have hng : ¬ (off < i) := of_decide_eq_false hdec
                    have hlt : i < off := by omega
                    rw [hdec] at hmlt
                    cases hmlt with
                    | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp [boolVal] at heqf
                    | conMiss _ _ _ _ _ _ _ _ _ hmlt2 =>
                      cases hmlt2 with
                      | conHit _ _ _ _ _ _ _ _ _ _ _ hsame =>
                        cases evalN_var_eq hsame rfl; exact DeclInstantiateAt.bvarLt i off hlt
                      | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
                | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
        | conMiss _ _ _ _ _ _ _ _ hmiss1 hme2 =>
          cases hme2 with
          | conHit m5 _ _ _ _ _ _ vargs _ heq hlen hb =>
            rcases vargs_2 hlen with ⟨f, a, rfl⟩; subst heq
            have hbase : m5 < n := Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4 hm3lt))
            rcases evalN_con_inv hb with ⟨m6, hm6, cvs, hcvs, hr⟩
            rcases evalListN_2_inv hcvs with ⟨mf, ma, hmf, hma, f', a', rfl, hf', ha'⟩
            rcases evalN_global_inv hf' with ⟨mf1, hmf1, fvs, fd, hfvs, hfl, _, hfb⟩
            rw [h0i] at hfl; injection hfl with hfd; subst hfd
            rcases evalListN_3_inv hfvs with ⟨_, _, _, _, _, _, f1, f2, f3, rfl, hf1, hf2, hf3⟩
            cases evalN_var_eq hf1 rfl; cases evalN_var_eq hf2 rfl; cases evalN_var_eq hf3 rfl
            rcases evalN_global_inv ha' with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
            rw [h0i] at hal; injection hal with had; subst had
            rcases evalListN_3_inv havs with ⟨_, _, _, _, _, _, a1, a2, a3, rfl, ha1, ha2, ha3⟩
            cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl; cases evalN_var_eq ha3 rfl
            subst hr
            exact DeclInstantiateAt.app f a f' a' off
              (ih mf1 (Nat.lt_trans hmf1 (Nat.lt_trans hmf (Nat.lt_trans hm6 hbase))) hfb)
              (ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma (Nat.lt_trans hm6 hbase))) hab)
          | conMiss _ _ _ _ _ _ _ _ hmiss2 hme3 =>
            cases hme3 with
            | conHit m5 _ _ _ _ _ _ vargs _ heq hlen hb =>
              rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
              have hbase : m5 < n := Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4 hm3lt)))
              rcases evalN_con_inv hb with ⟨m6, hm6, cvs, hcvs, hr⟩
              rcases evalListN_2_inv hcvs with ⟨md, mb, hmd, hmb, d', b', rfl, hd', hb'⟩
              rcases evalN_global_inv hd' with ⟨md1, hmd1, dvs, dd, hdvs, hdl, _, hdb⟩
              rw [h0i] at hdl; injection hdl with hdd; subst hdd
              rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1, hd2, hd3⟩
              cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd2 rfl; cases evalN_var_eq hd3 rfl
              rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
              rw [h0i] at hbl; injection hbl with hbd; subst hbd
              rcases evalListN_3_inv hbvs with ⟨_, _, _, _, _, _, b1, b2, b3, rfl, hb1, hb2, hb3⟩
              cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl
              rcases evalN_prim_inv hb3 with ⟨_, _, pvs, hpvs, hp⟩
              rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
              cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2; simp [evalPrim] at hp; subst hp
              subst hr
              exact DeclInstantiateAt.lam d b d' b' off
                (ih md1 (Nat.lt_trans hmd1 (Nat.lt_trans hmd (Nat.lt_trans hm6 hbase))) hdb)
                (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm6 hbase))) hbb)
            | conMiss _ _ _ _ _ _ _ _ hmiss3 hme4 =>
              cases hme4 with
              | conHit m5 _ _ _ _ _ _ vargs _ heq hlen hb =>
                rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
                have hbase : m5 < n := Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4 hm3lt))))
                rcases evalN_con_inv hb with ⟨m6, hm6, cvs, hcvs, hr⟩
                rcases evalListN_2_inv hcvs with ⟨md, mb, hmd, hmb, d', b', rfl, hd', hb'⟩
                rcases evalN_global_inv hd' with ⟨md1, hmd1, dvs, dd, hdvs, hdl, _, hdb⟩
                rw [h0i] at hdl; injection hdl with hdd; subst hdd
                rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1, hd2, hd3⟩
                cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd2 rfl; cases evalN_var_eq hd3 rfl
                rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
                rw [h0i] at hbl; injection hbl with hbd; subst hbd
                rcases evalListN_3_inv hbvs with ⟨_, _, _, _, _, _, b1, b2, b3, rfl, hb1, hb2, hb3⟩
                cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl
                rcases evalN_prim_inv hb3 with ⟨_, _, pvs, hpvs, hp⟩
                rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2; simp [evalPrim] at hp; subst hp
                subst hr
                exact DeclInstantiateAt.pi d b d' b' off
                  (ih md1 (Nat.lt_trans hmd1 (Nat.lt_trans hmd (Nat.lt_trans hm6 hbase))) hdb)
                  (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm6 hbase))) hbb)
              | conMiss _ _ _ _ _ _ _ _ hmiss4 hme5 =>
                cases hme5 with
                | conHit m5 _ _ _ _ _ _ vargs _ heq hlen hb =>
                  rcases vargs_3 hlen with ⟨t, x, b, rfl⟩; subst heq
                  have hbase : m5 < n := Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4 hm3lt)))))
                  rcases evalN_con_inv hb with ⟨m6, hm6, cvs, hcvs, hr⟩
                  rcases evalListN_3_inv hcvs with ⟨mt, mx, mb, hmt, hmx, hmb, t', x', b', rfl, ht', hx', hb'⟩
                  rcases evalN_global_inv ht' with ⟨mt1, hmt1, tvs, td, htvs, htl, _, htb⟩
                  rw [h0i] at htl; injection htl with htd; subst htd
                  rcases evalListN_3_inv htvs with ⟨_, _, _, _, _, _, t1, t2, t3, rfl, ht1, ht2, ht3⟩
                  cases evalN_var_eq ht1 rfl; cases evalN_var_eq ht2 rfl; cases evalN_var_eq ht3 rfl
                  rcases evalN_global_inv hx' with ⟨mx1, hmx1, xvs, xd, hxvs, hxl, _, hxb⟩
                  rw [h0i] at hxl; injection hxl with hxd; subst hxd
                  rcases evalListN_3_inv hxvs with ⟨_, _, _, _, _, _, x1, x2, x3, rfl, hx1, hx2, hx3⟩
                  cases evalN_var_eq hx1 rfl; cases evalN_var_eq hx2 rfl; cases evalN_var_eq hx3 rfl
                  rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
                  rw [h0i] at hbl; injection hbl with hbd; subst hbd
                  rcases evalListN_3_inv hbvs with ⟨_, _, _, _, _, _, b1, b2, b3, rfl, hb1, hb2, hb3⟩
                  cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl
                  rcases evalN_prim_inv hb3 with ⟨_, _, pvs, hpvs, hp⟩
                  rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                  cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2; simp [evalPrim] at hp; subst hp
                  subst hr
                  exact DeclInstantiateAt.letE t x b t' x' b' off
                    (ih mt1 (Nat.lt_trans hmt1 (Nat.lt_trans hmt (Nat.lt_trans hm6 hbase))) htb)
                    (ih mx1 (Nat.lt_trans hmx1 (Nat.lt_trans hmx (Nat.lt_trans hm6 hbase))) hxb)
                    (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm6 hbase))) hbb)
                | conMiss _ _ _ _ _ _ _ _ hmiss5 hme6 =>
                  cases hme6 with
                  | conHit m5 _ _ _ _ _ _ vargs _ heq hlen hb =>
                    rcases vargs_3 hlen with ⟨sn, i, x, rfl⟩; subst heq
                    have hbase : m5 < n := Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4 hm3lt))))))
                    rcases evalN_con_inv hb with ⟨m6, hm6, cvs, hcvs, hr⟩
                    rcases evalListN_3_inv hcvs with ⟨_, _, mx, _, _, hmx, s1, i1, x', rfl, hs1, hi1, hx'⟩
                    cases evalN_var_eq hs1 rfl; cases evalN_var_eq hi1 rfl
                    rcases evalN_global_inv hx' with ⟨mx1, hmx1, xvs, xd, hxvs, hxl, _, hxb⟩
                    rw [h0i] at hxl; injection hxl with hxd; subst hxd
                    rcases evalListN_3_inv hxvs with ⟨_, _, _, _, _, _, x1, x2, x3, rfl, hx1, hx2, hx3⟩
                    cases evalN_var_eq hx1 rfl; cases evalN_var_eq hx2 rfl; cases evalN_var_eq hx3 rfl
                    subst hr
                    exact DeclInstantiateAt.proj sn i x x' off
                      (ih mx1 (Nat.lt_trans hmx1 (Nat.lt_trans hmx (Nat.lt_trans hm6 hbase))) hxb)
                  | conMiss _ _ _ _ _ _ _ _ hmiss6 hme7 =>
                    cases hme7 with
                    | default _ _ _ _ _ _ hsame =>
                      cases evalN_var_eq hsame rfl
                      exact DeclInstantiateAt.other e off
                        (fun i h => hmiss1 [i] h rfl)
                        (fun f a h => hmiss2 [f, a] h rfl)
                        (fun d b h => hmiss3 [d, b] h rfl)
                        (fun d b h => hmiss4 [d, b] h rfl)
                        (fun t x b h => hmiss5 [t, x, b] h rfl)
                        (fun sn i x h => hmiss6 [sn, i, x] h rfl)
      | conMiss _ _ _ _ _ _ _ _ _ hmb3 => cases hmb3

theorem eval_instantiate_to_decl {body v r : Val}
    (h : Eval prog [("body", body), ("v", v)] fn_instantiate.body (Result.val r)) :
    DeclInstantiate body v r := by
  unfold fn_instantiate at h; dsimp only at h
  rcases eval_global_inv h with ⟨vs, d, hvs, hl, _, hb⟩
  have h0 : lookupProg prog "instantiate-at" = some fn_instantiate_at := rfl
  rw [h0] at hl; injection hl with hd; subst hd
  rcases evalList_3_inv hvs with ⟨v1, v2, v3, rfl, h1, h2, h3⟩
  cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl; cases eval_int_eq h3
  exact eval_instantiate_at_to_decl hb

theorem eval_open_body_to_decl {body r : Val} {k : Int}
    (h : Eval prog [("body", body), ("k", Val.int k)] fn_open_body.body (Result.val r)) :
    DeclOpenBody body k r := by
  unfold fn_open_body at h; dsimp only at h
  rcases eval_global_inv h with ⟨vs, d, hvs, hl, _, hb⟩
  have h0 : lookupProg prog "instantiate" = some fn_instantiate := rfl
  rw [h0] at hl; injection hl with hd; subst hd
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases eval_var_eq h1 rfl
  rcases eval_con_inv h2 with ⟨fvs, hfvs, hf2⟩
  rcases evalList_1_inv hfvs with ⟨fk, rfl, hfk⟩
  cases eval_var_eq hfk rfl; subst hf2
  exact eval_instantiate_to_decl hb

private theorem evalN_or_false_inv {n : Nat} {env : Env} {ea eb : Expr}
    (h : EvalN prog n env
      (Expr.matchE ea [Clause.con "True" [] (Expr.con "True" []), Clause.con "False" [] eb])
      (Result.val (Val.con "False" []))) :
    ∃ m1 m2 : Nat, m1 < n ∧ m2 < n ∧
      EvalN prog m1 env ea (Result.val (Val.con "False" [])) ∧
      EvalN prog m2 env eb (Result.val (Val.con "False" [])) := by
  rcases evalN_matchE_inv h with ⟨m1, hm1, va, hva, hma⟩
  cases hma with
  | conHit _ _ _ _ _ _ _ _ _ _ _ ht =>
    rcases evalN_con_inv ht with ⟨_, _, _, _, hr⟩; simp at hr
  | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
    cases hma2 with
    | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_0 hlen] at heq; subst heq
      exact ⟨m2 + 1 + 1, m2, hm1, Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1), hva, hb⟩
    | conMiss _ _ _ _ _ _ _ _ _ hma3 => cases hma3

private theorem evalN_has_fvar_false_to_decl {n : Nat} {e : Val}
    (hn : EvalN prog n [("e", e)] fn_has_fvar_p.body (Result.val (Val.con "False" []))) :
    ∀ k off : Int, DeclAbstractAt k e off e := by
  induction n using Nat.strongRecOn generalizing e with
  | ind n ih =>
    unfold fn_has_fvar_p at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, ve, hve, hme⟩
    cases evalN_var_eq hve rfl
    have h0f : lookupProg prog "has-fvar?" = some fn_has_fvar_p := rfl
    cases hme with
    | conHit _ _ _ _ _ _ _ _ _ _ _ ht =>
      rcases evalN_con_inv ht with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ hmiss1 hme2 =>
      cases hme2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2 hlen with ⟨f, a, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_or_false_inv hb with ⟨mf, ma, hmf, hma, hf, ha⟩
        rcases evalN_global_inv hf with ⟨mf1, hmf1, fvs, fd, hfvs, hfl, _, hfb⟩
        rw [h0f] at hfl; injection hfl with hfd; subst hfd
        rcases evalListN_1_inv hfvs with ⟨_, _, f1, rfl, hf1⟩; cases evalN_var_eq hf1 rfl
        rcases evalN_global_inv ha with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
        rw [h0f] at hal; injection hal with had; subst had
        rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
        exact fun k off => DeclAbstractAt.app f a f a off
          (ih mf1 (Nat.lt_trans hmf1 (Nat.lt_trans hmf hbase)) hfb k off)
          (ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma hbase)) hab k off)
      | conMiss _ _ _ _ _ _ _ _ hmiss2 hme3 =>
        cases hme3 with
        | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
          have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))
          rcases evalN_or_false_inv hb with ⟨md, mb, hmd, hmb, hd, hb'⟩
          rcases evalN_global_inv hd with ⟨md1, hmd1, dvs, dd, hdvs, hdl, _, hdb⟩
          rw [h0f] at hdl; injection hdl with hdd; subst hdd
          rcases evalListN_1_inv hdvs with ⟨_, _, d1, rfl, hd1⟩; cases evalN_var_eq hd1 rfl
          rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
          rw [h0f] at hbl; injection hbl with hbd; subst hbd
          rcases evalListN_1_inv hbvs with ⟨_, _, b1, rfl, hb1⟩; cases evalN_var_eq hb1 rfl
          exact fun k off => DeclAbstractAt.lam d b d b off
            (ih md1 (Nat.lt_trans hmd1 (Nat.lt_trans hmd hbase)) hdb k off)
            (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb hbase)) hbb k (off + 1))
        | conMiss _ _ _ _ _ _ _ _ hmiss3 hme4 =>
          cases hme4 with
          | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
            rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
            have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))
            rcases evalN_or_false_inv hb with ⟨md, mb, hmd, hmb, hd, hb'⟩
            rcases evalN_global_inv hd with ⟨md1, hmd1, dvs, dd, hdvs, hdl, _, hdb⟩
            rw [h0f] at hdl; injection hdl with hdd; subst hdd
            rcases evalListN_1_inv hdvs with ⟨_, _, d1, rfl, hd1⟩; cases evalN_var_eq hd1 rfl
            rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
            rw [h0f] at hbl; injection hbl with hbd; subst hbd
            rcases evalListN_1_inv hbvs with ⟨_, _, b1, rfl, hb1⟩; cases evalN_var_eq hb1 rfl
            exact fun k off => DeclAbstractAt.pi d b d b off
              (ih md1 (Nat.lt_trans hmd1 (Nat.lt_trans hmd hbase)) hdb k off)
              (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb hbase)) hbb k (off + 1))
          | conMiss _ _ _ _ _ _ _ _ hmiss4 hme5 =>
            cases hme5 with
            | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
              rcases vargs_3 hlen with ⟨t, v, b, rfl⟩; subst heq
              have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))))
              rcases evalN_or_false_inv hb with ⟨mt, mvb, hmt, hmvb, ht, hvb⟩
              rcases evalN_or_false_inv hvb with ⟨mv, mb, hmv, hmb, hv, hb'⟩
              rcases evalN_global_inv ht with ⟨mt1, hmt1, tvs, td, htvs, htl, _, htb⟩
              rw [h0f] at htl; injection htl with htd; subst htd
              rcases evalListN_1_inv htvs with ⟨_, _, t1, rfl, ht1⟩; cases evalN_var_eq ht1 rfl
              rcases evalN_global_inv hv with ⟨mv1, hmv1, vvs, vd, hvvs, hvl, _, hvb'⟩
              rw [h0f] at hvl; injection hvl with hvd; subst hvd
              rcases evalListN_1_inv hvvs with ⟨_, _, v1, rfl, hv1⟩; cases evalN_var_eq hv1 rfl
              rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
              rw [h0f] at hbl; injection hbl with hbd; subst hbd
              rcases evalListN_1_inv hbvs with ⟨_, _, b1, rfl, hb1⟩; cases evalN_var_eq hb1 rfl
              exact fun k off => DeclAbstractAt.letE t v b t v b off
                (ih mt1 (Nat.lt_trans hmt1 (Nat.lt_trans hmt hbase)) htb k off)
                (ih mv1 (Nat.lt_trans hmv1 (Nat.lt_trans hmv (Nat.lt_trans hmvb hbase))) hvb' k off)
                (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hmvb hbase))) hbb k (off + 1))
            | conMiss _ _ _ _ _ _ _ _ hmiss5 hme6 =>
              cases hme6 with
              | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
                rcases vargs_3 hlen with ⟨sn, i, x, rfl⟩; subst heq
                rcases evalN_global_inv hb with ⟨mx1, hmx1, xvs, xd, hxvs, hxl, _, hxb⟩
                rw [h0f] at hxl; injection hxl with hxd; subst hxd
                rcases evalListN_1_inv hxvs with ⟨_, _, x1, rfl, hx1⟩; cases evalN_var_eq hx1 rfl
                have hlt : mx1 < n := Nat.lt_trans hmx1 (Nat.lt_trans (Nat.lt_succ_self m2)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans (Nat.lt_succ_self _) hm1))))))
                exact fun k off => DeclAbstractAt.proj sn i x x off (ih mx1 hlt hxb k off)
              | conMiss _ _ _ _ _ _ _ _ hmiss6 hme7 =>
                cases hme7 with
                | default _ _ _ _ _ _ _ =>
                  exact fun k off => DeclAbstractAt.other e off
                    (fun j h => hmiss1 [j] h rfl)
                    (fun f a h => hmiss2 [f, a] h rfl)
                    (fun d b h => hmiss3 [d, b] h rfl)
                    (fun d b h => hmiss4 [d, b] h rfl)
                    (fun t x b h => hmiss5 [t, x, b] h rfl)
                    (fun sn i x h => hmiss6 [sn, i, x] h rfl)

theorem eval_abstract_at_to_decl {e r : Val} {k off : Int}
    (h : Eval prog [("e", e), ("k", Val.int k), ("off", Val.int off)] fn_abstract_at.body (Result.val r)) :
    DeclAbstractAt k e off r := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing e off r with
  | ind n ih =>
    unfold fn_abstract_at at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m0, hm0, vhf, hvhf, hmhf⟩
    cases hmhf with
    | conMiss _ _ _ _ _ _ _ _ _ hmhf2 =>
      cases hmhf2 with
      | conHit _ _ _ _ _ _ _ vargs _ heq hlen hsame =>
        rw [vargs_0 hlen] at heq; subst heq
        cases evalN_var_eq hsame rfl
        rcases evalN_global_inv hvhf with ⟨_, _, fvs, fd, hfvs, hfl, _, hfb⟩
        have h0f : lookupProg prog "has-fvar?" = some fn_has_fvar_p := rfl
        rw [h0f] at hfl; injection hfl with hfd; subst hfd
        rcases evalListN_1_inv hfvs with ⟨_, _, f1, rfl, hf1⟩; cases evalN_var_eq hf1 rfl
        exact evalN_has_fvar_false_to_decl hfb k off
      | conMiss _ _ _ _ _ _ _ _ _ hmhf3 => cases hmhf3
    | conHit m0' _ _ _ _ _ _ vargs _ heq hlen hcall =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases evalN_global_inv hcall with ⟨m0'', hm0'', nvs, nd, hnvs, hnl, _, hnb⟩
      have h0n : lookupProg prog "abstract-at-node" = some fn_abstract_at_node := rfl
      rw [h0n] at hnl; injection hnl with hnd; subst hnd
      rcases evalListN_3_inv hnvs with ⟨_, _, _, _, _, _, n1, n2, n3, rfl, hn1, hn2, hn3⟩
      cases evalN_var_eq hn1 rfl; cases evalN_var_eq hn2 rfl; cases evalN_var_eq hn3 rfl
      have hm0lt : m0'' < n := Nat.lt_trans hm0'' (Nat.lt_trans (Nat.lt_succ_self m0') hm0)
      unfold fn_abstract_at_node at hnb; dsimp only at hnb
      rcases evalN_matchE_inv hnb with ⟨m1, hm1', ve, hve, hme⟩
      have hm1 : m1 < n := Nat.lt_trans hm1' hm0lt
      cases evalN_var_eq hve rfl
      have h0a : lookupProg prog "abstract-at" = some fn_abstract_at := rfl
      cases hme with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hfv =>
      rcases vargs_1 hlen with ⟨vj, rfl⟩; subst heq
      rcases evalN_matchE_inv hfv with ⟨_, _, veq, hveq, hmeq⟩
      rcases evalN_prim_inv hveq with ⟨_, _, pvs, hpvs, hp⟩
      rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
      cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
      cases vj with
      | con _ _ => simp [evalPrim, typeError] at hp
      | closure _ _ _ => simp [evalPrim, typeError] at hp
      | int j =>
        simp [evalPrim] at hp; subst hp
        by_cases hjk : j = k
        · subst hjk
          simp only [beq_self_eq_true, boolVal, ↓reduceIte] at hmeq
          cases hmeq with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hhit =>
            rcases evalN_con_inv hhit with ⟨_, _, bvs, hbvs, hr⟩
            rcases evalListN_1_inv hbvs with ⟨_, _, b1, rfl, hb1⟩
            cases evalN_var_eq hb1 rfl; subst hr
            exact DeclAbstractAt.fvarEq off
          | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
        · have hbeq : (j == k) = false := beq_false_of_ne hjk
          simp only [hbeq, boolVal, Bool.false_eq_true, ↓reduceIte] at hmeq
          cases hmeq with
          | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
          | conMiss _ _ _ _ _ _ _ _ _ hmeq2 =>
            cases hmeq2 with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hsame =>
              cases evalN_var_eq hsame rfl; exact DeclAbstractAt.fvarNe j off hjk
            | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
    | conMiss _ _ _ _ _ _ _ _ hmiss1 hme2 =>
      cases hme2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2 hlen with ⟨f, a, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
        rcases evalListN_2_inv hcvs with ⟨mf, ma, hmf, hma, f', a', rfl, hf', ha'⟩
        rcases evalN_global_inv hf' with ⟨mf1, hmf1, fvs, fd, hfvs, hfl, _, hfb⟩
        rw [h0a] at hfl; injection hfl with hfd; subst hfd
        rcases evalListN_3_inv hfvs with ⟨_, _, _, _, _, _, f1, f2, f3, rfl, hf1, hf2, hf3⟩
        cases evalN_var_eq hf1 rfl; cases evalN_var_eq hf2 rfl; cases evalN_var_eq hf3 rfl
        rcases evalN_global_inv ha' with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
        rw [h0a] at hal; injection hal with had; subst had
        rcases evalListN_3_inv havs with ⟨_, _, _, _, _, _, a1, a2, a3, rfl, ha1, ha2, ha3⟩
        cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl; cases evalN_var_eq ha3 rfl
        subst hr
        exact DeclAbstractAt.app f a f' a' off
          (ih mf1 (Nat.lt_trans hmf1 (Nat.lt_trans hmf (Nat.lt_trans hm3 hbase))) hfb)
          (ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma (Nat.lt_trans hm3 hbase))) hab)
      | conMiss _ _ _ _ _ _ _ _ hmiss2 hme3 =>
        cases hme3 with
        | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
          have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))
          rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
          rcases evalListN_2_inv hcvs with ⟨md, mb, hmd, hmb, d', b', rfl, hd', hb'⟩
          rcases evalN_global_inv hd' with ⟨md1, hmd1, dvs, dd, hdvs, hdl, _, hdb⟩
          rw [h0a] at hdl; injection hdl with hdd; subst hdd
          rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1, hd2, hd3⟩
          cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd2 rfl; cases evalN_var_eq hd3 rfl
          rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
          rw [h0a] at hbl; injection hbl with hbd; subst hbd
          rcases evalListN_3_inv hbvs with ⟨_, _, _, _, _, _, b1, b2, b3, rfl, hb1, hb2, hb3⟩
          cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl
          rcases evalN_prim_inv hb3 with ⟨_, _, pvs, hpvs, hp⟩
          rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
          cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2; simp [evalPrim] at hp; subst hp
          subst hr
          exact DeclAbstractAt.lam d b d' b' off
            (ih md1 (Nat.lt_trans hmd1 (Nat.lt_trans hmd (Nat.lt_trans hm3 hbase))) hdb)
            (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm3 hbase))) hbb)
        | conMiss _ _ _ _ _ _ _ _ hmiss3 hme4 =>
          cases hme4 with
          | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
            rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
            have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))
            rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
            rcases evalListN_2_inv hcvs with ⟨md, mb, hmd, hmb, d', b', rfl, hd', hb'⟩
            rcases evalN_global_inv hd' with ⟨md1, hmd1, dvs, dd, hdvs, hdl, _, hdb⟩
            rw [h0a] at hdl; injection hdl with hdd; subst hdd
            rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1, hd2, hd3⟩
            cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd2 rfl; cases evalN_var_eq hd3 rfl
            rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
            rw [h0a] at hbl; injection hbl with hbd; subst hbd
            rcases evalListN_3_inv hbvs with ⟨_, _, _, _, _, _, b1, b2, b3, rfl, hb1, hb2, hb3⟩
            cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl
            rcases evalN_prim_inv hb3 with ⟨_, _, pvs, hpvs, hp⟩
            rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
            cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2; simp [evalPrim] at hp; subst hp
            subst hr
            exact DeclAbstractAt.pi d b d' b' off
              (ih md1 (Nat.lt_trans hmd1 (Nat.lt_trans hmd (Nat.lt_trans hm3 hbase))) hdb)
              (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm3 hbase))) hbb)
          | conMiss _ _ _ _ _ _ _ _ hmiss4 hme5 =>
            cases hme5 with
            | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
              rcases vargs_3 hlen with ⟨t, x, b, rfl⟩; subst heq
              have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))))
              rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
              rcases evalListN_3_inv hcvs with ⟨mt, mx, mb, hmt, hmx, hmb, t', x', b', rfl, ht', hx', hb'⟩
              rcases evalN_global_inv ht' with ⟨mt1, hmt1, tvs, td, htvs, htl, _, htb⟩
              rw [h0a] at htl; injection htl with htd; subst htd
              rcases evalListN_3_inv htvs with ⟨_, _, _, _, _, _, t1, t2, t3, rfl, ht1, ht2, ht3⟩
              cases evalN_var_eq ht1 rfl; cases evalN_var_eq ht2 rfl; cases evalN_var_eq ht3 rfl
              rcases evalN_global_inv hx' with ⟨mx1, hmx1, xvs, xd, hxvs, hxl, _, hxb⟩
              rw [h0a] at hxl; injection hxl with hxd; subst hxd
              rcases evalListN_3_inv hxvs with ⟨_, _, _, _, _, _, x1, x2, x3, rfl, hx1, hx2, hx3⟩
              cases evalN_var_eq hx1 rfl; cases evalN_var_eq hx2 rfl; cases evalN_var_eq hx3 rfl
              rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
              rw [h0a] at hbl; injection hbl with hbd; subst hbd
              rcases evalListN_3_inv hbvs with ⟨_, _, _, _, _, _, b1, b2, b3, rfl, hb1, hb2, hb3⟩
              cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl
              rcases evalN_prim_inv hb3 with ⟨_, _, pvs, hpvs, hp⟩
              rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
              cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2; simp [evalPrim] at hp; subst hp
              subst hr
              exact DeclAbstractAt.letE t x b t' x' b' off
                (ih mt1 (Nat.lt_trans hmt1 (Nat.lt_trans hmt (Nat.lt_trans hm3 hbase))) htb)
                (ih mx1 (Nat.lt_trans hmx1 (Nat.lt_trans hmx (Nat.lt_trans hm3 hbase))) hxb)
                (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm3 hbase))) hbb)
            | conMiss _ _ _ _ _ _ _ _ hmiss5 hme6 =>
              cases hme6 with
              | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
                rcases vargs_3 hlen with ⟨sn, i, x, rfl⟩; subst heq
                have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))))
                rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
                rcases evalListN_3_inv hcvs with ⟨_, _, mx, _, _, hmx, s1, i1, x', rfl, hs1, hi1, hx'⟩
                cases evalN_var_eq hs1 rfl; cases evalN_var_eq hi1 rfl
                rcases evalN_global_inv hx' with ⟨mx1, hmx1, xvs, xd, hxvs, hxl, _, hxb⟩
                rw [h0a] at hxl; injection hxl with hxd; subst hxd
                rcases evalListN_3_inv hxvs with ⟨_, _, _, _, _, _, x1, x2, x3, rfl, hx1, hx2, hx3⟩
                cases evalN_var_eq hx1 rfl; cases evalN_var_eq hx2 rfl; cases evalN_var_eq hx3 rfl
                subst hr
                exact DeclAbstractAt.proj sn i x x' off
                  (ih mx1 (Nat.lt_trans hmx1 (Nat.lt_trans hmx (Nat.lt_trans hm3 hbase))) hxb)
              | conMiss _ _ _ _ _ _ _ _ hmiss6 hme7 =>
                cases hme7 with
                | default _ _ _ _ _ _ hsame =>
                  cases evalN_var_eq hsame rfl
                  exact DeclAbstractAt.other e off
                    (fun j h => hmiss1 [j] h rfl)
                    (fun f a h => hmiss2 [f, a] h rfl)
                    (fun d b h => hmiss3 [d, b] h rfl)
                    (fun d b h => hmiss4 [d, b] h rfl)
                    (fun t x b h => hmiss5 [t, x, b] h rfl)
                    (fun sn i x h => hmiss6 [sn, i, x] h rfl)

theorem eval_abstract_to_decl {e r : Val} {k : Int}
    (h : Eval prog [("e", e), ("k", Val.int k)] fn_abstract.body (Result.val r)) :
    DeclAbstract e k r := by
  unfold fn_abstract at h; dsimp only at h
  rcases eval_global_inv h with ⟨vs, d, hvs, hl, _, hb⟩
  have h0 : lookupProg prog "abstract-at" = some fn_abstract_at := rfl
  rw [h0] at hl; injection hl with hd; subst hd
  rcases evalList_3_inv hvs with ⟨v1, v2, v3, rfl, h1, h2, h3⟩
  cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl; cases eval_int_eq h3
  exact eval_abstract_at_to_decl hb

/-! ### 2b. Universe Level Bridges -/

def mlevelToDecl : O_LVL_2.MLevel → DeclLevel
  | .zero     => .zero
  | .succ a   => .succ (mlevelToDecl a)
  | .max a b  => .max (mlevelToDecl a) (mlevelToDecl b)
  | .imax a b => .imax (mlevelToDecl a) (mlevelToDecl b)
  | .param n  => .param n

theorem encodeDeclLevel_mlevelToDecl (l : O_LVL_2.MLevel) :
    encodeDeclLevel (mlevelToDecl l) = O_LVL_2.encodeLevel l := by
  induction l with
  | zero => rfl
  | succ a iha => simp [mlevelToDecl, encodeDeclLevel, O_LVL_2.encodeLevel, iha]
  | max a b iha ihb => simp [mlevelToDecl, encodeDeclLevel, O_LVL_2.encodeLevel, iha, ihb]
  | imax a b iha ihb => simp [mlevelToDecl, encodeDeclLevel, O_LVL_2.encodeLevel, iha, ihb]
  | param n => rfl

theorem eval_mlevelToDecl (V : Val → Nat) (l : O_LVL_2.MLevel) :
    (mlevelToDecl l).eval V = l.eval V := by
  induction l with
  | zero => rfl
  | succ a iha => simp [mlevelToDecl, DeclLevel.eval, O_LVL_2.MLevel.eval, iha]
  | max a b iha ihb => simp [mlevelToDecl, DeclLevel.eval, O_LVL_2.MLevel.eval, iha, ihb]
  | imax a b iha ihb => simp [mlevelToDecl, DeclLevel.eval, O_LVL_2.MLevel.eval, iha, ihb]
  | param n => rfl

private theorem eval_imax_rhs_params_is_mlevel {l acc r : Val}
    (h : Eval prog [("l", l), ("acc", acc)] fn_imax_rhs_params.body (Result.val r)) :
    ∃ ml : O_LVL_2.MLevel, l = O_LVL_2.encodeLevel ml := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing l acc r with
  | ind n ih =>
    unfold fn_imax_rhs_params at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vl, hvl, hml⟩
    cases evalN_var_eq hvl rfl
    have h0 : lookupProg prog "imax-rhs-params" = some fn_imax_rhs_params := rfl
    cases hml with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_0 hlen] at heq; subst heq
      exact ⟨.zero, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ _ hml2 =>
      cases hml2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_1 hlen with ⟨a, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_global_inv hb with ⟨m3, hm3, vs, d, hvs, hl, _, hbody⟩
        rw [h0] at hl; injection hl with hd; subst hd
        rcases evalListN_2_inv hvs with ⟨_, _, _, _, v1, v2, rfl, h1, h2⟩
        cases evalN_var_eq h1 rfl; cases evalN_var_eq h2 rfl
        rcases ih m3 (Nat.lt_trans hm3 hbase) hbody with ⟨ma, rfl⟩
        exact ⟨.succ ma, rfl⟩
      | conMiss _ _ _ _ _ _ _ _ _ hml3 =>
        cases hml3 with
        | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_2 hlen with ⟨a, b, rfl⟩; subst heq
          have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))
          rcases evalN_global_inv hb with ⟨m3, hm3, vs, d, hvs, hl, _, hbody⟩
          rw [h0] at hl; injection hl with hd; subst hd
          rcases evalListN_2_inv hvs with ⟨_, ma, _, hma, v1, v2, rfl, h1, h2⟩
          cases evalN_var_eq h1 rfl
          rcases evalN_global_inv h2 with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
          rw [h0] at hal; injection hal with had; subst had
          rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
          cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl
          rcases ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma (Nat.lt_trans hm3 hbase))) hab with ⟨ma', rfl⟩
          rcases ih m3 (Nat.lt_trans hm3 hbase) hbody with ⟨mb', rfl⟩
          exact ⟨.max ma' mb', rfl⟩
        | conMiss _ _ _ _ _ _ _ _ _ hml4 =>
          cases hml4 with
          | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
            rcases vargs_2 hlen with ⟨a, b, rfl⟩; subst heq
            have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))
            rcases evalN_global_inv hb with ⟨m3, hm3, vs, d, hvs, hl, _, hbody⟩
            rw [h0] at hl; injection hl with hd; subst hd
            rcases evalListN_2_inv hvs with ⟨_, mb, _, hmb, v1, v2, rfl, h1, h2⟩
            cases evalN_var_eq h1 rfl
            rcases evalN_global_inv h2 with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
            rw [h0] at hbl; injection hbl with hbd; subst hbd
            rcases evalListN_2_inv hbvs with ⟨_, _, _, _, b1, b2, rfl, hb1, _⟩
            cases evalN_var_eq hb1 rfl
            rcases ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm3 hbase))) hbb with ⟨mb', rfl⟩
            rcases ih m3 (Nat.lt_trans hm3 hbase) hbody with ⟨ma', rfl⟩
            exact ⟨.imax ma' mb', rfl⟩
          | conMiss _ _ _ _ _ _ _ _ _ hml5 =>
            cases hml5 with
            | conHit _ _ _ _ _ _ _ vargs _ heq hlen _ =>
              rcases vargs_1 hlen with ⟨pn, rfl⟩; subst heq
              exact ⟨.param pn, rfl⟩
            | conMiss _ _ _ _ _ _ _ _ _ hml6 => cases hml6

private theorem eval_level_leq_is_mlevel {a b r : Val}
    (h : Eval prog [("a", a), ("b", b)] fn_level_lt_eq.body (Result.val r)) :
    (∃ al : O_LVL_2.MLevel, a = O_LVL_2.encodeLevel al) ∧
    (∃ bl : O_LVL_2.MLevel, b = O_LVL_2.encodeLevel bl) := by
  unfold fn_level_lt_eq at h; dsimp only at h
  rcases eval_letE_inv h with ⟨ps, hps, _⟩
  rcases eval_global_inv hps with ⟨vs, d, hvs, hl, _, hbody⟩
  have h0 : lookupProg prog "imax-rhs-params" = some fn_imax_rhs_params := rfl
  rw [h0] at hl; injection hl with hd; subst hd
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases eval_var_eq h1 rfl
  rcases eval_global_inv h2 with ⟨avs, ad, havs, hal, _, hab⟩
  rw [h0] at hal; injection hal with had; subst had
  rcases evalList_2_inv havs with ⟨a1, a2, rfl, ha1, _⟩
  cases eval_var_eq ha1 rfl
  exact ⟨eval_imax_rhs_params_is_mlevel hab, eval_imax_rhs_params_is_mlevel hbody⟩

theorem eval_level_equiv_to_decl {a b : Val}
    (h : Eval prog [("a", a), ("b", b)] fn_level_equiv.body (Result.val (Val.con "True" []))) :
    DeclLevelEquiv a b := by
  have h_orig := h
  unfold fn_level_equiv at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨veq, hveq, hmeq⟩
  rcases eval_prim_inv hveq with ⟨pvs, hpvs, hp⟩
  rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
  cases eval_var_eq hp1 rfl; cases eval_var_eq hp2 rfl
  simp [evalPrim] at hp
  cases hval : valEq a b with
  | none => simp [hval, typeError] at hp
  | some eq =>
    simp [hval] at hp; subst hp
    cases eq with
    | true =>
      exact Or.inl (O_LVL_1.valEq_eq_some_true a b hval)
    | false =>
      simp [boolVal] at hmeq
      cases hmeq with
      | conHit _ _ _ _ _ _ _ _ heq _ _ => simp at heq
      | conMiss _ _ _ _ _ _ _ _ hmeq2 =>
        cases hmeq2 with
        | conHit _ _ _ _ _ _ _ _ _ _ hand =>
          rcases eval_matchE_inv hand with ⟨v1, hv1, hm1⟩
          rcases eval_global_inv hv1 with ⟨vs1, d1, hvs1, hl1, _, hb1⟩
          have h0 : lookupProg prog "level<=" = some fn_level_lt_eq := rfl
          rw [h0] at hl1; injection hl1 with hd1; subst hd1
          rcases evalList_2_inv hvs1 with ⟨u1, u2, rfl, hu1, hu2⟩
          cases eval_var_eq hu1 rfl; cases eval_var_eq hu2 rfl
          rcases eval_level_leq_is_mlevel hb1 with ⟨⟨al, ha⟩, ⟨bl, hb⟩⟩
          subst ha; subst hb
          refine Or.inr ⟨mlevelToDecl al, mlevelToDecl bl,
            (encodeDeclLevel_mlevelToDecl al).symm,
            (encodeDeclLevel_mlevelToDecl bl).symm, ?_⟩
          intro V
          rw [eval_mlevelToDecl, eval_mlevelToDecl]
          exact O_END_TO_END.level_equiv_sound_model al bl h_orig V
        | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)

theorem eval_levels_equiv_to_decl {ls1 ls2 : Val}
    (h : Eval prog [("ls1", ls1), ("ls2", ls2)] fn_levels_equiv_p.body (Result.val (Val.con "True" []))) :
    DeclLevelsEquiv ls1 ls2 := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing ls1 ls2 with
  | ind n ih =>
    unfold fn_levels_equiv_p at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, v1, hv1, hm⟩
    cases evalN_var_eq hv1 rfl
    cases hm with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases evalN_matchE_inv hb with ⟨_, _, v2, hv2, hm2⟩
      cases evalN_var_eq hv2 rfl
      cases hm2 with
      | conHit _ _ _ _ _ _ _ vargs2 _ heq2 hlen2 _ =>
        rw [vargs_0 hlen2] at heq2; subst heq2
        exact DeclLevelsEquiv.nil
      | conMiss _ _ _ _ _ _ _ _ _ hm2' =>
        cases hm2' with
        | default _ _ _ _ _ _ hf =>
          rcases evalN_con_inv hf with ⟨_, _, _, _, hcon⟩; simp at hcon
    | conMiss _ _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2 hlen with ⟨l, rest, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_matchE_inv hb with ⟨m3, hm3, v2, hv2, hm3m⟩
        cases evalN_var_eq hv2 rfl
        cases hm3m with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hf =>
          rcases evalN_con_inv hf with ⟨_, _, _, _, hcon⟩; simp at hcon
        | conMiss _ _ _ _ _ _ _ _ _ hm4 =>
          cases hm4 with
          | conHit m4 _ _ _ _ _ _ vargs2 _ heq2 hlen2 hand =>
            rcases vargs_2 hlen2 with ⟨m, more, rfl⟩; subst heq2
            have hbase2 : m4 < n := Nat.lt_trans (Nat.lt_succ_self m4)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hbase))
            rcases evalN_bool_match_inv hand with ⟨_, mb, _, hmb, ⟨h1, h2⟩ | ⟨_, hf⟩⟩
            · rcases evalN_global_inv h1 with ⟨_, _, vs1, d1, hvs1, hl1, _, hb1⟩
              have h0e : lookupProg prog "level-equiv" = some fn_level_equiv := rfl
              rw [h0e] at hl1; injection hl1 with hd1; subst hd1
              rcases evalListN_2_inv hvs1 with ⟨_, _, _, _, u1, u2, rfl, hu1, hu2⟩
              cases evalN_var_eq hu1 rfl; cases evalN_var_eq hu2 rfl
              rcases evalN_global_inv h2 with ⟨mb1, hmb1, vs2, d2, hvs2, hl2, _, hb2⟩
              have h0l : lookupProg prog "levels-equiv?" = some fn_levels_equiv_p := rfl
              rw [h0l] at hl2; injection hl2 with hd2; subst hd2
              rcases evalListN_2_inv hvs2 with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
              cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
              exact DeclLevelsEquiv.cons l rest m more
                (eval_level_equiv_to_decl (evalN_to_eval hb1))
                (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb hbase2)) hb2)
            · simp at hf
          | conMiss _ _ _ _ _ _ _ _ _ hm5 => cases hm5
      | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3

private theorem eval_all_member_to_decl {us xs : Val} {cenv : Env}
    (hus : lookupEnv cenv "us" = some us)
    (h : Eval prog
      [("p", Val.closure ["p"] (Expr.global "member?" [Expr.var "p", Expr.var "us"]) cenv), ("xs", xs)]
      fn_all_p.body (Result.val (Val.con "True" []))) :
    ∀ x, DeclMember x xs → DeclMember x us := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    unfold fn_all_p at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vxs, hvxs, hm⟩
    cases evalN_var_eq hvxs rfl
    cases hm with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_0 hlen] at heq; subst heq
      intro x hmem; generalize hv : Val.con "Nil" [] = v at hmem; cases hmem <;> simp at hv
    | conMiss _ _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hand =>
        rcases vargs_2 hlen with ⟨x0, rest, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_bool_match_inv hand with ⟨_, mb, _, hmb, ⟨hcall, hrec⟩ | ⟨_, hf⟩⟩
        · cases hcall with
          | call _ _ _ _ _ _ _ _ _ hfcall hargs _ hbody =>
            cases evalN_var_eq hfcall rfl
            rcases evalListN_1_inv hargs with ⟨_, _, a1, rfl, ha1⟩
            cases evalN_var_eq ha1 rfl
            rcases evalN_global_inv hbody with ⟨_, _, mvs, md, hmvs, hml, _, hmb'⟩
            have h0m : lookupProg prog "member?" = some fn_member_p := rfl
            rw [h0m] at hml; injection hml with hmd; subst hmd
            rcases evalListN_2_inv hmvs with ⟨_, _, _, _, m1, m2', rfl, hm1', hm2'⟩
            cases evalN_var_eq hm1' rfl
            cases hm2' with
            | var _ _ _ _ hlus =>
              simp [lookupEnv, hus] at hlus; subst hlus
              have hx0 : DeclMember x0 us := eval_member_to_decl (evalN_to_eval hmb')
              rcases evalN_global_inv hrec with ⟨mb1, hmb1, rvs, rd, hrvs, hrl, _, hrb⟩
              have h0a : lookupProg prog "all?" = some fn_all_p := rfl
              rw [h0a] at hrl; injection hrl with hrd; subst hrd
              rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
              cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
              have hrest := ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb hbase)) hrb
              intro x hmem
              cases hmem with
              | head => exact hx0
              | tail _ _ hmem' => exact hrest x hmem'
        · simp at hf
      | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3

private theorem eval_adjoin_mem {x xs r : Val}
    (h : Eval prog [("x", x), ("xs", xs)] fn_adjoin.body (Result.val r)) :
    DeclMember x r ∧ (∀ y, DeclMember y xs → DeclMember y r) := by
  unfold fn_adjoin at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vm, hvm, hm⟩
  rcases eval_global_inv hvm with ⟨mvs, md, hmvs, hml, _, hmb⟩
  have h0m : lookupProg prog "member?" = some fn_member_p := rfl
  rw [h0m] at hml; injection hml with hmd; subst hmd
  rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2⟩
  cases eval_var_eq hm1 rfl; cases eval_var_eq hm2 rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hret =>
    rw [vargs_0 hlen] at heq; subst heq
    cases eval_var_eq hret rfl
    exact ⟨eval_member_to_decl hmb, fun _ hy => hy⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ vargs heq hlen hcons =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases eval_con_inv hcons with ⟨cvs, hcvs, hr⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl; subst hr
      exact ⟨DeclMember.head xs, fun y hy => DeclMember.tail x xs hy⟩
    | conMiss _ _ _ _ _ _ _ _ hm3 => cases hm3

private theorem eval_level_params_of_to_decl {us l acc r : Val}
    (h : Eval prog [("l", l), ("acc", acc)] fn_level_params_of.body (Result.val r))
    (hall : ∀ x, DeclMember x r → DeclMember x us) :
    DeclWellScoped us l ∧ (∀ x, DeclMember x acc → DeclMember x us) := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing l acc r with
  | ind n ih =>
    unfold fn_level_params_of at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vl, hvl, hml⟩
    cases evalN_var_eq hvl rfl
    have h0 : lookupProg prog "level-params-of" = some fn_level_params_of := rfl
    cases hml with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hret =>
      rw [vargs_0 hlen] at heq; subst heq
      cases evalN_var_eq hret rfl
      exact ⟨DeclWellScoped.zero, hall⟩
    | conMiss _ _ _ _ _ _ _ _ _ hml2 =>
      cases hml2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_1 hlen with ⟨a, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_global_inv hb with ⟨m3, hm3, vs, d, hvs, hl, _, hbody⟩
        rw [h0] at hl; injection hl with hd; subst hd
        rcases evalListN_2_inv hvs with ⟨_, _, _, _, v1, v2, rfl, h1, h2⟩
        cases evalN_var_eq h1 rfl; cases evalN_var_eq h2 rfl
        rcases ih m3 (Nat.lt_trans hm3 hbase) hall hbody with ⟨ha, hacc⟩
        exact ⟨DeclWellScoped.succ a ha, hacc⟩
      | conMiss _ _ _ _ _ _ _ _ _ hml3 =>
        cases hml3 with
        | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_2 hlen with ⟨a, b, rfl⟩; subst heq
          have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))
          rcases evalN_global_inv hb with ⟨m3, hm3, vs, d, hvs, hl, _, hbody⟩
          rw [h0] at hl; injection hl with hd; subst hd
          rcases evalListN_2_inv hvs with ⟨_, ma, _, hma, v1, v2, rfl, h1, h2⟩
          cases evalN_var_eq h1 rfl
          rcases evalN_global_inv h2 with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
          rw [h0] at hal; injection hal with had; subst had
          rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
          cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl
          rcases ih m3 (Nat.lt_trans hm3 hbase) hall hbody with ⟨hb', hr1⟩
          rcases ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma (Nat.lt_trans hm3 hbase))) hr1 hab with ⟨ha', hacc⟩
          exact ⟨DeclWellScoped.max a b ha' hb', hacc⟩
        | conMiss _ _ _ _ _ _ _ _ _ hml4 =>
          cases hml4 with
          | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
            rcases vargs_2 hlen with ⟨a, b, rfl⟩; subst heq
            have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))
            rcases evalN_global_inv hb with ⟨m3, hm3, vs, d, hvs, hl, _, hbody⟩
            rw [h0] at hl; injection hl with hd; subst hd
            rcases evalListN_2_inv hvs with ⟨_, ma, _, hma, v1, v2, rfl, h1, h2⟩
            cases evalN_var_eq h1 rfl
            rcases evalN_global_inv h2 with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
            rw [h0] at hal; injection hal with had; subst had
            rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
            cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl
            rcases ih m3 (Nat.lt_trans hm3 hbase) hall hbody with ⟨hb', hr1⟩
            rcases ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma (Nat.lt_trans hm3 hbase))) hr1 hab with ⟨ha', hacc⟩
            exact ⟨DeclWellScoped.imax a b ha' hb', hacc⟩
          | conMiss _ _ _ _ _ _ _ _ _ hml5 =>
            cases hml5 with
            | conHit _ _ _ _ _ _ _ vargs _ heq hlen hadj =>
              rcases vargs_1 hlen with ⟨pn, rfl⟩; subst heq
              rcases evalN_global_inv hadj with ⟨_, _, vs, d, hvs, hl, _, hbody⟩
              have h0adj : lookupProg prog "adjoin" = some fn_adjoin := rfl
              rw [h0adj] at hl; injection hl with hd; subst hd
              rcases evalListN_2_inv hvs with ⟨_, _, _, _, v1, v2, rfl, h1, h2⟩
              cases evalN_var_eq h1 rfl; cases evalN_var_eq h2 rfl
              rcases eval_adjoin_mem (evalN_to_eval hbody) with ⟨hpn, hacc⟩
              exact ⟨DeclWellScoped.param pn (hall pn hpn), fun x hx => hall x (hacc x hx)⟩
            | conMiss _ _ _ _ _ _ _ _ _ hml6 => cases hml6

theorem eval_well_scoped_to_decl {E Δ : Val} {Γ : CtxData} {l : Val}
    (h : Eval prog [("s", mkScope E Δ Γ), ("l", l)] fn_well_scoped_p.body (Result.val (Val.con "True" []))) :
    DeclWellScoped Δ l := by
  unfold fn_well_scoped_p at h; dsimp only at h
  rcases eval_letE_inv h with ⟨us, hus, hall⟩
  rcases eval_global_inv hus with ⟨svs, sd, hsvs, hsl, _, hsb⟩
  have h0s : lookupProg prog "scope-uparams" = some fn_scope_uparams := rfl
  rw [h0s] at hsl; injection hsl with hsd; subst hsd
  rcases evalList_1_inv hsvs with ⟨s1, rfl, hs1⟩
  cases eval_var_eq hs1 rfl
  unfold fn_scope_uparams at hsb; dsimp only at hsb
  rcases eval_matchE_inv hsb with ⟨sv, hsv, hms⟩
  cases eval_var_eq hsv rfl
  cases hms with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hret =>
    rcases vargs_3 hlen with ⟨e0, d0, c0, rfl⟩
    injection heq with _ hargs; injection hargs with _ hargs2; injection hargs2 with hd0 _
    subst hd0
    cases eval_var_eq hret rfl
    rcases eval_global_inv hall with ⟨avs, ad, havs, hal, _, hab⟩
    have h0a : lookupProg prog "all?" = some fn_all_p := rfl
    rw [h0a] at hal; injection hal with had; subst had
    rcases evalList_2_inv havs with ⟨a1, a2, rfl, ha1, ha2⟩
    cases ha1
    rcases eval_global_inv ha2 with ⟨pvs, pd, hpvs, hpl, _, hpb⟩
    have h0p : lookupProg prog "level-params-of" = some fn_level_params_of := rfl
    rw [h0p] at hpl; injection hpl with hpd; subst hpd
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    cases eval_var_eq hp1 rfl
    rcases eval_con_inv hp2 with ⟨nvs, hnvs, hr⟩
    rw [evalList_0_inv hnvs] at hr; subst hr
    have hmem := eval_all_member_to_decl (us := Δ) rfl hab
    exact (eval_level_params_of_to_decl hpb hmem).1
  | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]] rfl)

theorem eval_level_inst_to_decl {l subst r : Val}
    (h : Eval prog [("l", l), ("subst", subst)] fn_level_instantiate.body (Result.val r)) :
    DeclLevelInst subst l r := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing l r with
  | ind n ih =>
    unfold fn_level_instantiate at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vl, hvl, hml⟩
    cases evalN_var_eq hvl rfl
    have h0 : lookupProg prog "level-instantiate" = some fn_level_instantiate := rfl
    cases hml with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hret =>
      rw [vargs_0 hlen] at heq; subst heq
      cases evalN_var_eq hret rfl; exact DeclLevelInst.zero
    | conMiss _ _ _ _ _ _ _ _ _ hml2 =>
      cases hml2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_1 hlen with ⟨a, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
        rcases evalListN_1_inv hcvs with ⟨ma, hma, a', rfl, ha'⟩
        rcases evalN_global_inv ha' with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
        rw [h0] at hal; injection hal with had; subst had
        rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
        cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl; subst hr
        exact DeclLevelInst.succ a a' (ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma (Nat.lt_trans hm3 hbase))) hab)
      | conMiss _ _ _ _ _ _ _ _ _ hml3 =>
        cases hml3 with
        | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_2 hlen with ⟨a, b, rfl⟩; subst heq
          have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))
          rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
          rcases evalListN_2_inv hcvs with ⟨ma, mb, hma, hmb, a', b', rfl, ha', hb'⟩
          rcases evalN_global_inv ha' with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
          rw [h0] at hal; injection hal with had; subst had
          rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
          cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl
          rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
          rw [h0] at hbl; injection hbl with hbd; subst hbd
          rcases evalListN_2_inv hbvs with ⟨_, _, _, _, b1, b2, rfl, hb1, hb2⟩
          cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; subst hr
          exact DeclLevelInst.max a b a' b'
            (ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma (Nat.lt_trans hm3 hbase))) hab)
            (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm3 hbase))) hbb)
        | conMiss _ _ _ _ _ _ _ _ _ hml4 =>
          cases hml4 with
          | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
            rcases vargs_2 hlen with ⟨a, b, rfl⟩; subst heq
            have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))
            rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
            rcases evalListN_2_inv hcvs with ⟨ma, mb, hma, hmb, a', b', rfl, ha', hb'⟩
            rcases evalN_global_inv ha' with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
            rw [h0] at hal; injection hal with had; subst had
            rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
            cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl
            rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
            rw [h0] at hbl; injection hbl with hbd; subst hbd
            rcases evalListN_2_inv hbvs with ⟨_, _, _, _, b1, b2, rfl, hb1, hb2⟩
            cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; subst hr
            exact DeclLevelInst.imax a b a' b'
              (ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma (Nat.lt_trans hm3 hbase))) hab)
              (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm3 hbase))) hbb)
          | conMiss _ _ _ _ _ _ _ _ _ hml5 =>
            cases hml5 with
            | conHit _ _ _ _ _ _ _ vargs _ heq hlen hp =>
              rcases vargs_1 hlen with ⟨pn, rfl⟩; subst heq
              rcases evalN_matchE_inv hp with ⟨_, _, vlkp, hvlkp, hmlkp⟩
              rcases evalN_global_inv hvlkp with ⟨_, _, lvs, ld, hlvs, hll, _, hlb⟩
              have h0l : lookupProg prog "lookup" = some fn_lookup := rfl
              rw [h0l] at hll; injection hll with hld; subst hld
              rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
              cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl
              cases hmlkp with
              | conHit _ _ _ _ _ _ _ lvargs _ lheq lhlen hnone =>
                rw [vargs_0 lhlen] at lheq; subst lheq
                cases evalN_var_eq hnone rfl
                rcases eval_lookup_to_decl (evalN_to_eval hlb) with ⟨_, hdn⟩ | ⟨_, hcon, _⟩
                · exact DeclLevelInst.paramMiss pn hdn
                · simp at hcon
              | conMiss _ _ _ _ _ _ _ _ _ hmlkp2 =>
                cases hmlkp2 with
                | conHit _ _ _ _ _ _ _ lvargs _ lheq lhlen hsome =>
                  rcases vargs_1 lhlen with ⟨rv, rfl⟩; subst lheq
                  cases evalN_var_eq hsome rfl
                  rcases eval_lookup_to_decl (evalN_to_eval hlb) with ⟨hcon, _⟩ | ⟨rv', hcon, hds⟩
                  · simp at hcon
                  · injection hcon with _ hargs; injection hargs with hrv; subst hrv
                    exact DeclLevelInst.paramHit pn r hds
                | conMiss _ _ _ _ _ _ _ _ _ hmlkp3 => cases hmlkp3
            | conMiss _ _ _ _ _ _ _ _ _ hml6 => cases hml6

theorem eval_levels_inst_to_decl {ls subst r : Val}
    (h : Eval prog [("ls", ls), ("subst", subst)] fn_levels_instantiate.body (Result.val r)) :
    DeclLevelsInst subst ls r := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing ls r with
  | ind n ih =>
    unfold fn_levels_instantiate at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vls, hvls, hml⟩
    cases evalN_var_eq hvls rfl
    cases hml with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hnil =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases evalN_con_inv hnil with ⟨_, _, nvs, hnvs, hr⟩
      rw [evalListN_0_inv hnvs] at hr; subst hr
      exact DeclLevelsInst.nil
    | conMiss _ _ _ _ _ _ _ _ _ hml2 =>
      cases hml2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hcons =>
        rcases vargs_2 hlen with ⟨l, rest, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_con_inv hcons with ⟨m3, hm3, cvs, hcvs, hr⟩
        rcases evalListN_2_inv hcvs with ⟨_, mr, _, hmr, l', rest', rfl, hl', hrest'⟩
        rcases evalN_global_inv hl' with ⟨_, _, lvs, ld, hlvs, hll, _, hlb⟩
        have h0i : lookupProg prog "level-instantiate" = some fn_level_instantiate := rfl
        rw [h0i] at hll; injection hll with hld; subst hld
        rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
        cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl
        rcases evalN_global_inv hrest' with ⟨mr1, hmr1, rvs, rd, hrvs, hrl, _, hrb⟩
        have h0r : lookupProg prog "levels-instantiate" = some fn_levels_instantiate := rfl
        rw [h0r] at hrl; injection hrl with hrd; subst hrd
        rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
        cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl; subst hr
        exact DeclLevelsInst.cons l rest l' rest'
          (eval_level_inst_to_decl (evalN_to_eval hlb))
          (ih mr1 (Nat.lt_trans hmr1 (Nat.lt_trans hmr (Nat.lt_trans hm3 hbase))) hrb)
      | conMiss _ _ _ _ _ _ _ _ _ hml3 => cases hml3

theorem eval_subst_levels_to_decl {e subst r : Val}
    (h : Eval prog [("e", e), ("subst", subst)] fn_subst_levels.body (Result.val r)) :
    DeclSubstLevels subst e r := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing e r with
  | ind n ih =>
    unfold fn_subst_levels at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, ve, hve, hme⟩
    cases evalN_var_eq hve rfl
    have h0s : lookupProg prog "subst-levels" = some fn_subst_levels := rfl
    cases hme with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_1 hlen with ⟨l, rfl⟩; subst heq
      rcases evalN_con_inv hb with ⟨_, _, cvs, hcvs, hr⟩
      rcases evalListN_1_inv hcvs with ⟨_, _, l', rfl, hl'⟩
      rcases evalN_global_inv hl' with ⟨_, _, lvs, ld, hlvs, hll, _, hlb⟩
      have h0i : lookupProg prog "level-instantiate" = some fn_level_instantiate := rfl
      rw [h0i] at hll; injection hll with hld; subst hld
      rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
      cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl; subst hr
      exact DeclSubstLevels.sort l l' (eval_level_inst_to_decl (evalN_to_eval hlb))
    | conMiss _ _ _ _ _ _ _ _ hmiss1 hme2 =>
      cases hme2 with
      | conHit _ _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2 hlen with ⟨c, ls, rfl⟩; subst heq
        rcases evalN_con_inv hb with ⟨_, _, cvs, hcvs, hr⟩
        rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, ls', rfl, hc1, hls'⟩
        cases evalN_var_eq hc1 rfl
        rcases evalN_global_inv hls' with ⟨_, _, lvs, ld, hlvs, hll, _, hlb⟩
        have h0i : lookupProg prog "levels-instantiate" = some fn_levels_instantiate := rfl
        rw [h0i] at hll; injection hll with hld; subst hld
        rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
        cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl; subst hr
        exact DeclSubstLevels.const c ls ls' (eval_levels_inst_to_decl (evalN_to_eval hlb))
      | conMiss _ _ _ _ _ _ _ _ hmiss2 hme3 =>
        cases hme3 with
        | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_2 hlen with ⟨f, a, rfl⟩; subst heq
          have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))
          rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
          rcases evalListN_2_inv hcvs with ⟨mf, ma, hmf, hma, f', a', rfl, hf', ha'⟩
          rcases evalN_global_inv hf' with ⟨mf1, hmf1, fvs, fd, hfvs, hfl, _, hfb⟩
          rw [h0s] at hfl; injection hfl with hfd; subst hfd
          rcases evalListN_2_inv hfvs with ⟨_, _, _, _, f1, f2, rfl, hf1, hf2⟩
          cases evalN_var_eq hf1 rfl; cases evalN_var_eq hf2 rfl
          rcases evalN_global_inv ha' with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
          rw [h0s] at hal; injection hal with had; subst had
          rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
          cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl; subst hr
          exact DeclSubstLevels.app f a f' a'
            (ih mf1 (Nat.lt_trans hmf1 (Nat.lt_trans hmf (Nat.lt_trans hm3 hbase))) hfb)
            (ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma (Nat.lt_trans hm3 hbase))) hab)
        | conMiss _ _ _ _ _ _ _ _ hmiss3 hme4 =>
          cases hme4 with
          | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
            rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
            have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))
            rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
            rcases evalListN_2_inv hcvs with ⟨md, mb, hmd, hmb, d', b', rfl, hd', hb'⟩
            rcases evalN_global_inv hd' with ⟨md1, hmd1, dvs, dd, hdvs, hdl, _, hdb⟩
            rw [h0s] at hdl; injection hdl with hdd; subst hdd
            rcases evalListN_2_inv hdvs with ⟨_, _, _, _, d1, d2, rfl, hd1, hd2⟩
            cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd2 rfl
            rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
            rw [h0s] at hbl; injection hbl with hbd; subst hbd
            rcases evalListN_2_inv hbvs with ⟨_, _, _, _, b1, b2, rfl, hb1, hb2⟩
            cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; subst hr
            exact DeclSubstLevels.lam d b d' b'
              (ih md1 (Nat.lt_trans hmd1 (Nat.lt_trans hmd (Nat.lt_trans hm3 hbase))) hdb)
              (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm3 hbase))) hbb)
          | conMiss _ _ _ _ _ _ _ _ hmiss4 hme5 =>
            cases hme5 with
            | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
              rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
              have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))))
              rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
              rcases evalListN_2_inv hcvs with ⟨md, mb, hmd, hmb, d', b', rfl, hd', hb'⟩
              rcases evalN_global_inv hd' with ⟨md1, hmd1, dvs, dd, hdvs, hdl, _, hdb⟩
              rw [h0s] at hdl; injection hdl with hdd; subst hdd
              rcases evalListN_2_inv hdvs with ⟨_, _, _, _, d1, d2, rfl, hd1, hd2⟩
              cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd2 rfl
              rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
              rw [h0s] at hbl; injection hbl with hbd; subst hbd
              rcases evalListN_2_inv hbvs with ⟨_, _, _, _, b1, b2, rfl, hb1, hb2⟩
              cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; subst hr
              exact DeclSubstLevels.pi d b d' b'
                (ih md1 (Nat.lt_trans hmd1 (Nat.lt_trans hmd (Nat.lt_trans hm3 hbase))) hdb)
                (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm3 hbase))) hbb)
            | conMiss _ _ _ _ _ _ _ _ hmiss5 hme6 =>
              cases hme6 with
              | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
                rcases vargs_3 hlen with ⟨t, x, b, rfl⟩; subst heq
                have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))))
                rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
                rcases evalListN_3_inv hcvs with ⟨mt, mx, mb, hmt, hmx, hmb, t', x', b', rfl, ht', hx', hb'⟩
                rcases evalN_global_inv ht' with ⟨mt1, hmt1, tvs, td, htvs, htl, _, htb⟩
                rw [h0s] at htl; injection htl with htd; subst htd
                rcases evalListN_2_inv htvs with ⟨_, _, _, _, t1, t2, rfl, ht1, ht2⟩
                cases evalN_var_eq ht1 rfl; cases evalN_var_eq ht2 rfl
                rcases evalN_global_inv hx' with ⟨mx1, hmx1, xvs, xd, hxvs, hxl, _, hxb⟩
                rw [h0s] at hxl; injection hxl with hxd; subst hxd
                rcases evalListN_2_inv hxvs with ⟨_, _, _, _, x1, x2, rfl, hx1, hx2⟩
                cases evalN_var_eq hx1 rfl; cases evalN_var_eq hx2 rfl
                rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
                rw [h0s] at hbl; injection hbl with hbd; subst hbd
                rcases evalListN_2_inv hbvs with ⟨_, _, _, _, b1, b2, rfl, hb1, hb2⟩
                cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; subst hr
                exact DeclSubstLevels.letE t x b t' x' b'
                  (ih mt1 (Nat.lt_trans hmt1 (Nat.lt_trans hmt (Nat.lt_trans hm3 hbase))) htb)
                  (ih mx1 (Nat.lt_trans hmx1 (Nat.lt_trans hmx (Nat.lt_trans hm3 hbase))) hxb)
                  (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb (Nat.lt_trans hm3 hbase))) hbb)
              | conMiss _ _ _ _ _ _ _ _ hmiss6 hme7 =>
                cases hme7 with
                | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
                  rcases vargs_3 hlen with ⟨sn, i, x, rfl⟩; subst heq
                  have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))))))
                  rcases evalN_con_inv hb with ⟨m3, hm3, cvs, hcvs, hr⟩
                  rcases evalListN_3_inv hcvs with ⟨_, _, mx, _, _, hmx, s1, i1, x', rfl, hs1, hi1, hx'⟩
                  cases evalN_var_eq hs1 rfl; cases evalN_var_eq hi1 rfl
                  rcases evalN_global_inv hx' with ⟨mx1, hmx1, xvs, xd, hxvs, hxl, _, hxb⟩
                  rw [h0s] at hxl; injection hxl with hxd; subst hxd
                  rcases evalListN_2_inv hxvs with ⟨_, _, _, _, x1, x2, rfl, hx1, hx2⟩
                  cases evalN_var_eq hx1 rfl; cases evalN_var_eq hx2 rfl; subst hr
                  exact DeclSubstLevels.proj sn i x x'
                    (ih mx1 (Nat.lt_trans hmx1 (Nat.lt_trans hmx (Nat.lt_trans hm3 hbase))) hxb)
                | conMiss _ _ _ _ _ _ _ _ hmiss7 hme8 =>
                  cases hme8 with
                  | default _ _ _ _ _ _ hsame =>
                    cases evalN_var_eq hsame rfl
                    exact DeclSubstLevels.other e
                      (fun l h => hmiss1 [l] h rfl)
                      (fun c ls h => hmiss2 [c, ls] h rfl)
                      (fun f a h => hmiss3 [f, a] h rfl)
                      (fun d b h => hmiss4 [d, b] h rfl)
                      (fun d b h => hmiss5 [d, b] h rfl)
                      (fun t x b h => hmiss6 [t, x, b] h rfl)
                      (fun sn i x h => hmiss7 [sn, i, x] h rfl)

theorem eval_instantiate_levels_to_decl {e subst r : Val}
    (h : Eval prog [("e", e), ("subst", subst)] fn_instantiate_levels.body (Result.val r)) :
    DeclInstantiateLevels e subst r := by
  unfold fn_instantiate_levels at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vs, hvs, hm⟩
  cases eval_var_eq hvs rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hret =>
    rw [vargs_0 hlen] at heq; subst heq
    cases eval_var_eq hret rfl
    exact Or.inl ⟨rfl, rfl⟩
  | conMiss _ _ _ _ _ _ _ hmiss hm2 =>
    cases hm2 with
    | default _ _ _ _ _ hb =>
      rcases eval_global_inv hb with ⟨svs, sd, hsvs, hsl, _, hsb⟩
      have h0s : lookupProg prog "subst-levels" = some fn_subst_levels := rfl
      rw [h0s] at hsl; injection hsl with hsd; subst hsd
      rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
      cases eval_var_eq hs1 rfl; cases eval_var_eq hs2 rfl
      exact Or.inr ⟨fun hnil => hmiss [] hnil rfl, eval_subst_levels_to_decl hsb⟩

/-! ### 2c. Environment, Name, and Constant Bridges -/

def ordToVal : Ordering → Val
  | Ordering.lt => Val.con "LT" []
  | Ordering.eq => Val.con "EQ" []
  | Ordering.gt => Val.con "GT" []

private theorem eval_int_compare_to_decl {a b : Val} {r : Val}
    (h : Eval prog [("a", a), ("b", b)] fn_int_compare.body (Result.val r)) :
    ∃ ia ib : Int, a = Val.int ia ∧ b = Val.int ib ∧ r = ordToVal (declIntOrd ia ib) := by
  unfold fn_int_compare at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vlt, hvlt, hmlt⟩
  rcases eval_prim_inv hvlt with ⟨pvs, hpvs, hp⟩
  rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
  cases eval_var_eq hp1 rfl; cases eval_var_eq hp2 rfl
  cases a with
  | con _ _ => simp [evalPrim, typeError] at hp
  | closure _ _ _ => simp [evalPrim, typeError] at hp
  | int ia =>
    cases b with
    | con _ _ => simp [evalPrim, typeError] at hp
    | closure _ _ _ => simp [evalPrim, typeError] at hp
    | int ib =>
      simp [evalPrim] at hp; subst hp
      by_cases hlt : ia < ib
      · simp [hlt, boolVal] at hmlt
        cases hmlt with
        | conHit _ _ _ _ _ _ _ _ _ _ hret =>
          rcases eval_con_inv hret with ⟨nvs, hnvs, hr⟩
          rw [evalList_0_inv hnvs] at hr; subst hr
          exact ⟨ia, ib, rfl, rfl, by simp [declIntOrd, hlt, ordToVal]⟩
        | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
      · have hltf : decide (ia < ib) = false := decide_eq_false hlt
        simp [hltf, boolVal] at hmlt
        cases hmlt with
        | conHit _ _ _ _ _ _ _ _ heq _ _ => simp at heq
        | conMiss _ _ _ _ _ _ _ _ hmlt2 =>
          cases hmlt2 with
          | conHit _ _ _ _ _ _ _ _ _ _ hnext =>
            rcases eval_matchE_inv hnext with ⟨veq, hveq, hmeq⟩
            rcases eval_prim_inv hveq with ⟨evs, hevs, hep⟩
            rcases evalList_2_inv hevs with ⟨e1, e2, rfl, he1, he2⟩
            cases eval_var_eq he1 rfl; cases eval_var_eq he2 rfl
            simp [evalPrim] at hep; subst hep
            by_cases heq' : ia = ib
            · subst heq'
              simp [boolVal] at hmeq
              cases hmeq with
              | conHit _ _ _ _ _ _ _ _ _ _ hret =>
                rcases eval_con_inv hret with ⟨nvs, hnvs, hr⟩
                rw [evalList_0_inv hnvs] at hr; subst hr
                exact ⟨ia, ia, rfl, rfl, by simp [declIntOrd, hlt, ordToVal]⟩
              | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
            · have hbeq : (ia == ib) = false := beq_false_of_ne heq'
              simp [hbeq, boolVal] at hmeq
              cases hmeq with
              | conHit _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
              | conMiss _ _ _ _ _ _ _ _ hmeq2 =>
                cases hmeq2 with
                | conHit _ _ _ _ _ _ _ _ _ _ hgt =>
                  rcases eval_con_inv hgt with ⟨nvs, hnvs, hr⟩
                  rw [evalList_0_inv hnvs] at hr; subst hr
                  exact ⟨ia, ib, rfl, rfl, by simp [declIntOrd, hlt, heq', ordToVal]⟩
                | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
          | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)

private theorem eval_name_rank_to_decl {n r : Val}
    (h : Eval prog [("n", n)] fn_name_rank.body (Result.val r)) :
    ∃ k : Int, declNameRank n = some k ∧ r = Val.int k := by
  unfold fn_name_rank at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vn, hvn, hm⟩
  cases eval_var_eq hvn rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hb =>
    rw [vargs_0 hlen] at heq; subst heq; cases eval_int_eq hb; exact ⟨0, rfl, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ vargs heq hlen hb =>
      rcases vargs_2 hlen with ⟨p, cs, rfl⟩; subst heq; cases eval_int_eq hb; exact ⟨1, rfl, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ hm3 =>
      cases hm3 with
      | conHit _ _ _ _ _ _ _ vargs heq hlen hb =>
        rcases vargs_2 hlen with ⟨p, k, rfl⟩; subst heq; cases eval_int_eq hb; exact ⟨2, rfl, rfl⟩
      | conMiss _ _ _ _ _ _ _ _ hm4 =>
        cases hm4 with
        | conHit _ _ _ _ _ _ _ vargs heq hlen hb =>
          rcases vargs_1 hlen with ⟨op, rfl⟩; subst heq; cases eval_int_eq hb; exact ⟨3, rfl, rfl⟩
        | conMiss _ _ _ _ _ _ _ _ hm5 => cases hm5

theorem eval_codepoints_cmp_to_decl {xs ys r : Val}
    (h : Eval prog [("xs", xs), ("ys", ys)] fn_codepoints_compare.body (Result.val r)) :
    ∃ ord : Ordering, r = ordToVal ord ∧ DeclCodepointsCmp xs ys ord := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing xs ys r with
  | ind n ih =>
    unfold fn_codepoints_compare at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vxs, hvxs, hmx⟩
    cases evalN_var_eq hvxs rfl
    cases hmx with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases evalN_matchE_inv hb with ⟨_, _, vys, hvys, hmy⟩
      cases evalN_var_eq hvys rfl
      cases hmy with
      | conHit _ _ _ _ _ _ _ vargs2 _ heq2 hlen2 hret =>
        rw [vargs_0 hlen2] at heq2; subst heq2
        rcases evalN_con_inv hret with ⟨_, _, nvs, hnvs, hr⟩
        rw [evalListN_0_inv hnvs] at hr; subst hr
        exact ⟨Ordering.eq, rfl, DeclCodepointsCmp.nilNil⟩
      | conMiss _ _ _ _ _ _ _ _ hmiss hmy2 =>
        cases hmy2 with
        | default _ _ _ _ _ _ hlt =>
          rcases evalN_con_inv hlt with ⟨_, _, nvs, hnvs, hr⟩
          rw [evalListN_0_inv hnvs] at hr; subst hr
          exact ⟨Ordering.lt, rfl, DeclCodepointsCmp.nilOther ys (fun hnil => hmiss [] hnil rfl)⟩
    | conMiss _ _ _ _ _ _ _ _ _ hmx2 =>
      cases hmx2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2 hlen with ⟨x, rest, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_matchE_inv hb with ⟨m3, hm3, vys, hvys, hmy⟩
        cases evalN_var_eq hvys rfl
        cases hmy with
        | conHit _ _ _ _ _ _ _ vargs2 _ heq2 hlen2 hgt =>
          rw [vargs_0 hlen2] at heq2; subst heq2
          rcases evalN_con_inv hgt with ⟨_, _, nvs, hnvs, hr⟩
          rw [evalListN_0_inv hnvs] at hr; subst hr
          exact ⟨Ordering.gt, rfl, DeclCodepointsCmp.consNil x rest⟩
        | conMiss _ _ _ _ _ _ _ _ _ hmy2 =>
          cases hmy2 with
          | conHit m4 _ _ _ _ _ _ vargs2 _ heq2 hlen2 hlet =>
            rcases vargs_2 hlen2 with ⟨y, more, rfl⟩; subst heq2
            have hbase2 : m4 < n := Nat.lt_trans (Nat.lt_succ_self m4)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hbase))
            rcases evalN_letE_inv hlet with ⟨m5, hm5, vc, hvc, hmc⟩
            rcases evalN_global_inv hvc with ⟨_, _, cvs, cd, hcvs, hcl, _, hcb⟩
            have h0ic : lookupProg prog "int-compare" = some fn_int_compare := rfl
            rw [h0ic] at hcl; injection hcl with hcd; subst hcd
            rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
            cases evalN_var_eq hc1 rfl; cases evalN_var_eq hc2 rfl
            rcases eval_int_compare_to_decl (evalN_to_eval hcb) with ⟨ix, iy, rfl, rfl, rfl⟩
            rcases evalN_matchE_inv hmc with ⟨m6, hm6, vcm, hvcm, hmcm⟩
            cases evalN_var_eq hvcm rfl
            cases hmcm with
            | conHit m7 _ _ _ _ _ _ cvargs _ cheq chlen hrec =>
              rw [vargs_0 chlen] at cheq
              have hxy : ix = iy := by
                unfold declIntOrd at cheq
                split at cheq
                · simp [ordToVal] at cheq
                · split at cheq
                  · assumption
                  · simp [ordToVal] at cheq
              subst hxy
              rcases evalN_global_inv hrec with ⟨m8, hm8, rvs, rd, hrvs, hrl, _, hrb⟩
              have h0cc : lookupProg prog "codepoints-compare" = some fn_codepoints_compare := rfl
              rw [h0cc] at hrl; injection hrl with hrd; subst hrd
              rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
              cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
              have hlt8 : m8 < n := Nat.lt_trans hm8
                (Nat.lt_trans (Nat.lt_succ_self m7) (Nat.lt_trans hm6 (Nat.lt_trans hm5 hbase2)))
              rcases ih m8 hlt8 hrb with ⟨ord, rfl, hdecl⟩
              exact ⟨ord, rfl, DeclCodepointsCmp.consEq ix rest more ord hdecl⟩
            | conMiss _ _ _ _ _ _ _ _ hmiss hmcm2 =>
              cases hmcm2 with
              | default _ _ _ _ _ _ hret =>
                cases evalN_var_eq hret rfl
                have hne : ix ≠ iy := by
                  intro h; subst h
                  exact hmiss [] (by simp [declIntOrd, ordToVal]) rfl
                exact ⟨declIntOrd ix iy, rfl, DeclCodepointsCmp.consNe ix iy rest more hne⟩
          | conMiss _ _ _ _ _ _ _ _ _ hmy3 => cases hmy3
      | conMiss _ _ _ _ _ _ _ _ _ hmx3 => cases hmx3

theorem eval_name_cmp_to_decl {a b r : Val}
    (h : Eval prog [("a", a), ("b", b)] fn_name_compare.body (Result.val r)) :
    ∃ ord : Ordering, r = ordToVal ord ∧ DeclNameCmp a b ord := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing a b r with
  | ind n ih =>
    unfold fn_name_compare at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, va, hva, hma⟩
    cases evalN_var_eq hva rfl
    have h0nc : lookupProg prog "name-compare" = some fn_name_compare := rfl
    have h0ic : lookupProg prog "int-compare" = some fn_int_compare := rfl
    have h0nr : lookupProg prog "name-rank" = some fn_name_rank := rfl
    cases hma with
    | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_1 hlen with ⟨op, rfl⟩; subst heq
      have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) hm1
      rcases evalN_matchE_inv hb with ⟨m3, hm3, vb, hvb, hmb⟩
      cases evalN_var_eq hvb rfl
      cases hmb with
      | conHit m4 _ _ _ _ _ _ vargs2 _ heq2 hlen2 hrec =>
        rcases vargs_1 hlen2 with ⟨oq, rfl⟩; subst heq2
        rcases evalN_global_inv hrec with ⟨m5, hm5, rvs, rd, hrvs, hrl, _, hrb⟩
        rw [h0nc] at hrl; injection hrl with hrd; subst hrd
        rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
        cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
        have hlt5 : m5 < n := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4) (Nat.lt_trans hm3 hbase))
        rcases ih m5 hlt5 hrb with ⟨ord, rfl, hdecl⟩
        exact ⟨ord, rfl, DeclNameCmp.extExt op oq ord hdecl⟩
      | conMiss _ _ _ _ _ _ _ _ hmiss hmb2 =>
        cases hmb2 with
        | default _ _ _ _ _ _ hic =>
          rcases evalN_global_inv hic with ⟨_, _, ivs, id, hivs, hil, _, hib⟩
          rw [h0ic] at hil; injection hil with hid; subst hid
          rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
          cases evalN_int_eq hi1
          rcases evalN_global_inv hi2 with ⟨_, _, nvs, nd, hnvs, hnl, _, hnb⟩
          rw [h0nr] at hnl; injection hnl with hnd; subst hnd
          rcases evalListN_1_inv hnvs with ⟨_, _, n1, rfl, hn1⟩
          cases evalN_var_eq hn1 rfl
          rcases eval_name_rank_to_decl (evalN_to_eval hnb) with ⟨rb, hrank, rfl⟩
          rcases eval_int_compare_to_decl (evalN_to_eval hib) with ⟨ia, ib, ha, hb', rfl⟩
          injection ha with ha'; injection hb' with hb''; subst ha'; subst hb''
          exact ⟨declIntOrd 3 rb, rfl, DeclNameCmp.extOther op b rb (fun oq h => hmiss [oq] h rfl) hrank⟩
    | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
      cases hma2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2 hlen with ⟨p, cs, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_matchE_inv hb with ⟨m3, hm3, vb, hvb, hmb⟩
        cases evalN_var_eq hvb rfl
        cases hmb with
        | conHit m4 _ _ _ _ _ _ vargs2 _ heq2 hlen2 hlet =>
          rcases vargs_2 hlen2 with ⟨q, ds, rfl⟩; subst heq2
          have hbase2 : m4 < n := Nat.lt_trans (Nat.lt_succ_self m4) (Nat.lt_trans hm3 hbase)
          rcases evalN_letE_inv hlet with ⟨m5, hm5, vc, hvc, hmc⟩
          rcases evalN_global_inv hvc with ⟨_, _, cvs, cd, hcvs, hcl, _, hcb⟩
          have h0cc : lookupProg prog "codepoints-compare" = some fn_codepoints_compare := rfl
          rw [h0cc] at hcl; injection hcl with hcd; subst hcd
          rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
          cases evalN_var_eq hc1 rfl; cases evalN_var_eq hc2 rfl
          rcases eval_codepoints_cmp_to_decl (evalN_to_eval hcb) with ⟨ord, rfl, hcc⟩
          rcases evalN_matchE_inv hmc with ⟨m6, hm6, vcm, hvcm, hmcm⟩
          cases evalN_var_eq hvcm rfl
          cases hmcm with
          | conHit m7 _ _ _ _ _ _ cvargs _ cheq chlen hrec =>
            rw [vargs_0 chlen] at cheq
            have hord : ord = Ordering.eq := by cases ord <;> simp [ordToVal] at cheq <;> rfl
            subst hord
            rcases evalN_global_inv hrec with ⟨m8, hm8, rvs, rd, hrvs, hrl, _, hrb⟩
            rw [h0nc] at hrl; injection hrl with hrd; subst hrd
            rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
            cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
            have hlt8 : m8 < n := Nat.lt_trans hm8
              (Nat.lt_trans (Nat.lt_succ_self m7) (Nat.lt_trans hm6 (Nat.lt_trans hm5 hbase2)))
            rcases ih m8 hlt8 hrb with ⟨ord2, rfl, hdecl⟩
            exact ⟨ord2, rfl, DeclNameCmp.strStrEq p cs q ds ord2 hcc hdecl⟩
          | conMiss _ _ _ _ _ _ _ _ hmiss hmcm2 =>
            cases hmcm2 with
            | default _ _ _ _ _ _ hret =>
              cases evalN_var_eq hret rfl
              have hne : ord ≠ Ordering.eq := fun h => hmiss [] (by subst h; rfl) rfl
              exact ⟨ord, rfl, DeclNameCmp.strStrNe p cs q ds ord hcc hne⟩
        | conMiss _ _ _ _ _ _ _ _ hmiss hmb2 =>
          cases hmb2 with
          | default _ _ _ _ _ _ hic =>
            rcases evalN_global_inv hic with ⟨_, _, ivs, id, hivs, hil, _, hib⟩
            rw [h0ic] at hil; injection hil with hid; subst hid
            rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
            cases evalN_int_eq hi1
            rcases evalN_global_inv hi2 with ⟨_, _, nvs, nd, hnvs, hnl, _, hnb⟩
            rw [h0nr] at hnl; injection hnl with hnd; subst hnd
            rcases evalListN_1_inv hnvs with ⟨_, _, n1, rfl, hn1⟩
            cases evalN_var_eq hn1 rfl
            rcases eval_name_rank_to_decl (evalN_to_eval hnb) with ⟨rb, hrank, rfl⟩
            rcases eval_int_compare_to_decl (evalN_to_eval hib) with ⟨ia, ib, ha, hb', rfl⟩
            injection ha with ha'; injection hb' with hb''; subst ha'; subst hb''
            exact ⟨declIntOrd 1 rb, rfl, DeclNameCmp.strOther p cs b rb (fun q ds h => hmiss [q, ds] h rfl) hrank⟩
      | conMiss _ _ _ _ _ _ _ _ _ hma3 =>
        cases hma3 with
        | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_2 hlen with ⟨p, k, rfl⟩; subst heq
          have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2)
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1))
          rcases evalN_matchE_inv hb with ⟨m3, hm3, vb, hvb, hmb⟩
          cases evalN_var_eq hvb rfl
          cases hmb with
          | conHit m4 _ _ _ _ _ _ vargs2 _ heq2 hlen2 hlet =>
            rcases vargs_2 hlen2 with ⟨q, m, rfl⟩; subst heq2
            have hbase2 : m4 < n := Nat.lt_trans (Nat.lt_succ_self m4) (Nat.lt_trans hm3 hbase)
            rcases evalN_letE_inv hlet with ⟨m5, hm5, vc, hvc, hmc⟩
            rcases evalN_global_inv hvc with ⟨_, _, cvs, cd, hcvs, hcl, _, hcb⟩
            rw [h0ic] at hcl; injection hcl with hcd; subst hcd
            rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
            cases evalN_var_eq hc1 rfl; cases evalN_var_eq hc2 rfl
            rcases eval_int_compare_to_decl (evalN_to_eval hcb) with ⟨ik, im, rfl, rfl, rfl⟩
            rcases evalN_matchE_inv hmc with ⟨m6, hm6, vcm, hvcm, hmcm⟩
            cases evalN_var_eq hvcm rfl
            cases hmcm with
            | conHit m7 _ _ _ _ _ _ cvargs _ cheq chlen hrec =>
              rw [vargs_0 chlen] at cheq
              have hkm : ik = im := by
                unfold declIntOrd at cheq
                split at cheq
                · simp [ordToVal] at cheq
                · split at cheq
                  · assumption
                  · simp [ordToVal] at cheq
              subst hkm
              rcases evalN_global_inv hrec with ⟨m8, hm8, rvs, rd, hrvs, hrl, _, hrb⟩
              rw [h0nc] at hrl; injection hrl with hrd; subst hrd
              rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
              cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
              have hlt8 : m8 < n := Nat.lt_trans hm8
                (Nat.lt_trans (Nat.lt_succ_self m7) (Nat.lt_trans hm6 (Nat.lt_trans hm5 hbase2)))
              rcases ih m8 hlt8 hrb with ⟨ord2, rfl, hdecl⟩
              exact ⟨ord2, rfl, DeclNameCmp.numNumEq p q ik ord2 hdecl⟩
            | conMiss _ _ _ _ _ _ _ _ hmiss hmcm2 =>
              cases hmcm2 with
              | default _ _ _ _ _ _ hret =>
                cases evalN_var_eq hret rfl
                have hne : ik ≠ im := fun h => by
                  subst h; exact hmiss [] (by simp [declIntOrd, ordToVal]) rfl
                exact ⟨declIntOrd ik im, rfl, DeclNameCmp.numNumNe p q ik im hne⟩
          | conMiss _ _ _ _ _ _ _ _ hmiss hmb2 =>
            cases hmb2 with
            | default _ _ _ _ _ _ hic =>
              rcases evalN_global_inv hic with ⟨_, _, ivs, id, hivs, hil, _, hib⟩
              rw [h0ic] at hil; injection hil with hid; subst hid
              rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
              cases evalN_int_eq hi1
              rcases evalN_global_inv hi2 with ⟨_, _, nvs, nd, hnvs, hnl, _, hnb⟩
              rw [h0nr] at hnl; injection hnl with hnd; subst hnd
              rcases evalListN_1_inv hnvs with ⟨_, _, n1, rfl, hn1⟩
              cases evalN_var_eq hn1 rfl
              rcases eval_name_rank_to_decl (evalN_to_eval hnb) with ⟨rb, hrank, rfl⟩
              rcases eval_int_compare_to_decl (evalN_to_eval hib) with ⟨ia, ib, ha, hb', rfl⟩
              injection ha with ha'; injection hb' with hb''; subst ha'; subst hb''
              exact ⟨declIntOrd 2 rb, rfl, DeclNameCmp.numOther p k b rb (fun q m h => hmiss [q, m] h rfl) hrank⟩
        | conMiss _ _ _ _ _ _ _ _ _ hma4 =>
          cases hma4 with
          | conHit _ _ _ _ _ _ _ vargs _ heq hlen hic =>
            rw [vargs_0 hlen] at heq; subst heq
            rcases evalN_global_inv hic with ⟨_, _, ivs, id, hivs, hil, _, hib⟩
            rw [h0ic] at hil; injection hil with hid; subst hid
            rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
            cases evalN_int_eq hi1
            rcases evalN_global_inv hi2 with ⟨_, _, nvs, nd, hnvs, hnl, _, hnb⟩
            rw [h0nr] at hnl; injection hnl with hnd; subst hnd
            rcases evalListN_1_inv hnvs with ⟨_, _, n1, rfl, hn1⟩
            cases evalN_var_eq hn1 rfl
            rcases eval_name_rank_to_decl (evalN_to_eval hnb) with ⟨rb, hrank, rfl⟩
            rcases eval_int_compare_to_decl (evalN_to_eval hib) with ⟨ia, ib, ha, hb', rfl⟩
            injection ha with ha'; injection hb' with hb''; subst ha'; subst hb''
            by_cases hba : b = Val.con "Anon" []
            · subst hba
              simp [declNameRank] at hrank; subst hrank
              exact ⟨Ordering.eq, by simp [declIntOrd, ordToVal], DeclNameCmp.anonAnon⟩
            · exact ⟨declIntOrd 0 rb, rfl, DeclNameCmp.anonOther b rb hba hrank⟩
          | conMiss _ _ _ _ _ _ _ _ _ hma5 => cases hma5

theorem eval_tree_lookup_to_decl {t name r : Val}
    (h : Eval prog [("t", t), ("name", name)] fn_tree_lookup.body (Result.val r)) :
    (r = Val.con "None" [] ∧ DeclTreeLookup t name none) ∨
    (∃ v, r = Val.con "Some" [v] ∧ DeclTreeLookup t name (some v)) := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing t r with
  | ind n ih =>
    unfold fn_tree_lookup at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vt, hvt, hmt⟩
    cases evalN_var_eq hvt rfl
    have h0tl : lookupProg prog "tree-lookup" = some fn_tree_lookup := rfl
    cases hmt with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hnone =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
      rw [evalListN_0_inv hnvs] at hr; subst hr
      exact Or.inl ⟨rfl, DeclTreeLookup.leaf name⟩
    | conMiss _ _ _ _ _ _ _ _ _ hmt2 =>
      cases hmt2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_5 hlen with ⟨h0, l, k, v, rr, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_matchE_inv hb with ⟨m3, hm3, vc, hvc, hmc⟩
        rcases evalN_global_inv hvc with ⟨_, _, cvs, cd, hcvs, hcl, _, hcb⟩
        have h0nc : lookupProg prog "name-compare" = some fn_name_compare := rfl
        rw [h0nc] at hcl; injection hcl with hcd; subst hcd
        rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
        cases evalN_var_eq hc1 rfl; cases evalN_var_eq hc2 rfl
        rcases eval_name_cmp_to_decl (evalN_to_eval hcb) with ⟨ord, rfl, hcmp⟩
        cases hmc with
        | conHit m4 _ _ _ _ _ _ ovargs _ oheq ohlen hrec =>
          rw [vargs_0 ohlen] at oheq
          have hord : ord = Ordering.lt := by cases ord <;> simp [ordToVal] at oheq <;> rfl
          subst hord
          rcases evalN_global_inv hrec with ⟨m5, hm5, rvs, rd, hrvs, hrl, _, hrb⟩
          rw [h0tl] at hrl; injection hrl with hrd; subst hrd
          rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
          cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
          have hlt5 : m5 < n := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4) (Nat.lt_trans hm3 hbase))
          rcases ih m5 hlt5 hrb with ⟨rfl, hl⟩ | ⟨rv, rfl, hl⟩
          · exact Or.inl ⟨rfl, DeclTreeLookup.nodeLt h0 l k v rr name none hcmp hl⟩
          · exact Or.inr ⟨rv, rfl, DeclTreeLookup.nodeLt h0 l k v rr name (some rv) hcmp hl⟩
        | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
          cases hmc2 with
          | conHit m4 _ _ _ _ _ _ ovargs _ oheq ohlen hrec =>
            rw [vargs_0 ohlen] at oheq
            have hord : ord = Ordering.gt := by cases ord <;> simp [ordToVal] at oheq <;> rfl
            subst hord
            rcases evalN_global_inv hrec with ⟨m5, hm5, rvs, rd, hrvs, hrl, _, hrb⟩
            rw [h0tl] at hrl; injection hrl with hrd; subst hrd
            rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
            cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
            have hlt5 : m5 < n := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hbase)))
            rcases ih m5 hlt5 hrb with ⟨rfl, hr'⟩ | ⟨rv, rfl, hr'⟩
            · exact Or.inl ⟨rfl, DeclTreeLookup.nodeGt h0 l k v rr name none hcmp hr'⟩
            · exact Or.inr ⟨rv, rfl, DeclTreeLookup.nodeGt h0 l k v rr name (some rv) hcmp hr'⟩
          | conMiss _ _ _ _ _ _ _ _ _ hmc3 =>
            cases hmc3 with
            | conHit _ _ _ _ _ _ _ ovargs _ oheq ohlen hsome =>
              rw [vargs_0 ohlen] at oheq
              have hord : ord = Ordering.eq := by cases ord <;> simp [ordToVal] at oheq <;> rfl
              subst hord
              rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs, hr⟩
              rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩
              cases evalN_var_eq hs1 rfl; subst hr
              exact Or.inr ⟨v, rfl, DeclTreeLookup.nodeEq h0 l k v rr name hcmp⟩
            | conMiss _ _ _ _ _ _ _ _ _ hmc4 => cases hmc4
      | conMiss _ _ _ _ _ _ _ _ _ hmt3 => cases hmt3

theorem eval_env_lookup_some_to_decl {E name c : Val}
    (h : Eval prog [("env", E), ("name", name)] fn_env_lookup.body (Result.val (Val.con "Some" [c]))) :
    DeclEnvLookup E name (some c) := by
  unfold fn_env_lookup at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨ve, hve, hm⟩
  cases eval_var_eq hve rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen htl =>
    rcases vargs_2 hlen with ⟨t, m, rfl⟩; subst heq
    rcases eval_global_inv htl with ⟨tvs, td, htvs, htl', _, htb⟩
    have h0tl : lookupProg prog "tree-lookup" = some fn_tree_lookup := rfl
    rw [h0tl] at htl'; injection htl' with htd; subst htd
    rcases evalList_2_inv htvs with ⟨t1, t2, rfl, ht1, ht2⟩
    cases eval_var_eq ht1 rfl; cases eval_var_eq ht2 rfl
    rcases eval_tree_lookup_to_decl htb with ⟨hcon, _⟩ | ⟨v, hcon, hdt⟩
    · simp at hcon
    · injection hcon with _ hargs; injection hargs with hv; subst hv
      exact ⟨t, m, rfl, hdt⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2

theorem eval_env_lookup_none_to_decl {E name : Val}
    (h : Eval prog [("env", E), ("name", name)] fn_env_lookup.body (Result.val (Val.con "None" []))) :
    DeclEnvLookup E name none := by
  unfold fn_env_lookup at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨ve, hve, hm⟩
  cases eval_var_eq hve rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen htl =>
    rcases vargs_2 hlen with ⟨t, m, rfl⟩; subst heq
    rcases eval_global_inv htl with ⟨tvs, td, htvs, htl', _, htb⟩
    have h0tl : lookupProg prog "tree-lookup" = some fn_tree_lookup := rfl
    rw [h0tl] at htl'; injection htl' with htd; subst htd
    rcases evalList_2_inv htvs with ⟨t1, t2, rfl, ht1, ht2⟩
    cases eval_var_eq ht1 rfl; cases eval_var_eq ht2 rfl
    rcases eval_tree_lookup_to_decl htb with ⟨_, hdt⟩ | ⟨v, hcon, _⟩
    · exact ⟨t, m, rfl, hdt⟩
    · simp at hcon
  | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2

theorem eval_env_mode_to_decl {E m : Val}
    (h : Eval prog [("env", E)] fn_env_mode.body (Result.val m)) :
    DeclEnvMode E m := by
  unfold fn_env_mode at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨ve, hve, hm⟩
  cases eval_var_eq hve rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hret =>
    rcases vargs_2 hlen with ⟨t, m0, rfl⟩; subst heq
    cases eval_var_eq hret rfl; exact ⟨t, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2

theorem eval_const_kind_to_decl {c k : Val}
    (h : Eval prog [("c", c)] fn_constant_kind.body (Result.val k)) :
    DeclConstKind c k := by
  unfold fn_constant_kind at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hret =>
    rcases vargs_9 hlen with ⟨n, k0, us, ty, v, hh, hint, ax, ok, rfl⟩; subst heq
    cases eval_var_eq hret rfl; exact ⟨n, us, ty, v, hh, hint, ax, ok, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2

theorem eval_const_uparams_to_decl {c us : Val}
    (h : Eval prog [("c", c)] fn_constant_uparams.body (Result.val us)) :
    DeclConstUParams c us := by
  unfold fn_constant_uparams at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hret =>
    rcases vargs_9 hlen with ⟨n, k, us0, ty, v, hh, hint, ax, ok, rfl⟩; subst heq
    cases eval_var_eq hret rfl; exact ⟨n, k, ty, v, hh, hint, ax, ok, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2

theorem eval_const_type_to_decl {c ty : Val}
    (h : Eval prog [("c", c)] fn_constant_type.body (Result.val ty)) :
    DeclConstType c ty := by
  unfold fn_constant_type at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hret =>
    rcases vargs_9 hlen with ⟨n, k, us, ty0, v, hh, hint, ax, ok, rfl⟩; subst heq
    cases eval_var_eq hret rfl; exact ⟨n, k, us, v, hh, hint, ax, ok, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2

theorem eval_const_value_to_decl {c val : Val}
    (h : Eval prog [("c", c)] fn_constant_value.body (Result.val val)) :
    DeclConstValue c val := by
  unfold fn_constant_value at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hmv =>
    rcases vargs_9 hlen with ⟨n, k, us, ty, v, hh, hint, ax, ok, rfl⟩; subst heq
    rcases eval_matchE_inv hmv with ⟨vv, hvv, hmv'⟩; cases eval_var_eq hvv rfl
    cases hmv' with
    | conHit _ _ _ _ _ _ _ svargs sheq shlen hret =>
      rcases vargs_1 shlen with ⟨e, rfl⟩; subst sheq
      cases eval_var_eq hret rfl; exact ⟨n, k, us, ty, hh, hint, ax, ok, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2
  | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2

theorem eval_const_validated_to_decl {c : Val}
    (h : Eval prog [("c", c)] fn_constant_validated_p.body (Result.val (Val.con "True" []))) :
    DeclConstValidated c := by
  unfold fn_constant_validated_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hret =>
    rcases vargs_9 hlen with ⟨n, k, us, ty, v, hh, hint, ax, ok, rfl⟩; subst heq
    cases eval_var_eq hret rfl; exact ⟨n, k, us, ty, v, hh, hint, ax, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2

theorem eval_lookup_kind_to_decl {E name k : Val}
    (h : Eval prog [("env", E), ("name", name)] fn_lookup_kind.body (Result.val (Val.con "Some" [k]))) :
    DeclLookupKind E name k := by
  unfold fn_lookup_kind at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vl, hvl, hm⟩
  rcases eval_global_inv hvl with ⟨vs, d, hvs, hl, _, hb⟩
  have h0e : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
  rw [h0e] at hl; injection hl with hd; subst hd
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hsome =>
    rcases vargs_1 hlen with ⟨c, rfl⟩; subst heq
    rcases eval_con_inv hsome with ⟨svs, hsvs, hr⟩
    rcases evalList_1_inv hsvs with ⟨k0, rfl, hk0⟩
    injection hr with _ hargs; injection hargs with hk; subst hk
    rcases eval_global_inv hk0 with ⟨kvs, kd, hkvs, hkl, _, hkb⟩
    have h0k : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
    rw [h0k] at hkl; injection hkl with hkd; subst hkd
    rcases evalList_1_inv hkvs with ⟨kc, rfl, hkc⟩
    cases eval_var_eq hkc rfl
    exact ⟨c, eval_env_lookup_some_to_decl hb, eval_const_kind_to_decl hkb⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hnone =>
      rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
    | conMiss _ _ _ _ _ _ _ _ hm3 => cases hm3

theorem eval_unfolds_to_decl {c : Val}
    (h : Eval prog [("c", c)] fn_unfolds_p.body (Result.val (Val.con "True" []))) :
    DeclUnfolds c := by
  unfold fn_unfolds_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vk, hvk, hm⟩
  rcases eval_global_inv hvk with ⟨kvs, kd, hkvs, hkl, _, hkb⟩
  have h0k : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
  rw [h0k] at hkl; injection hkl with hkd; subst hkd
  rcases evalList_1_inv hkvs with ⟨kc, rfl, hkc⟩
  cases eval_var_eq hkc rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen _ =>
    rw [vargs_0 hlen] at heq; subst heq
    exact Or.inl (eval_const_kind_to_decl hkb)
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ vargs heq hlen _ =>
      rw [vargs_0 hlen] at heq; subst heq
      exact Or.inr (eval_const_kind_to_decl hkb)
    | conMiss _ _ _ _ _ _ _ _ hm3 =>
      cases hm3 with
      | default _ _ _ _ _ hf =>
        rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon

theorem eval_ctor_num_fields_to_decl {c : Val} {nf : Int}
    (h : Eval prog [("c", c)] fn_ctor_num_fields.body (Result.val (Val.int nf))) :
    DeclCtorNumFields c nf := by
  unfold fn_ctor_num_fields at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vk, hvk, hm⟩
  rcases eval_global_inv hvk with ⟨kvs, kd, hkvs, hkl, _, hkb⟩
  have h0k : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
  rw [h0k] at hkl; injection hkl with hkd; subst hkd
  rcases evalList_1_inv hkvs with ⟨kc, rfl, hkc⟩
  cases eval_var_eq hkc rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hret =>
    rcases vargs_4 hlen with ⟨i, ci, np, nf0, rfl⟩; subst heq
    cases eval_var_eq hret rfl
    exact ⟨i, ci, np, eval_const_kind_to_decl hkb⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2

theorem eval_ctor_num_params_to_decl {E Δ : Val} {Γ : CtxData} {cn : Val} {np : Int}
    (h : Eval prog [("s", mkScope E Δ Γ), ("cn", cn)] fn_ctor_num_params.body (Result.val (Val.int np))) :
    DeclCtorNumParams E cn np := by
  unfold fn_ctor_num_params at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vl, hvl, hm⟩
  rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hll, _, hlb⟩
  have h0lk : lookupProg prog "lookup-kind" = some fn_lookup_kind := rfl
  rw [h0lk] at hll; injection hll with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨se, l2, rfl, hse, hl2⟩
  cases eval_var_eq hl2 rfl
  rcases eval_global_inv hse with ⟨svs, sd, hsvs, hsl, _, hsb⟩
  have h0se : lookupProg prog "scope-env" = some fn_scope_env := rfl
  rw [h0se] at hsl; injection hsl with hsd; subst hsd
  rcases evalList_1_inv hsvs with ⟨s1, rfl, hs1⟩
  cases eval_var_eq hs1 rfl
  unfold fn_scope_env at hsb; dsimp only at hsb
  rcases eval_matchE_inv hsb with ⟨sv, hsv, hms⟩; cases eval_var_eq hsv rfl
  cases hms with
  | conHit _ _ _ _ _ _ _ svargs sheq shlen hseret =>
    rcases vargs_3 shlen with ⟨e0, d0, c0, rfl⟩
    injection sheq with _ hargs; injection hargs with he0 _; subst he0
    cases eval_var_eq hseret rfl
    cases hm with
    | conHit _ _ _ _ _ _ _ vargs heq hlen hmk =>
      rcases vargs_1 hlen with ⟨k, rfl⟩; subst heq
      rcases eval_matchE_inv hmk with ⟨vk, hvk, hmk'⟩; cases eval_var_eq hvk rfl
      cases hmk' with
      | conHit _ _ _ _ _ _ _ cvargs cheq chlen hret =>
        rcases vargs_4 chlen with ⟨i, ci, np0, nf, rfl⟩; subst cheq
        cases eval_var_eq hret rfl
        exact ⟨i, ci, nf, eval_lookup_kind_to_decl hlb⟩
      | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2
    | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2
  | conMiss _ _ _ _ _ _ _ hmiss _ =>
    exact absurd rfl (hmiss [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]] rfl)

theorem eval_length_to_decl {xs r : Val}
    (h : Eval prog [("xs", xs)] fn_length.body (Result.val r)) :
    ∃ xsL : List Val, xs = encodeValList xsL ∧ r = Val.int (Int.ofNat xsL.length) := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing xs r with
  | ind n ih =>
    unfold fn_length at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vxs, hvxs, hm⟩
    cases evalN_var_eq hvxs rfl
    cases hm with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen h0 =>
      rw [vargs_0 hlen] at heq; subst heq
      cases evalN_int_eq h0
      exact ⟨[], rfl, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hadd =>
        rcases vargs_2 hlen with ⟨hd0, tl0, rfl⟩; subst heq
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_prim_inv hadd with ⟨m3, hm3, pvs, hpvs, hp⟩
        rcases evalListN_2_inv hpvs with ⟨_, mt, _, hmt, p1, p2, rfl, hp1, hp2⟩
        cases evalN_int_eq hp1
        rcases evalN_global_inv hp2 with ⟨mt1, hmt1, tvs, td, htvs, htl, _, htb⟩
        have h0l : lookupProg prog "length" = some fn_length := rfl
        rw [h0l] at htl; injection htl with htd; subst htd
        rcases evalListN_1_inv htvs with ⟨_, _, t1, rfl, ht1⟩
        cases evalN_var_eq ht1 rfl
        rcases ih mt1 (Nat.lt_trans hmt1 (Nat.lt_trans hmt (Nat.lt_trans hm3 hbase))) htb with ⟨tlL, rfl, rfl⟩
        simp [evalPrim] at hp; subst hp
        refine ⟨hd0 :: tlL, rfl, ?_⟩
        simp only [List.length_cons]
        exact congrArg Val.int (by simp only [Int.ofNat_eq_natCast]; omega)
      | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3

theorem eval_nth_to_decl {xsL : List Val} {i : Int} {r : Val}
    (hi : 0 ≤ i)
    (h : Eval prog [("xs", encodeValList xsL), ("i", Val.int i)] fn_nth.body (Result.val r)) :
    xsL[i.toNat]? = some r := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing xsL i r with
  | ind n ih =>
    unfold fn_nth at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vxs, hvxs, hm⟩
    cases evalN_var_eq hvxs rfl
    cases xsL with
    | nil =>
      cases hm with
      | conHit _ _ _ _ _ _ _ _ _ heq _ _ => simp [encodeValList] at heq
      | conMiss _ _ _ _ _ _ _ _ _ hm2 => cases hm2
    | cons x rest =>
      cases hm with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hif =>
        rcases vargs_2 hlen with ⟨vx, vrest, rfl⟩
        injection heq with _ hargs; injection hargs with hx hrest; subst hx; injection hrest with hrest'; subst hrest'
        have hbase : m2 < n := Nat.lt_trans (Nat.lt_succ_self m2) hm1
        rcases evalN_matchE_inv hif with ⟨m3, hm3, vc, hvc, hmc⟩
        rcases evalN_prim_inv hvc with ⟨_, _, pvs, hpvs, hp⟩
        rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
        cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2
        simp [evalPrim] at hp; subst hp
        by_cases hi0 : i = 0
        · subst hi0
          simp only [beq_self_eq_true, boolVal, ↓reduceIte] at hmc
          cases hmc with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hx' =>
            cases evalN_var_eq hx' rfl; rfl
          | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
        · have hbeq : (i == 0) = false := beq_false_of_ne hi0
          simp only [hbeq, boolVal, Bool.false_eq_true, ↓reduceIte] at hmc
          cases hmc with
          | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
          | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
            cases hmc2 with
            | conHit m4 _ _ _ _ _ _ _ _ _ _ hrec =>
              rcases evalN_global_inv hrec with ⟨m5, hm5, rvs, rd, hrvs, hrl, _, hrb⟩
              have h0n : lookupProg prog "nth" = some fn_nth := rfl
              rw [h0n] at hrl; injection hrl with hrd; subst hrd
              rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
              cases evalN_var_eq hr1 rfl
              rcases evalN_prim_inv hr2 with ⟨_, _, svs, hsvs, hsp⟩
              rcases evalListN_2_inv hsvs with ⟨_, _, _, _, s1, s2, rfl, hs1, hs2⟩
              cases evalN_var_eq hs1 rfl; cases evalN_int_eq hs2
              simp [evalPrim] at hsp; subst hsp
              have hlt : m5 < n := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hbase)))
              have hsub := ih m5 hlt (by omega) hrb
              have hnat : i.toNat = (i - 1).toNat + 1 := by omega
              rw [hnat]; exact hsub
            | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
      | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [x, encodeValList rest] rfl)

private theorem declInstantiateAt_to_many {v e r : Val} {off : Int}
    (h : DeclInstantiateAt v e off r) :
    DeclInstantiateManyAt [v] e off r := by
  induction h with
  | bvarsBelow e off hb => exact DeclInstantiateManyAt.bvarsBelow e off hb
  | bvarEq off =>
    exact DeclInstantiateManyAt.bvarHit off off v (by omega) (by simp; omega) (by simp)
  | bvarGt i off hgt =>
    exact DeclInstantiateManyAt.bvarGt i off (by simp; omega)
  | bvarLt i off hlt => exact DeclInstantiateManyAt.bvarLt i off hlt
  | app f a f' a' off _ _ ihf iha => exact DeclInstantiateManyAt.app f a f' a' off ihf iha
  | lam d b d' b' off _ _ ihd ihb => exact DeclInstantiateManyAt.lam d b d' b' off ihd ihb
  | pi d b d' b' off _ _ ihd ihb => exact DeclInstantiateManyAt.pi d b d' b' off ihd ihb
  | letE t x b t' x' b' off _ _ _ iht ihx ihb => exact DeclInstantiateManyAt.letE t x b t' x' b' off iht ihx ihb
  | proj sn i x x' off _ ihx => exact DeclInstantiateManyAt.proj sn i x x' off ihx
  | other e off h1 h2 h3 h4 h5 h6 => exact DeclInstantiateManyAt.other e off h1 h2 h3 h4 h5 h6

theorem eval_instantiate_many_at_to_decl {e r : Val} {revArgs : List Val} {off : Int}
    (h : Eval prog [("e", e), ("vals", encodeValList revArgs), ("n", Val.int (revArgs.length : Int)), ("off", Val.int off)]
      fn_instantiate_many_at.body (Result.val r)) :
    DeclInstantiateManyAt revArgs e off r := by
  rcases eval_to_evalN h with ⟨m, hn⟩; clear h
  induction m using Nat.strongRecOn generalizing e off r with
  | ind m ih =>
    unfold fn_instantiate_many_at at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vb, hvb, hmb⟩
    cases hmb with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen ht =>
      rw [vargs_0 hlen] at heq; subst heq
      cases evalN_var_eq ht rfl
      rcases evalN_global_inv hvb with ⟨_, _, bvs, bd, hbvs, hbl, _, hbb⟩
      have h0 : lookupProg prog "bvars-below?" = some fn_bvars_below_p := rfl
      rw [h0] at hbl; injection hbl with hbd; subst hbd
      rcases evalListN_2_inv hbvs with ⟨_, _, _, _, b1, b2, rfl, hb1, hb2⟩
      cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl
      exact DeclInstantiateManyAt.bvarsBelow e off (eval_bvars_below_true_to_decl (evalN_to_eval hbb))
    | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
      cases hmb2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hf =>
        rw [vargs_0 hlen] at heq; subst heq
        rcases evalN_global_inv hf with ⟨m3, hm3, nvs, nd, hnvs, hnl, _, hnb⟩
        have h0n : lookupProg prog "instantiate-many-at-node" = some fn_instantiate_many_at_node := rfl
        rw [h0n] at hnl; injection hnl with hnd; subst hnd
        rcases evalListN_4_inv hnvs with ⟨_, _, _, _, _, _, _, _, n1, n2, n3, n4, rfl, hn1, hn2, hn3, hn4⟩
        cases evalN_var_eq hn1 rfl; cases evalN_var_eq hn2 rfl; cases evalN_var_eq hn3 rfl; cases evalN_var_eq hn4 rfl
        have hm3lt : m3 < m := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1))
        unfold fn_instantiate_many_at_node at hnb; dsimp only at hnb
        rcases evalN_matchE_inv hnb with ⟨m4, hm4, ve, hve, hme⟩
        cases evalN_var_eq hve rfl
        have h0i : lookupProg prog "instantiate-many-at" = some fn_instantiate_many_at := rfl
        cases hme with
        | conHit _ _ _ _ _ _ _ vargs _ heq hlen hbv =>
          rcases vargs_1 hlen with ⟨vi, rfl⟩; subst heq
          rcases evalN_matchE_inv hbv with ⟨_, _, vlt, hvlt, hmlt⟩
          rcases evalN_prim_inv hvlt with ⟨_, _, pvs, hpvs, hp⟩
          rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
          cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
          cases vi with
          | con _ _ => simp [evalPrim, typeError] at hp
          | closure _ _ _ => simp [evalPrim, typeError] at hp
          | int i =>
            simp [evalPrim] at hp; subst hp
            by_cases hlt : i < off
            · simp only [hlt, boolVal] at hmlt
              cases hmlt with
              | conHit _ _ _ _ _ _ _ _ _ _ _ hsame =>
                cases evalN_var_eq hsame rfl
                exact DeclInstantiateManyAt.bvarLt i off hlt
              | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
            · simp only [hlt, boolVal] at hmlt
              cases hmlt with
              | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
              | conMiss _ _ _ _ _ _ _ _ _ hmlt2 =>
                cases hmlt2 with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hlet =>
                  rcases evalN_letE_inv hlet with ⟨_, _, vj, hvj, hif2⟩
                  rcases evalN_prim_inv hvj with ⟨_, _, svs, hsvs, hsp⟩
                  rcases evalListN_2_inv hsvs with ⟨_, _, _, _, s1, s2, rfl, hs1, hs2⟩
                  cases evalN_var_eq hs1 rfl; cases evalN_var_eq hs2 rfl
                  simp [evalPrim] at hsp; subst hsp
                  rcases evalN_matchE_inv hif2 with ⟨_, _, vlt2, hvlt2, hmlt3⟩
                  rcases evalN_prim_inv hvlt2 with ⟨_, _, qvs, hqvs, hqp⟩
                  rcases evalListN_2_inv hqvs with ⟨_, _, _, _, q1, q2, rfl, hq1, hq2⟩
                  cases evalN_var_eq hq1 rfl; cases evalN_var_eq hq2 rfl
                  simp [evalPrim] at hqp; subst hqp
                  by_cases hjn : i - off < (revArgs.length : Int)
                  · simp only [hjn, boolVal] at hmlt3
                    cases hmlt3 with
                    | conHit _ _ _ _ _ _ _ _ _ _ _ hnth =>
                      rcases evalN_global_inv hnth with ⟨_, _, nthvs, nthd, hnthvs, hnthl, _, hnthb⟩
                      have h0nth : lookupProg prog "nth" = some fn_nth := rfl
                      rw [h0nth] at hnthl; injection hnthl with hnthd'; subst hnthd'
                      rcases evalListN_2_inv hnthvs with ⟨_, _, _, _, x1, x2, rfl, hx1, hx2⟩
                      cases evalN_var_eq hx1 rfl; cases evalN_var_eq hx2 rfl
                      exact DeclInstantiateManyAt.bvarHit i off r (by omega) (by omega)
                        (eval_nth_to_decl (by omega) (evalN_to_eval hnthb))
                    | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
                  · simp only [hjn, boolVal] at hmlt3
                    cases hmlt3 with
                    | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
                    | conMiss _ _ _ _ _ _ _ _ _ hmlt4 =>
                      cases hmlt4 with
                      | conHit _ _ _ _ _ _ _ _ _ _ _ hbcon =>
                        rcases evalN_con_inv hbcon with ⟨_, _, bvs, hbvs, hr⟩
                        rcases evalListN_1_inv hbvs with ⟨_, _, b1, rfl, hb1⟩
                        rcases evalN_prim_inv hb1 with ⟨_, _, rvs, hrvs, hrp⟩
                        rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
                        cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
                        simp [evalPrim] at hrp; subst hrp; subst hr
                        exact DeclInstantiateManyAt.bvarGt i off (by omega)
                      | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
                | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
        | conMiss _ _ _ _ _ _ _ _ hmiss1 hme2 =>
          cases hme2 with
          | conHit m5 _ _ _ _ _ _ vargs _ heq hlen hb =>
            rcases vargs_2 hlen with ⟨f, a, rfl⟩; subst heq
            have hbase : m5 < m := Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4 hm3lt))
            rcases evalN_con_inv hb with ⟨m6, hm6, cvs, hcvs, hr⟩
            rcases evalListN_2_inv hcvs with ⟨mf, ma, hmf, hma, f', a', rfl, hf', ha'⟩
            rcases evalN_global_inv hf' with ⟨mf1, hmf1, fvs, fd, hfvs, hfl, _, hfb⟩
            rw [h0i] at hfl; injection hfl with hfd; subst hfd
            rcases evalListN_4_inv hfvs with ⟨_, _, _, _, _, _, _, _, f1, f2, f3, f4, rfl, hf1, hf2, hf3, hf4⟩
            cases evalN_var_eq hf1 rfl; cases evalN_var_eq hf2 rfl; cases evalN_var_eq hf3 rfl; cases evalN_var_eq hf4 rfl
            rcases evalN_global_inv ha' with ⟨ma1, hma1, avs, ad, havs, hal, _, hab⟩
            rw [h0i] at hal; injection hal with had; subst had
            rcases evalListN_4_inv havs with ⟨_, _, _, _, _, _, _, _, a1, a2, a3, a4, rfl, ha1, ha2, ha3, ha4⟩
            cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl; cases evalN_var_eq ha3 rfl; cases evalN_var_eq ha4 rfl
            subst hr
            exact DeclInstantiateManyAt.app f a f' a' off
              (ih mf1 (Nat.lt_trans hmf1 (Nat.lt_trans hmf (Nat.lt_trans hm6 hbase))) hfb)
              (ih ma1 (Nat.lt_trans hma1 (Nat.lt_trans hma (Nat.lt_trans hm6 hbase))) hab)
          | conMiss _ _ _ _ _ _ _ _ hmiss2 hme3 =>
            cases hme3 with
            | conHit m5 _ _ _ _ _ _ vargs _ heq hlen hb =>
              rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
              have hbase : m5 < m := Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4 hm3lt)))
              rcases evalN_con_inv hb with ⟨m6, hm6, cvs, hcvs, hr⟩
              rcases evalListN_2_inv hcvs with ⟨md, mb, hmd, hmb', d', b', rfl, hd', hb'⟩
              rcases evalN_global_inv hd' with ⟨md1, hmd1, dvs, dd, hdvs, hdl, _, hdb⟩
              rw [h0i] at hdl; injection hdl with hdd; subst hdd
              rcases evalListN_4_inv hdvs with ⟨_, _, _, _, _, _, _, _, d1, d2, d3, d4, rfl, hd1, hd2, hd3, hd4⟩
              cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd2 rfl; cases evalN_var_eq hd3 rfl; cases evalN_var_eq hd4 rfl
              rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
              rw [h0i] at hbl; injection hbl with hbd; subst hbd
              rcases evalListN_4_inv hbvs with ⟨_, _, _, _, _, _, _, _, b1, b2, b3, b4, rfl, hb1, hb2, hb3, hb4⟩
              cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; cases evalN_var_eq hb3 rfl
              rcases evalN_prim_inv hb4 with ⟨_, _, pvs, hpvs, hp⟩
              rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
              cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2; simp [evalPrim] at hp; subst hp
              subst hr
              exact DeclInstantiateManyAt.lam d b d' b' off
                (ih md1 (Nat.lt_trans hmd1 (Nat.lt_trans hmd (Nat.lt_trans hm6 hbase))) hdb)
                (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb' (Nat.lt_trans hm6 hbase))) hbb)
            | conMiss _ _ _ _ _ _ _ _ hmiss3 hme4 =>
              cases hme4 with
              | conHit m5 _ _ _ _ _ _ vargs _ heq hlen hb =>
                rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
                have hbase : m5 < m := Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4 hm3lt))))
                rcases evalN_con_inv hb with ⟨m6, hm6, cvs, hcvs, hr⟩
                rcases evalListN_2_inv hcvs with ⟨md, mb, hmd, hmb', d', b', rfl, hd', hb'⟩
                rcases evalN_global_inv hd' with ⟨md1, hmd1, dvs, dd, hdvs, hdl, _, hdb⟩
                rw [h0i] at hdl; injection hdl with hdd; subst hdd
                rcases evalListN_4_inv hdvs with ⟨_, _, _, _, _, _, _, _, d1, d2, d3, d4, rfl, hd1, hd2, hd3, hd4⟩
                cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd2 rfl; cases evalN_var_eq hd3 rfl; cases evalN_var_eq hd4 rfl
                rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
                rw [h0i] at hbl; injection hbl with hbd; subst hbd
                rcases evalListN_4_inv hbvs with ⟨_, _, _, _, _, _, _, _, b1, b2, b3, b4, rfl, hb1, hb2, hb3, hb4⟩
                cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; cases evalN_var_eq hb3 rfl
                rcases evalN_prim_inv hb4 with ⟨_, _, pvs, hpvs, hp⟩
                rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2; simp [evalPrim] at hp; subst hp
                subst hr
                exact DeclInstantiateManyAt.pi d b d' b' off
                  (ih md1 (Nat.lt_trans hmd1 (Nat.lt_trans hmd (Nat.lt_trans hm6 hbase))) hdb)
                  (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb' (Nat.lt_trans hm6 hbase))) hbb)
              | conMiss _ _ _ _ _ _ _ _ hmiss4 hme5 =>
                cases hme5 with
                | conHit m5 _ _ _ _ _ _ vargs _ heq hlen hb =>
                  rcases vargs_3 hlen with ⟨t, x, b, rfl⟩; subst heq
                  have hbase : m5 < m := Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4 hm3lt)))))
                  rcases evalN_con_inv hb with ⟨m6, hm6, cvs, hcvs, hr⟩
                  rcases evalListN_3_inv hcvs with ⟨mt, mx, mb, hmt, hmx, hmb', t', x', b', rfl, ht', hx', hb'⟩
                  rcases evalN_global_inv ht' with ⟨mt1, hmt1, tvs, td, htvs, htl, _, htb⟩
                  rw [h0i] at htl; injection htl with htd; subst htd
                  rcases evalListN_4_inv htvs with ⟨_, _, _, _, _, _, _, _, t1, t2, t3, t4, rfl, ht1, ht2, ht3, ht4⟩
                  cases evalN_var_eq ht1 rfl; cases evalN_var_eq ht2 rfl; cases evalN_var_eq ht3 rfl; cases evalN_var_eq ht4 rfl
                  rcases evalN_global_inv hx' with ⟨mx1, hmx1, xvs, xd, hxvs, hxl, _, hxb⟩
                  rw [h0i] at hxl; injection hxl with hxd; subst hxd
                  rcases evalListN_4_inv hxvs with ⟨_, _, _, _, _, _, _, _, x1, x2, x3, x4, rfl, hx1, hx2, hx3, hx4⟩
                  cases evalN_var_eq hx1 rfl; cases evalN_var_eq hx2 rfl; cases evalN_var_eq hx3 rfl; cases evalN_var_eq hx4 rfl
                  rcases evalN_global_inv hb' with ⟨mb1, hmb1, bvs, bd, hbvs, hbl, _, hbb⟩
                  rw [h0i] at hbl; injection hbl with hbd; subst hbd
                  rcases evalListN_4_inv hbvs with ⟨_, _, _, _, _, _, _, _, b1, b2, b3, b4, rfl, hb1, hb2, hb3, hb4⟩
                  cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; cases evalN_var_eq hb3 rfl
                  rcases evalN_prim_inv hb4 with ⟨_, _, pvs, hpvs, hp⟩
                  rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                  cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2; simp [evalPrim] at hp; subst hp
                  subst hr
                  exact DeclInstantiateManyAt.letE t x b t' x' b' off
                    (ih mt1 (Nat.lt_trans hmt1 (Nat.lt_trans hmt (Nat.lt_trans hm6 hbase))) htb)
                    (ih mx1 (Nat.lt_trans hmx1 (Nat.lt_trans hmx (Nat.lt_trans hm6 hbase))) hxb)
                    (ih mb1 (Nat.lt_trans hmb1 (Nat.lt_trans hmb' (Nat.lt_trans hm6 hbase))) hbb)
                | conMiss _ _ _ _ _ _ _ _ hmiss5 hme6 =>
                  cases hme6 with
                  | conHit m5 _ _ _ _ _ _ vargs _ heq hlen hb =>
                    rcases vargs_3 hlen with ⟨sn, i, x, rfl⟩; subst heq
                    have hbase : m5 < m := Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4 hm3lt))))))
                    rcases evalN_con_inv hb with ⟨m6, hm6, cvs, hcvs, hr⟩
                    rcases evalListN_3_inv hcvs with ⟨_, _, mx, _, _, hmx, s1, i1, x', rfl, hs1, hi1, hx'⟩
                    cases evalN_var_eq hs1 rfl; cases evalN_var_eq hi1 rfl
                    rcases evalN_global_inv hx' with ⟨mx1, hmx1, xvs, xd, hxvs, hxl, _, hxb⟩
                    rw [h0i] at hxl; injection hxl with hxd; subst hxd
                    rcases evalListN_4_inv hxvs with ⟨_, _, _, _, _, _, _, _, x1, x2, x3, x4, rfl, hx1, hx2, hx3, hx4⟩
                    cases evalN_var_eq hx1 rfl; cases evalN_var_eq hx2 rfl; cases evalN_var_eq hx3 rfl; cases evalN_var_eq hx4 rfl
                    subst hr
                    exact DeclInstantiateManyAt.proj sn i x x' off
                      (ih mx1 (Nat.lt_trans hmx1 (Nat.lt_trans hmx (Nat.lt_trans hm6 hbase))) hxb)
                  | conMiss _ _ _ _ _ _ _ _ hmiss6 hme7 =>
                    cases hme7 with
                    | default _ _ _ _ _ _ hsame =>
                      cases evalN_var_eq hsame rfl
                      exact DeclInstantiateManyAt.other e off
                        (fun i h => hmiss1 [i] h rfl)
                        (fun f a h => hmiss2 [f, a] h rfl)
                        (fun d b h => hmiss3 [d, b] h rfl)
                        (fun d b h => hmiss4 [d, b] h rfl)
                        (fun t x b h => hmiss5 [t, x, b] h rfl)
                        (fun sn i x h => hmiss6 [sn, i, x] h rfl)
      | conMiss _ _ _ _ _ _ _ _ _ hmb3 => cases hmb3

private theorem encodeValList_inj : ∀ {xs ys : List Val}, encodeValList xs = encodeValList ys → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [encodeValList] at h
  | [], _ :: _, h => by simp [encodeValList] at h
  | x :: xs, y :: ys, h => by
    simp [encodeValList] at h
    rw [h.1, encodeValList_inj h.2]

theorem eval_instantiate_many_to_decl {body r : Val} {revArgs : List Val}
    (h : Eval prog [("body", body), ("vals", encodeValList revArgs)] fn_instantiate_many.body (Result.val r)) :
    DeclInstantiateMany body revArgs r := by
  unfold fn_instantiate_many at h; dsimp only at h
  cases h with
  | matchE _ _ _ vv _ hvv hmv =>
    cases eval_var_eq hvv rfl
    cases revArgs with
    | nil =>
      cases hmv with
      | conHit _ _ _ _ _ _ _ _ _ _ hret =>
        cases eval_var_eq hret rfl; exact DeclInstantiateManyAt.nil body 0 rfl
      | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
    | cons v rest =>
      cases hmv with
      | conHit _ _ _ _ _ _ _ _ heq _ _ => simp [encodeValList] at heq
      | conMiss _ _ _ _ _ _ _ _ hmv2 =>
        cases hmv2 with
        | conHit _ _ _ _ _ _ vargs _ heq hlen hrest =>
          rcases vargs_2 hlen with ⟨vv1, vrest1, rfl⟩
          injection heq with _ hargs; injection hargs with hv1 hrest1; subst hv1; injection hrest1 with hrest1'; subst hrest1'
          cases hrest with
          | matchE _ _ _ vr _ hvr hmr =>
            cases eval_var_eq hvr rfl
            cases rest with
            | nil =>
              cases hmr with
              | conHit _ _ _ _ _ _ _ _ _ _ hia =>
                rcases eval_global_inv hia with ⟨vs, d, hvs, hl, _, hb⟩
                have h0 : lookupProg prog "instantiate-at" = some fn_instantiate_at := rfl
                rw [h0] at hl; injection hl with hd; subst hd
                rcases evalList_3_inv hvs with ⟨v1, v2, v3, rfl, h1, h2, h3⟩
                cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl; cases eval_int_eq h3
                exact declInstantiateAt_to_many (eval_instantiate_at_to_decl hb)
              | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
            | cons v2 rest2 =>
              cases hmr with
              | conHit _ _ _ _ _ _ _ _ heq _ _ => simp [encodeValList] at heq
              | conMiss _ _ _ _ _ _ _ _ hmr2 =>
                cases hmr2 with
                | default _ _ _ _ _ hima =>
                  rcases eval_global_inv hima with ⟨vs, d, hvs, hl, _, hb⟩
                  have h0 : lookupProg prog "instantiate-many-at" = some fn_instantiate_many_at := rfl
                  rw [h0] at hl; injection hl with hd; subst hd
                  rcases evalList_4_inv hvs with ⟨v1, v2', v3, v4, rfl, h1, h2, h3, h4⟩
                  cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl; cases eval_int_eq h4
                  rcases eval_global_inv h3 with ⟨lvs, ld, hlvs, hll, _, hlb⟩
                  have h0l : lookupProg prog "length" = some fn_length := rfl
                  rw [h0l] at hll; injection hll with hld; subst hld
                  rcases evalList_1_inv hlvs with ⟨l1, rfl, hl1⟩; cases eval_var_eq hl1 rfl
                  rcases eval_length_to_decl hlb with ⟨xsL, heqL, rfl⟩
                  have hxs := encodeValList_inj heqL; subst hxs
                  exact eval_instantiate_many_at_to_decl hb
        | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [v, encodeValList rest] rfl)

theorem eval_rec_level_subst_to_decl {E Δ : Val} {Γ : CtxData} {c ls subst : Val}
    (h : Eval prog [("s", mkScope E Δ Γ), ("c", c), ("ls", ls)] fn_rec_level_subst.body (Result.val subst)) :
    DeclRecLevelSubst E c ls subst := by
  unfold fn_rec_level_subst at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vl, hvl, hm⟩
  rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hll, _, hlb⟩
  have h0e : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
  rw [h0e] at hll; injection hll with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨se, l2, rfl, hse, hl2⟩
  cases eval_var_eq hl2 rfl
  rcases eval_global_inv hse with ⟨svs, sd, hsvs, hsl, _, hsb⟩
  have h0se : lookupProg prog "scope-env" = some fn_scope_env := rfl
  rw [h0se] at hsl; injection hsl with hsd; subst hsd
  rcases evalList_1_inv hsvs with ⟨s1, rfl, hs1⟩
  cases eval_var_eq hs1 rfl
  unfold fn_scope_env at hsb; dsimp only at hsb
  rcases eval_matchE_inv hsb with ⟨sv, hsv, hms⟩; cases eval_var_eq hsv rfl
  cases hms with
  | conHit _ _ _ _ _ _ _ svargs sheq shlen hseret =>
    rcases vargs_3 shlen with ⟨e0, d0, c0, rfl⟩
    injection sheq with _ hargs; injection hargs with he0 _; subst he0
    cases eval_var_eq hseret rfl
    cases hm with
    | conHit _ _ _ _ _ _ _ vargs heq hlen hlet =>
      rcases vargs_1 hlen with ⟨info, rfl⟩; subst heq
      rcases eval_letE_inv hlet with ⟨us, hus, hif⟩
      rcases eval_global_inv hus with ⟨uvs, ud, huvs, hul, _, hub⟩
      have h0u : lookupProg prog "constant-uparams" = some fn_constant_uparams := rfl
      rw [h0u] at hul; injection hul with hud; subst hud
      rcases evalList_1_inv huvs with ⟨u1, rfl, hu1⟩
      cases eval_var_eq hu1 rfl
      rcases eval_matchE_inv hif with ⟨veq, hveq, hmeq⟩
      rcases eval_prim_inv hveq with ⟨pvs, hpvs, hp⟩
      rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
      rcases eval_global_inv hp1 with ⟨l1vs, l1d, hl1vs, hl1l, _, hl1b⟩
      have h0len : lookupProg prog "length" = some fn_length := rfl
      rw [h0len] at hl1l; injection hl1l with hl1d; subst hl1d
      rcases evalList_1_inv hl1vs with ⟨la1, rfl, hla1⟩; cases eval_var_eq hla1 rfl
      rcases eval_global_inv hp2 with ⟨l2vs, l2d, hl2vs, hl2l, _, hl2b⟩
      rw [h0len] at hl2l; injection hl2l with hl2d; subst hl2d
      rcases evalList_1_inv hl2vs with ⟨la2, rfl, hla2⟩; cases eval_var_eq hla2 rfl
      rcases eval_length_to_decl hl1b with ⟨usL, husL, rfl⟩
      rcases eval_length_to_decl hl2b with ⟨lsL, hlsL, rfl⟩
      simp [evalPrim] at hp; subst hp
      cases hmeq with
      | conHit _ _ _ _ _ _ _ _ heqt _ hzip =>
        have hlenEq : usL.length = lsL.length := by
          unfold boolVal at heqt
          split at heqt
          · rename_i hbeq
            have := eq_of_beq hbeq
            omega
          · simp at heqt
        rcases eval_global_inv hzip with ⟨zvs, zd, hzvs, hzl, _, hzb⟩
        have h0z : lookupProg prog "zip-pairs" = some fn_zip_pairs := rfl
        rw [h0z] at hzl; injection hzl with hzd; subst hzd
        rcases evalList_2_inv hzvs with ⟨z1, z2, rfl, hz1, hz2⟩
        cases eval_var_eq hz1 rfl; cases eval_var_eq hz2 rfl
        subst husL; subst hlsL
        exact ⟨info, encodeValList usL, usL, lsL, eval_env_lookup_some_to_decl hlb,
          eval_const_uparams_to_decl hub, rfl, rfl, hlenEq, eval_zip_pairs_to_decl hlenEq hzb⟩
      | conMiss _ _ _ _ _ _ _ _ hmeq2 =>
        cases hmeq2 with
        | conHit _ _ _ _ _ _ _ _ _ _ habort => cases habort
        | conMiss _ _ _ _ _ _ _ _ hmeq3 => cases hmeq3
    | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2
  | conMiss _ _ _ _ _ _ _ hmiss _ =>
    exact absurd rfl (hmiss [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]] rfl)

private theorem vargs_7 {vs : List Val} (h : 7 = vs.length) :
    ∃ v1 v2 v3 v4 v5 v6 v7, vs = [v1, v2, v3, v4, v5, v6, v7] := by
  match vs, h with
  | [v1, v2, v3, v4, v5, v6, v7], _ => exact ⟨v1, v2, v3, v4, v5, v6, v7, rfl⟩

theorem eval_projectable_to_decl {E name k cinfo : Val}
    (h : Eval prog [("env", E), ("name", name)] fn_projectable_p.body
      (Result.val (Val.con "Some" [Val.con "MkPair" [k, cinfo]]))) :
    DeclProjectable E name k cinfo := by
  unfold fn_projectable_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vlk, hvlk, hmlk⟩
  rcases eval_global_inv hvlk with ⟨lvs, ld, hlvs, hll, _, hlb⟩
  have h0lk : lookupProg prog "lookup-kind" = some fn_lookup_kind := rfl
  rw [h0lk] at hll; injection hll with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
  cases eval_var_eq hl1 rfl; cases eval_var_eq hl2 rfl
  cases hmlk with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hmk =>
    rcases vargs_1 hlen with ⟨k0, rfl⟩; subst heq
    rcases eval_matchE_inv hmk with ⟨vk, hvk, hmk'⟩; cases eval_var_eq hvk rfl
    cases hmk' with
    | conHit _ _ _ _ _ _ _ ivargs iheq ihlen hmc =>
      rcases vargs_7 ihlen with ⟨p, nidx, all, ctors, isRec, isRefl, lvl, rfl⟩; subst iheq
      rcases eval_letE_inv hmc with ⟨vallow, _, hmc'⟩
      rcases eval_matchE_inv hmc' with ⟨vct, hvct, hmct⟩; cases eval_var_eq hvct rfl
      cases hmct with
      | conHit _ _ _ _ _ _ _ cvargs cheq chlen hif =>
        rcases vargs_2 chlen with ⟨cname, rest, rfl⟩; subst cheq
        rcases eval_matchE_inv hif with ⟨vand, hvand, hmand⟩
        cases hmand with
        | conHit _ _ _ _ _ _ _ _ heqt _ hlook =>
          rcases eval_matchE_inv hvand with ⟨va', hva', hma'⟩; cases eval_var_eq hva' rfl
          cases hma' with
          | conHit _ _ _ _ _ _ _ _ _ _ hvand2 =>
            rcases eval_matchE_inv hvand2 with ⟨veq0, hveq0, hmeq0⟩
            rcases eval_prim_inv hveq0 with ⟨pvs, hpvs, hp⟩
            rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
            cases eval_var_eq hp1 rfl; cases eval_int_eq hp2
            cases nidx with
            | con _ _ => simp [evalPrim, typeError] at hp
            | closure _ _ _ => simp [evalPrim, typeError] at hp
            | int ni =>
              simp [evalPrim] at hp; subst hp
              cases hmeq0 with
              | conHit _ _ _ _ _ _ _ _ heq0 _ heqr =>
                have hni : ni = 0 := by
                  unfold boolVal at heq0
                  split at heq0
                  · exact eq_of_beq (by assumption)
                  · simp at heq0
                subst hni
                rcases eval_prim_inv heqr with ⟨rvs, hrvs, hrp⟩
                rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
                cases eval_var_eq hr1 rfl
                rcases eval_con_inv hr2 with ⟨nvs, hnvs, hrnil⟩
                rw [evalList_0_inv hnvs] at hrnil; subst hrnil
                simp [evalPrim] at hrp
                have hrest : rest = Val.con "Nil" [] := by
                  cases hval : valEq rest (Val.con "Nil" []) with
                  | none => simp [hval, typeError] at hrp
                  | some eq =>
                    simp [hval] at hrp; subst hrp
                    cases eq with
                    | true => exact O_LVL_1.valEq_eq_some_true _ _ hval
                    | false => simp [boolVal] at heqt
                subst hrest
                rcases eval_matchE_inv hlook with ⟨vel, hvel, hmel⟩
                rcases eval_global_inv hvel with ⟨evs, ed, hevs, hel, _, heb⟩
                have h0el : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
                rw [h0el] at hel; injection hel with hed; subst hed
                rcases evalList_2_inv hevs with ⟨e1, e2, rfl, he1, he2⟩
                cases eval_var_eq he1 rfl; cases eval_var_eq he2 rfl
                cases hmel with
                | conHit _ _ _ _ _ _ _ evargs eheq ehlen hck =>
                  rcases vargs_1 ehlen with ⟨ci0, rfl⟩; subst eheq
                  rcases eval_matchE_inv hck with ⟨vck, hvck, hmck⟩
                  rcases eval_global_inv hvck with ⟨ckvs, ckd, hckvs, hckl, _, hckb⟩
                  have h0ck : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
                  rw [h0ck] at hckl; injection hckl with hckd; subst hckd
                  rcases evalList_1_inv hckvs with ⟨ck1, rfl, hck1⟩; cases eval_var_eq hck1 rfl
                  cases hmck with
                  | conHit _ _ _ _ _ _ _ ckvargs ckheq ckhlen hret =>
                    rcases vargs_4 ckhlen with ⟨i, ci, np, nf, rfl⟩; subst ckheq
                    rcases eval_con_inv hret with ⟨svs, hsvs, hsr⟩
                    rcases evalList_1_inv hsvs with ⟨sp, rfl, hsp⟩
                    rcases eval_con_inv hsp with ⟨pvs', hpvs', hpr⟩
                    rcases evalList_2_inv hpvs' with ⟨pa, pb, rfl, hpa, hpb⟩
                    cases eval_var_eq hpa rfl; cases eval_var_eq hpb rfl
                    subst hpr
                    injection hsr with _ hsargs; injection hsargs with hpair
                    injection hpair with _ hpargs; injection hpargs with hk' hci'
                    injection hci' with hci''
                    subst hk'; subst hci''
                    exact ⟨p, all, cname, isRec, isRefl, lvl, i, ci, np, nf, rfl,
                      eval_lookup_kind_to_decl hlb,
                      eval_env_lookup_some_to_decl heb,
                      eval_const_kind_to_decl hckb⟩
                  | conMiss _ _ _ _ _ _ _ _ hmck2 =>
                    cases hmck2 with
                    | default _ _ _ _ _ hnone =>
                      rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
                | conMiss _ _ _ _ _ _ _ _ hmel2 =>
                  cases hmel2 with
                  | conHit _ _ _ _ _ _ _ _ _ _ hnone =>
                    rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
                  | conMiss _ _ _ _ _ _ _ _ hmel3 => cases hmel3
              | conMiss _ _ _ _ _ _ _ _ hmeq0' =>
                cases hmeq0' with
                | conHit _ _ _ _ _ _ _ _ _ _ hf =>
                  rcases eval_con_inv hf with ⟨_, _, hcon⟩; rw [hcon] at heqt; simp at heqt
                | conMiss _ _ _ _ _ _ _ _ hmeq0'' => cases hmeq0''
          | conMiss _ _ _ _ _ _ _ _ hma2 =>
            cases hma2 with
            | conHit _ _ _ _ _ _ _ _ _ _ hf =>
              rcases eval_con_inv hf with ⟨_, _, hcon⟩; rw [hcon] at heqt; simp at heqt
            | conMiss _ _ _ _ _ _ _ _ hma3 => cases hma3
        | conMiss _ _ _ _ _ _ _ _ hmand2 =>
          cases hmand2 with
          | conHit _ _ _ _ _ _ _ _ _ _ hnone =>
            rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
          | conMiss _ _ _ _ _ _ _ _ hmand3 => cases hmand3
      | conMiss _ _ _ _ _ _ _ _ hmct2 =>
        cases hmct2 with
        | default _ _ _ _ _ hnone =>
          rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
    | conMiss _ _ _ _ _ _ _ _ hmk2 =>
      cases hmk2 with
      | default _ _ _ _ _ hnone =>
        rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
  | conMiss _ _ _ _ _ _ _ _ hmlk2 =>
    cases hmlk2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hnone =>
      rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
    | conMiss _ _ _ _ _ _ _ _ hmlk3 => cases hmlk3

theorem eval_structure_like_to_decl {E name k cinfo : Val}
    (h : Eval prog [("env", E), ("name", name)] fn_structure_like_p.body
      (Result.val (Val.con "Some" [Val.con "MkPair" [k, cinfo]]))) :
    DeclStructureLike E name k cinfo := by
  unfold fn_structure_like_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vp, hvp, hmp⟩
  rcases eval_global_inv hvp with ⟨pvs, pd, hpvs, hpl, _, hpb⟩
  have h0p : lookupProg prog "projectable?" = some fn_projectable_p := rfl
  rw [h0p] at hpl; injection hpl with hpd; subst hpd
  rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
  cases eval_var_eq hp1 rfl; cases eval_var_eq hp2 rfl
  cases hmp with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hmpair =>
    rcases vargs_1 hlen with ⟨pair, rfl⟩; subst heq
    rcases eval_matchE_inv hmpair with ⟨vpr, hvpr, hmpr⟩; cases eval_var_eq hvpr rfl
    cases hmpr with
    | conHit _ _ _ _ _ _ _ pvargs pheq phlen hmk =>
      rcases vargs_2 phlen with ⟨k0, ci0, rfl⟩; subst pheq
      rcases eval_matchE_inv hmk with ⟨vk, hvk, hmk'⟩; cases eval_var_eq hvk rfl
      cases hmk' with
      | conHit _ _ _ _ _ _ _ ivargs iheq ihlen hif =>
        rcases vargs_7 ihlen with ⟨p, nidx, all, ctors, isRec, isRefl, lvl, rfl⟩; subst iheq
        rcases eval_letE_inv hif with ⟨vallow, _, hif'⟩
        rcases eval_matchE_inv hif' with ⟨vor, hvor, hmor⟩
        cases hmor with
        | conHit _ _ _ _ _ _ _ _ _ _ hnone =>
          rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
        | conMiss _ _ _ _ _ _ _ _ hmor2 =>
          cases hmor2 with
          | conHit _ _ _ _ _ _ _ fvargs fheq fhlen hsome =>
            rw [vargs_0 fhlen] at fheq; subst fheq
            rcases eval_matchE_inv hvor with ⟨vir, hvir, hmir⟩; cases eval_var_eq hvir rfl
            cases hmir with
            | conHit _ _ _ _ _ _ _ _ _ _ ht =>
              rcases eval_con_inv ht with ⟨_, _, hcon⟩; simp at hcon
            | conMiss _ _ _ _ _ _ _ _ hmir2 =>
              cases hmir2 with
              | conHit _ _ _ _ _ _ _ irargs irheq irhlen _ =>
                rw [vargs_0 irhlen] at irheq; subst irheq
                rcases eval_con_inv hsome with ⟨svs, hsvs, hsr⟩
                rcases evalList_1_inv hsvs with ⟨s1, rfl, hs1⟩
                cases eval_var_eq hs1 rfl
                injection hsr with _ hsargs; injection hsargs with hpair
                injection hpair with _ hpargs; injection hpargs with hk' hci'
                injection hci' with hci''
                subst hk'; subst hci''
                have hproj := eval_projectable_to_decl hpb
                rcases hproj with ⟨p', all', cname', isRec', isRefl', lvl', i, ci, np, nf, hkeq, hlk, hel, hck⟩
                injection hkeq with _ hkargs
                injection hkargs with hp' hkargs1
                injection hkargs1 with hnidx hkargs2
                injection hkargs2 with hall' hkargs3
                injection hkargs3 with hctors hkargs4
                injection hkargs4 with hisRec hkargs5
                injection hkargs5 with hisRefl hkargs6
                injection hkargs6 with hlvl'
                subst hp'; subst hnidx; subst hall'; subst hctors; subst hisRec; subst hisRefl; subst hlvl'
                exact ⟨p, all, cname', isRefl, lvl, rfl,
                  ⟨p, all, cname', Val.con "False" [], isRefl, lvl, i, ci, np, nf, rfl, hlk, hel, hck⟩⟩
              | conMiss _ _ _ _ _ _ _ _ hmir3 => cases hmir3
          | conMiss _ _ _ _ _ _ _ _ hmor3 => cases hmor3
      | conMiss _ _ _ _ _ _ _ _ hmk2 => cases hmk2
    | conMiss _ _ _ _ _ _ _ _ hmpr2 => cases hmpr2
  | conMiss _ _ _ _ _ _ _ _ hmp2 =>
    cases hmp2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hnone =>
      rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
    | conMiss _ _ _ _ _ _ _ _ hmp3 => cases hmp3

theorem eval_inductive_prop_to_decl {E name ls : Val}
    (h : Eval prog [("env", E), ("name", name), ("ls", ls)] fn_inductive_prop_p.body
      (Result.val (Val.con "True" []))) :
    DeclInductiveProp E name ls := by
  unfold fn_inductive_prop_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vel, hvel, hmel⟩
  rcases eval_global_inv hvel with ⟨evs, ed, hevs, hel, _, heb⟩
  have h0el : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
  rw [h0el] at hel; injection hel with hed; subst hed
  rcases evalList_2_inv hevs with ⟨e1, e2, rfl, he1, he2⟩
  cases eval_var_eq he1 rfl; cases eval_var_eq he2 rfl
  cases hmel with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hck =>
    rcases vargs_1 hlen with ⟨c, rfl⟩; subst heq
    rcases eval_matchE_inv hck with ⟨vck, hvck, hmck⟩
    rcases eval_global_inv hvck with ⟨ckvs, ckd, hckvs, hckl, _, hckb⟩
    have h0ck : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
    rw [h0ck] at hckl; injection hckl with hckd; subst hckd
    rcases evalList_1_inv hckvs with ⟨ck1, rfl, hck1⟩; cases eval_var_eq hck1 rfl
    cases hmck with
    | conHit _ _ _ _ _ _ _ ivargs iheq ihlen hif =>
      rcases vargs_7 ihlen with ⟨p, nidx, all, ctors, isRec, isRefl, lvl, rfl⟩; subst iheq
      rcases eval_matchE_inv hif with ⟨veq, hveq, hmeq⟩
      rcases eval_prim_inv hveq with ⟨pvs, hpvs, hp⟩
      rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
      have h0len : lookupProg prog "length" = some fn_length := rfl
      rcases eval_global_inv hp1 with ⟨l1vs, l1d, hl1vs, hl1l, _, hl1b⟩
      rw [h0len] at hl1l; injection hl1l with hl1d; subst hl1d
      rcases evalList_1_inv hl1vs with ⟨la1, rfl, hla1⟩; cases eval_var_eq hla1 rfl
      rcases eval_global_inv hp2 with ⟨l2vs, l2d, hl2vs, hl2l, _, hl2b⟩
      rw [h0len] at hl2l; injection hl2l with hl2d; subst hl2d
      rcases evalList_1_inv hl2vs with ⟨us, rfl, hus⟩
      rcases eval_global_inv hus with ⟨uvs, ud, huvs, hul, _, hub⟩
      have h0u : lookupProg prog "constant-uparams" = some fn_constant_uparams := rfl
      rw [h0u] at hul; injection hul with hud; subst hud
      rcases evalList_1_inv huvs with ⟨u1, rfl, hu1⟩; cases eval_var_eq hu1 rfl
      rcases eval_length_to_decl hl1b with ⟨lsL, hlsL, rfl⟩
      rcases eval_length_to_decl hl2b with ⟨usL, husL, rfl⟩
      simp [evalPrim] at hp; subst hp
      cases hmeq with
      | conHit _ _ _ _ _ _ _ _ heqt _ hle =>
        have hlenEq : usL.length = lsL.length := by
          unfold boolVal at heqt
          split at heqt
          · rename_i hbeq
            have := eq_of_beq hbeq
            omega
          · simp at heqt
        rcases eval_global_inv hle with ⟨levs, led, hlevs, hlel, _, hleb⟩
        have h0le : lookupProg prog "level-equiv" = some fn_level_equiv := rfl
        rw [h0le] at hlel; injection hlel with hled; subst hled
        rcases evalList_2_inv hlevs with ⟨lvlInst, z0, rfl, hlvlInst, hz0⟩
        rcases eval_con_inv hz0 with ⟨nvs, hnvs, hzr⟩
        rw [evalList_0_inv hnvs] at hzr; subst hzr
        rcases eval_global_inv hlvlInst with ⟨ivs, id, hivs, hil, _, hib⟩
        have h0li : lookupProg prog "level-instantiate" = some fn_level_instantiate := rfl
        rw [h0li] at hil; injection hil with hid; subst hid
        rcases evalList_2_inv hivs with ⟨il1, subst, rfl, hil1, hsubst⟩
        cases eval_var_eq hil1 rfl
        rcases eval_global_inv hsubst with ⟨zvs, zd, hzvs, hzl, _, hzb⟩
        have h0z : lookupProg prog "zip-pairs" = some fn_zip_pairs := rfl
        rw [h0z] at hzl; injection hzl with hzd; subst hzd
        rcases evalList_2_inv hzvs with ⟨us2, z2, rfl, hus2, hz2⟩
        cases eval_var_eq hz2 rfl
        rcases eval_global_inv hus2 with ⟨u2vs, u2d, hu2vs, hu2l, _, hu2b⟩
        rw [h0u] at hu2l; injection hu2l with hu2d; subst hu2d
        rcases evalList_1_inv hu2vs with ⟨u2a, rfl, hu2a⟩; cases eval_var_eq hu2a rfl
        have husEq : us = us2 := by
          have := O_END_TO_END.eval_det hub hu2b
          injection this
        subst husEq; subst husL; subst hlsL
        exact ⟨c, encodeValList usL, usL, lsL, p, nidx, all, ctors, isRec, isRefl, lvl, subst, lvlInst,
          eval_env_lookup_some_to_decl heb,
          eval_const_kind_to_decl hckb,
          eval_const_uparams_to_decl hub,
          rfl, rfl, hlenEq,
          eval_zip_pairs_to_decl hlenEq hzb,
          eval_level_inst_to_decl hib,
          eval_level_equiv_to_decl hleb⟩
      | conMiss _ _ _ _ _ _ _ _ hmeq2 =>
        cases hmeq2 with
        | conHit _ _ _ _ _ _ _ _ _ _ habort => cases habort
        | conMiss _ _ _ _ _ _ _ _ hmeq3 => cases hmeq3
    | conMiss _ _ _ _ _ _ _ _ hmck2 => cases hmck2
  | conMiss _ _ _ _ _ _ _ _ hmel2 => cases hmel2

theorem eval_const_name_to_decl {c n : Val}
    (h : Eval prog [("c", c)] fn_constant_name.body (Result.val n)) :
    DeclConstName c n := by
  unfold fn_constant_name at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hret =>
    rcases vargs_9 hlen with ⟨n0, k, us, ty, v, hh, hint, ax, ok, rfl⟩; subst heq
    cases eval_var_eq hret rfl; exact ⟨k, us, ty, v, hh, hint, ax, ok, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2

/-! ### 3. Concrete Instantiation of `O_CORE.TypeTheory Lean4Lisp.Kernel.prog` -/

theorem projArgsRel_to_decl {E Δ : Val} {Γ : CtxData} {ctype : Val} {args : List Val} {res : Val}
    (h : O_CORE.ProjArgsRel prog DeclDefEq E Δ Γ ctype args res) :
    DeclProjArgsRel E Δ Γ ctype args res := by
  induction h with
  | nil ctype => exact DeclProjArgsRel.nil E Δ Γ ctype
  | cons hde hinst _ ih =>
    exact DeclProjArgsRel.cons hde (eval_instantiate_to_decl hinst) ih

theorem projFieldsRel_to_decl {E Δ : Val} {Γ : CtxData} {sn x : Val} {isProp : Bool}
    {j i : Int} {r res : Val}
    (h : O_CORE.ProjFieldsRel prog DeclHasType DeclDefEq E Δ Γ sn x isProp j i r res) :
    DeclProjFieldsRel E Δ Γ sn x isProp j i r res := by
  induction h with
  | @step j i r d b next res hlt hpi hprop hinst _ ih =>
    cases isProp with
    | false =>
      exact DeclProjFieldsRel.stepNonProp hlt hpi (eval_instantiate_to_decl hinst) ih
    | true =>
      rcases hprop rfl with hbv | ⟨td, u, hd, htd, hlu⟩
      · exact DeclProjFieldsRel.stepPropUnused hlt hpi
          (eval_bvars_below_true_to_decl hbv) (eval_instantiate_to_decl hinst) ih
      · exact DeclProjFieldsRel.stepPropUsed hlt hpi hd htd
          (eval_level_equiv_to_decl hlu) (eval_instantiate_to_decl hinst) ih
  | @stop j i r d b hnlt hpi hprop =>
    cases isProp with
    | false =>
      exact DeclProjFieldsRel.stopNonProp hnlt hpi
    | true =>
      rcases hprop rfl with ⟨td, u, hd, htd, hlu⟩
      exact DeclProjFieldsRel.stopProp hnlt hpi hd htd (eval_level_equiv_to_decl hlu)

private theorem eval_structure_like_some_pair {E name pair : Val}
    (h : Eval prog [("env", E), ("name", name)] fn_structure_like_p.body
      (Result.val (Val.con "Some" [pair]))) :
    ∃ k cinfo, pair = Val.con "MkPair" [k, cinfo] := by
  unfold fn_structure_like_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vp, hvp, hmp⟩
  cases hmp with
  | conHit _ _ _ _ _ _ _ vargs heq hlen' hmpair =>
    rcases vargs_1 hlen' with ⟨pr, rfl⟩; subst heq
    rcases eval_matchE_inv hmpair with ⟨vpr, hvpr, hmpr⟩; cases eval_var_eq hvpr rfl
    cases hmpr with
    | conHit _ _ _ _ _ _ _ pvargs pheq phlen hmk =>
      rcases vargs_2 phlen with ⟨k0, ci0, rfl⟩; subst pheq
      rcases eval_matchE_inv hmk with ⟨vk, hvk, hmk'⟩; cases eval_var_eq hvk rfl
      cases hmk' with
      | conHit _ _ _ _ _ _ _ ivargs iheq ihlen hif =>
        rcases vargs_7 ihlen with ⟨p, nidx, all, ctors, isRec, isRefl, lvl, rfl⟩; subst iheq
        rcases eval_letE_inv hif with ⟨vallow, _, hif'⟩
        rcases eval_matchE_inv hif' with ⟨vor, hvor, hmor⟩
        cases hmor with
        | conHit _ _ _ _ _ _ _ _ _ _ hnone =>
          rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
        | conMiss _ _ _ _ _ _ _ _ hmor2 =>
          cases hmor2 with
          | conHit _ _ _ _ _ _ _ _ _ _ hsome =>
            rcases eval_con_inv hsome with ⟨svs, hsvs, hsr⟩
            rcases evalList_1_inv hsvs with ⟨s1, rfl, hs1⟩
            cases eval_var_eq hs1 rfl
            injection hsr with _ hsargs; injection hsargs with hpeq
            exact ⟨_, _, hpeq⟩
          | conMiss _ _ _ _ _ _ _ _ hmor3 => cases hmor3
      | conMiss _ _ _ _ _ _ _ _ hmk2 => cases hmk2
    | conMiss _ _ _ _ _ _ _ _ hmpr2 => cases hmpr2
  | conMiss _ _ _ _ _ _ _ _ hmp2 =>
    cases hmp2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hnone =>
      rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
    | conMiss _ _ _ _ _ _ _ _ hmp3 => cases hmp3

theorem piEtaRel_to_decl {E Δ : Val} {Γ : CtxData} {rty oty f g : Val}
    (h : O_CORE.PiEtaRel prog DeclDefEq E Δ Γ rty oty f g) :
    DeclPiEtaRel E Δ Γ rty oty f g := by
  induction h with
  | base hde => exact DeclPiEtaRel.base hde
  | step hrty hoty hdom hobf hobg _ ih =>
    exact DeclPiEtaRel.step hrty hoty hdom (eval_open_body_to_decl hobf) (eval_open_body_to_decl hobg) ih

theorem etaStructPartialRel_to_decl {E Δ sname c ls : Val} {np nf : Int} {Γ : CtxData}
    {ty x : Val} {targs : List Val}
    (h : O_CORE.EtaStructPartialRel prog DeclDefEq E Δ sname c ls np nf Γ ty x targs) :
    DeclEtaStructPartialRel E Δ sname c ls np nf Γ ty x targs := by
  induction h with
  | zero hlen hprojs => exact DeclEtaStructPartialRel.zero hlen hprojs
  | step hlt hpi hob _ ih =>
    exact DeclEtaStructPartialRel.step hlt hpi (eval_open_body_to_decl hob) ih

theorem unitLikeTypeRel_to_decl {E Δ : Val} {Γ : CtxData} {ty : Val}
    (h : O_CORE.UnitLikeTypeRel prog DeclHasType DeclDefEq E Δ Γ ty) :
    DeclUnitLikeTypeRel E Δ Γ ty :=
  @O_CORE.UnitLikeTypeRel.rec prog DeclHasType DeclDefEq E Δ
    (fun Γ ty _ => DeclUnitLikeTypeRel E Δ Γ ty)
    (fun Γ j nf r _ => DeclUnitLikeFieldsRel E Δ Γ j nf r)
    (fun hpi hob _ ih => DeclUnitLikeTypeRel.pi hpi (eval_open_body_to_decl hob) ih)
    (fun hty hw hsl hnf =>
      DeclUnitLikeTypeRel.structZero hty hw
        (eval_structure_like_to_decl hsl) (eval_ctor_num_fields_to_decl hnf))
    (fun hty hw hsl hnf hlen hcus hls hcus' hll hcty hzip hinst hpa _ ih => by
      subst hls; subst hcus'
      exact DeclUnitLikeTypeRel.structFields hty hw
        (eval_structure_like_to_decl hsl) (eval_ctor_num_fields_to_decl hnf) hlen
        (eval_const_uparams_to_decl hcus) rfl rfl hll
        (eval_const_type_to_decl hcty) (eval_zip_pairs_to_decl hll.symm hzip)
        (eval_instantiate_levels_to_decl hinst) (projArgsRel_to_decl hpa) ih)
    (fun hnlt => DeclUnitLikeFieldsRel.done hnlt)
    (fun hlt hpi hd htd hlu hob _ ih =>
      DeclUnitLikeFieldsRel.stepProp hlt hpi hd htd (eval_level_equiv_to_decl hlu)
        (eval_open_body_to_decl hob) ih)
    (fun hlt hpi _ hob _ ihd ihf =>
      DeclUnitLikeFieldsRel.stepUnit hlt hpi ihd (eval_open_body_to_decl hob) ihf)
    Γ ty h

/-- **Concrete `O_CORE.TypeTheory Lean4Lisp.Kernel.prog`** instantiated directly against
    the `KC.Eval`-free declarative Lean 4 type theory (`DeclTT.lean`). -/
def declTypeTheory : O_CORE.TypeTheory prog where
  HasType := DeclHasType
  DefEq   := DeclDefEq
  Reduces := DeclReduces
  weaken_hastype := fun hpre h => DeclHasType.weaken hpre h
  weaken_defeq   := fun hpre h => DeclDefEq.weaken hpre h
  defeq_refl       := DeclDefEq.c_refl
  defeq_symm       := fun h => DeclDefEq.c_symm h
  defeq_trans      := fun h1 h2 => DeclDefEq.c_trans h1 h2
  defeq_of_reduces := fun h => DeclDefEq.c_red h
  r_beta := fun h => DeclReduces.r_beta (eval_instantiate_to_decl h)
  r_beta_many := fun hlen hcl him =>
    DeclReduces.r_beta_many hlen (fun a ha => eval_bvars_below_true_to_decl (hcl a ha))
      (eval_instantiate_many_to_decl him)
  r_zeta := fun h => DeclReduces.r_zeta (eval_instantiate_to_decl h)
  r_zeta_fvar := fun h => DeclReduces.r_zeta_fvar h
  r_delta := fun hel hunf hus hv hls hus' hlen hzip hinst => by
    subst hls; subst hus'
    exact DeclReduces.r_delta (eval_env_lookup_some_to_decl hel) (eval_unfolds_to_decl hunf)
      (eval_const_uparams_to_decl hus) (eval_const_value_to_decl hv)
      rfl rfl hlen (eval_zip_pairs_to_decl hlen.symm hzip) (eval_instantiate_levels_to_decl hinst)
  r_proj := fun hlk hlen hlt hge hget =>
    DeclReduces.r_proj (eval_lookup_kind_to_decl hlk) hlen hlt hge hget
  r_iota_k := fun hm hmt hmty hlk hnp hkt hktm =>
    DeclDefEq.r_iota_k hm hmt hmty (eval_lookup_kind_to_decl hlk) hnp hkt hktm
  r_iota_eta := fun hsl hm hmt hmty hplen _ hcn hnf hpl =>
    DeclDefEq.r_iota_eta (eval_structure_like_to_decl hsl) hm hmt hmty hplen
      (eval_const_name_to_decl hcn) (eval_ctor_num_fields_to_decl hnf) (eval_proj_list_to_decl hpl)
  r_iota := fun {E Δ Γ c ls induct cn cls rules kflag rhs subst rhsInst np nidx nmot nmin nf cnp args margs m}
      hlk hge hlt hget hm hfr hcnp hmlen hsubst hinst => by
    have hfr' : DeclFindRule cn rules (some (Val.con "Rule" [cn, Val.int nf, rhs])) := by
      rcases eval_find_rule_to_decl hfr with ⟨hcon, _⟩ | ⟨nf', rhs', hcon, hd⟩
      · simp at hcon
      · injection hcon with _ hargs; injection hargs with hrule
        injection hrule with _ hrargs; injection hrargs with _ hrargs2
        injection hrargs2 with hnf hrargs3; injection hrargs3 with hrhs
        subst hnf; subst hrhs; exact hd
    exact DeclReduces.r_iota (eval_lookup_kind_to_decl hlk) hge hlt hget hm
      hfr' (eval_ctor_num_params_to_decl hcnp) hmlen
      (eval_rec_level_subst_to_decl hsubst) (eval_instantiate_levels_to_decl hinst)
  r_quot := fun hlk hq hlt hgetm hgetf hm hlkc hmlen hgeta =>
    DeclReduces.r_quot (eval_lookup_kind_to_decl hlk) hq hlt hgetm hgetf hm
      (eval_lookup_kind_to_decl hlkc) hmlen hgeta
  c_sort := fun h => DeclDefEq.c_sort (eval_level_equiv_to_decl h)
  c_const := fun h => DeclDefEq.c_const (eval_levels_equiv_to_decl h)
  c_app := fun hf ha => DeclDefEq.c_app hf ha
  c_lam := fun hd hoa hob hb =>
    DeclDefEq.c_lam hd (eval_open_body_to_decl hoa) (eval_open_body_to_decl hob) hb
  c_pi := fun hd hoa hob hb =>
    DeclDefEq.c_pi hd (eval_open_body_to_decl hoa) (eval_open_body_to_decl hob) hb
  c_proj := fun hx => DeclDefEq.c_proj hx
  c_proof_irrel := fun ha hta htta hlu hb htb =>
    DeclDefEq.c_proof_irrel ha hta htta (eval_level_equiv_to_decl hlu) hb htb
  c_eta := fun hf hft hda hoa hob hb =>
    DeclDefEq.c_eta hf hft hda (eval_open_body_to_decl hoa) (eval_open_body_to_decl hob) hb
  c_eta_struct := fun {E Δ Γ x t c ls sname cidx pair tt ty tx np nf args} ht hlk hsl hlen htt hty _ htx htxy hprojs => by
    rcases eval_structure_like_some_pair hsl with ⟨k0, ci0, hp⟩
    rw [hp] at hsl
    exact DeclDefEq.c_eta_struct ht (eval_lookup_kind_to_decl hlk)
      (eval_structure_like_to_decl hsl) hlen htt hty htx htxy hprojs
  c_unit := fun ha hta htaeq hsl hnf hb htab =>
    DeclDefEq.c_unit ha hta htaeq (eval_structure_like_to_decl hsl)
      (eval_ctor_num_fields_to_decl hnf) hb htab
  c_eta_pi := fun hf hg hrel =>
    DeclDefEq.c_eta_pi hf hg (piEtaRel_to_decl hrel)
  c_eta_struct_partial := fun {E Δ Γ x t c ls sname cidx pair ty tx np nf args} ht hlk hsl hlt htt htx htxy hrel => by
    rcases eval_structure_like_some_pair hsl with ⟨k0, ci0, hp⟩
    rw [hp] at hsl
    exact DeclDefEq.c_eta_struct_partial ht (eval_lookup_kind_to_decl hlk)
      (eval_structure_like_to_decl hsl) hlt htt htx htxy (etaStructPartialRel_to_decl hrel)
  c_unit_like := fun ha hty hb htab =>
    DeclDefEq.c_unit_like ha (unitLikeTypeRel_to_decl hty) hb htab
  t_var := fun hlk h => DeclHasType.t_var hlk h
  t_sort := fun h => DeclHasType.t_sort (eval_well_scoped_to_decl h)
  t_const := fun hel hus hty hls hus' hlen hws hzip hinst => by
    subst hls; subst hus'
    exact DeclHasType.t_const (eval_env_lookup_some_to_decl hel)
      (eval_const_uparams_to_decl hus) (eval_const_type_to_decl hty)
      rfl rfl hlen (fun l hl => eval_well_scoped_to_decl (hws l hl))
      (eval_zip_pairs_to_decl hlen.symm hzip) (eval_instantiate_levels_to_decl hinst)
  t_pi := fun hd hdt hob hbt hbts =>
    DeclHasType.t_pi hd hdt (eval_open_body_to_decl hob) hbt hbts
  t_lam := fun hd hdt hob hbt habs =>
    DeclHasType.t_lam hd hdt (eval_open_body_to_decl hob) hbt (eval_abstract_to_decl habs)
  t_app := fun hf hft ha hdom hinst =>
    DeclHasType.t_app hf hft ha hdom (eval_instantiate_to_decl hinst)
  t_let := fun ht htt hv htv hob hbt habs hinst =>
    DeclHasType.t_let ht htt hv htv (eval_open_body_to_decl hob) hbt
      (eval_abstract_to_decl habs) (eval_instantiate_to_decl hinst)
  t_proj := fun hx hxt hst hproj hplen hnf hilt hcus hls hcus' hlen hcty hzip hinst hpa hpf => by
    subst hls; subst hcus'
    exact DeclHasType.t_proj hx hxt hst (eval_projectable_to_decl hproj) hplen
      (eval_ctor_num_fields_to_decl hnf) hilt (eval_const_uparams_to_decl hcus)
      rfl rfl hlen (eval_const_type_to_decl hcty)
      (eval_zip_pairs_to_decl hlen.symm hzip) (eval_instantiate_levels_to_decl hinst)
      (projArgsRel_to_decl hpa) (projFieldsRel_to_decl hpf)
  t_conv := fun he hde => DeclHasType.t_conv he hde

/-! ### 4. `ENC-1` Literal Well-Formedness (`SafeVal`) Preservation on `KCModel.prog` -/

def isForbiddenFn (g : String) : Bool :=
  g == "byte-array-op-valid?" ||
  g == "check-declaration" || g == "fix-equation-holds?" || g == "fuel-equation-holds?" ||
  g == "g-bw" || g == "g-gcd" || g == "make-constant" || g == "natop-equations-hold?" ||
  g == "natop-valid?" || g == "rd-expr" || g == "rd-expr-record" || g == "rd-index-record" ||
  g == "rd-record" || g == "read-export" || g == "read-lines" || g == "t-dec-eq-nat" ||
  g == "t-lit" || g == "zero-unless"

def isSpecialLitFn (g : String) : Bool :=
  g == "nat-lit-expand" || g == "str-lit-expand" || g == "char-list" || g == "str-vs" ||
  g == "nat-lit-vs" || g == "succ-step" || g == "natop-step" || g == "natop-compute" ||
  g == "byte-array-data-expand" || g == "uint8-list" || g == "byte-array-op-step"

mutual
  def exprSafe (natVars strVars : List String) : Expr → Bool
    | Expr.int _ => true
    | Expr.var _ => true
    | Expr.con "NatLit" [Expr.int k] => decide (0 ≤ k)
    | Expr.con "NatLit" _ => false
    | Expr.con "StrLit" _ => false
    | Expr.con "ByteArrayLit" [Expr.global "utf8-encode" [Expr.var x]] => strVars.contains x
    | Expr.con "ByteArrayLit" _ => false
    | Expr.con _ args => exprListSafe natVars strVars args
    | Expr.global g args =>
      if isForbiddenFn g then false
      else if g == "nat-lit-expand" then
        match args with
        | [e1, Expr.var x] => natVars.contains x && exprSafe natVars strVars e1
        | _ => false
      else if g == "str-lit-expand" then
        match args with
        | [e1, Expr.var x] => strVars.contains x && exprSafe natVars strVars e1
        | _ => false
      else if g == "nat-lit-vs" then
        match args with
        | [e1, Expr.var x, e3] => natVars.contains x && exprSafe natVars strVars e1 && exprSafe natVars strVars e3
        | _ => false
      else if g == "str-vs" then
        match args with
        | [e1, Expr.var x, e3, e4] =>
          strVars.contains x && exprSafe natVars strVars e1 && exprSafe natVars strVars e3 && exprSafe natVars strVars e4
        | _ => false
      else if g == "byte-array-data-expand" then
        match args with
        | [Expr.var x] => strVars.contains x
        | _ => false
      else if g == "char-list" || g == "natop-compute" || g == "uint8-list" then false
      else exprListSafe natVars strVars args
    | Expr.prim _ args => exprListSafe natVars strVars args
    | Expr.lam _ body => exprSafe [] [] body
    | Expr.letE x e1 e2 =>
      exprSafe natVars strVars e1 && exprSafe (natVars.filter (· != x)) (strVars.filter (· != x)) e2
    | Expr.abort t p => exprSafe natVars strVars t && exprSafe natVars strVars p
    | Expr.matchE scrut cls => exprSafe natVars strVars scrut && clauseListSafe natVars strVars cls
    | Expr.call f args => exprSafe natVars strVars f && exprListSafe natVars strVars args

  def exprListSafe (natVars strVars : List String) : List Expr → Bool
    | [] => true
    | e :: es => exprSafe natVars strVars e && exprListSafe natVars strVars es

  def clauseListSafe (natVars strVars : List String) : List Clause → Bool
    | [] => true
    | Clause.default body :: rest =>
      exprSafe natVars strVars body && clauseListSafe natVars strVars rest
    | Clause.con "NatLit" [x] body :: rest =>
      exprSafe (x :: natVars.filter (· != x)) (strVars.filter (· != x)) body &&
      clauseListSafe natVars strVars rest
    | Clause.con "StrLit" [x] body :: rest =>
      exprSafe (natVars.filter (· != x)) (x :: strVars.filter (· != x)) body &&
      clauseListSafe natVars strVars rest
    | Clause.con "ByteArrayLit" [x] body :: rest =>
      exprSafe (natVars.filter (· != x)) (x :: strVars.filter (· != x)) body &&
      clauseListSafe natVars strVars rest
    | Clause.con _ vars body :: rest =>
      exprSafe (natVars.filter (fun v => !vars.contains v)) (strVars.filter (fun v => !vars.contains v)) body &&
      clauseListSafe natVars strVars rest
end

def progSafeCheck : Prog → Bool
  | Prog.leaf => true
  | Prog.node k fn l r =>
    (isForbiddenFn k || isSpecialLitFn k || exprSafe [] [] fn.body) &&
    progSafeCheck l && progSafeCheck r

theorem progSafeCheck_prog : progSafeCheck prog = true := rfl

private theorem lookupProg_safeCheck {p : Prog} (hp : progSafeCheck p = true) {g : String} {d : FnDef}
    (hl : lookupProg p g = some d) (hnotf : isForbiddenFn g = false) (hnots : isSpecialLitFn g = false) :
    exprSafe [] [] d.body = true := by
  induction p with
  | leaf => simp [lookupProg] at hl
  | node k fn l r ihl ihr =>
    simp only [progSafeCheck, Bool.and_eq_true] at hp
    rcases hp with ⟨⟨hk, hpl⟩, hpr⟩
    unfold lookupProg at hl
    split at hl
    · injection hl with hd; subst hd
      rename_i hbeq
      have hg : g = k := eq_of_beq hbeq
      subst hg
      simp [hnotf, hnots] at hk
      exact hk
    · split at hl
      · exact ihl hpl hl
      · exact ihr hpr hl

/-- Runtime `ENC-1` well-formedness on `KC.Val` (extends `NonNegVal` with safe closures). -/
inductive SafeVal : Val → Prop where
  | int (n : Int) : SafeVal (Val.int n)
  | natLit (n : Nat) : SafeVal (Val.con "NatLit" [Val.int ↑n])
  | strLit (cs : Val) : NonNegIntList cs → SafeVal (Val.con "StrLit" [cs])
  | byteArrayLit (bs : Val) : NonNegIntList bs → SafeVal (Val.con "ByteArrayLit" [bs])
  | con (tag : String) (args : List Val) :
      tag ≠ "NatLit" → tag ≠ "StrLit" → tag ≠ "ByteArrayLit" →
      (∀ v ∈ args, SafeVal v) →
      SafeVal (Val.con tag args)
  | closure (ps : List String) (body : Expr) (cenv : Env) :
      exprSafe [] [] body = true →
      (∀ p ∈ cenv, SafeVal p.2) →
      SafeVal (Val.closure ps body cenv)

theorem nonNegIntList_safeVal {cs : Val} (h : NonNegIntList cs) : SafeVal cs := by
  induction h with
  | nil => exact SafeVal.con "Nil" [] (by decide) (by decide) (by decide) (fun _ hm => by cases hm)
  | cons c rest _ ih =>
    refine SafeVal.con "Cons" [Val.int ↑c, rest] (by decide) (by decide) (by decide) ?_
    intro v hv
    cases hv with
    | head => exact SafeVal.int _
    | tail _ hv' => cases hv' with | head => exact ih | tail _ h0 => cases h0

theorem nonNegVal_to_safeVal {v : Val} (h : NonNegVal v) : SafeVal v := by
  induction h with
  | int n => exact SafeVal.int n
  | natLit n => exact SafeVal.natLit n
  | strLit cs hcs => exact SafeVal.strLit cs hcs
  | byteArrayLit bs hbs => exact SafeVal.byteArrayLit bs hbs
  | con tag args h1 h2 h3 _ ih => exact SafeVal.con tag args h1 h2 h3 ih

theorem safeVal_con_mem {tag : String} {args : List Val}
    (h : SafeVal (Val.con tag args)) {v : Val} (hv : v ∈ args) : SafeVal v := by
  cases h with
  | natLit n => cases hv with | head => exact SafeVal.int _ | tail _ h0 => cases h0
  | strLit cs hcs => cases hv with | head => exact nonNegIntList_safeVal hcs | tail _ h0 => cases h0
  | byteArrayLit bs hbs => cases hv with | head => exact nonNegIntList_safeVal hbs | tail _ h0 => cases h0
  | con _ _ _ _ _ hall => exact hall v hv

theorem safeVal_natLit_inv {n : Val} (h : SafeVal (Val.con "NatLit" [n])) :
    ∃ k : Nat, n = Val.int ↑k := by
  generalize heq : Val.con "NatLit" [n] = v at h
  cases h with
  | int => simp at heq
  | natLit k => injection heq with _ hargs; injection hargs with hn _; exact ⟨k, hn⟩
  | strLit => simp at heq
  | byteArrayLit => simp at heq
  | con tag _ hne => injection heq with ht _; exact absurd ht.symm hne
  | closure => simp at heq

theorem safeVal_strLit_inv {cs : Val} (h : SafeVal (Val.con "StrLit" [cs])) :
    NonNegIntList cs := by
  generalize heq : Val.con "StrLit" [cs] = v at h
  cases h with
  | int => simp at heq
  | natLit => simp at heq
  | strLit cs' hcs => injection heq with _ hargs; injection hargs with hcs' _; exact hcs' ▸ hcs
  | byteArrayLit => simp at heq
  | con tag _ _ hne => injection heq with ht _; exact absurd ht.symm hne
  | closure => simp at heq

theorem safeVal_byteArrayLit_inv {bs : Val} (h : SafeVal (Val.con "ByteArrayLit" [bs])) :
    NonNegIntList bs := by
  generalize heq : Val.con "ByteArrayLit" [bs] = v at h
  cases h with
  | int => simp at heq
  | natLit => simp at heq
  | strLit => simp at heq
  | byteArrayLit bs' hbs => injection heq with _ hargs; injection hargs with hbs' _; exact hbs' ▸ hbs
  | con tag _ _ _ hne => injection heq with ht _; exact absurd ht.symm hne
  | closure => simp at heq

def SafeEnv (natVars strVars : List String) (env : Env) : Prop :=
  (∀ p ∈ env, SafeVal p.2) ∧
  (∀ x, natVars.contains x = true → ∃ k : Nat, lookupEnv env x = some (Val.int ↑k)) ∧
  (∀ x, strVars.contains x = true → ∃ cs, lookupEnv env x = some cs ∧ NonNegIntList cs)

private theorem safeEnv_nil_vars {env : Env} (h : ∀ p ∈ env, SafeVal p.2) : SafeEnv [] [] env :=
  ⟨h, fun _ hc => by simp at hc, fun _ hc => by simp at hc⟩

private theorem safeEnv_cons_gen {natVars strVars : List String} {env : Env} {x : String} {v : Val}
    (henv : SafeEnv natVars strVars env) (hv : SafeVal v) :
    SafeEnv (natVars.filter (· != x)) (strVars.filter (· != x)) ((x, v) :: env) := by
  rcases henv with ⟨hall, hnat, hstr⟩
  refine ⟨fun p hp => by cases hp with | head => exact hv | tail _ hp' => exact hall p hp', ?_, ?_⟩
  · intro y hy
    simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne] at hy
    rcases hy with ⟨hy1, hyne⟩
    have hyc : natVars.contains y = true := List.contains_iff_mem.mpr hy1
    rcases hnat y hyc with ⟨k, hk⟩
    exact ⟨k, by simp [lookupEnv, beq_false_of_ne hyne.symm, hk]⟩
  · intro y hy
    simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne] at hy
    rcases hy with ⟨hy1, hyne⟩
    have hyc : strVars.contains y = true := List.contains_iff_mem.mpr hy1
    rcases hstr y hyc with ⟨cs, hcs, hnn⟩
    exact ⟨cs, by simp [lookupEnv, beq_false_of_ne hyne.symm, hcs], hnn⟩

private theorem safeEnv_zip_append {natVars strVars : List String} {env : Env}
    {vars : List String} {vs : List Val}
    (henv : SafeEnv natVars strVars env) (hvs : ∀ v ∈ vs, SafeVal v) :
    SafeEnv (natVars.filter (fun w => !vars.contains w))
            (strVars.filter (fun w => !vars.contains w))
            (vars.zip vs ++ env) := by
  induction vars generalizing vs with
  | nil =>
    have hf1 : natVars.filter (fun _ => true) = natVars := by induction natVars <;> simp [*]
    have hf2 : strVars.filter (fun _ => true) = strVars := by induction strVars <;> simp [*]
    simpa [hf1, hf2] using henv
  | cons x xs ih =>
    cases vs with
    | nil =>
      rcases henv with ⟨hall, hnat, hstr⟩
      refine ⟨hall, ?_, ?_⟩
      · intro y hy
        simp only [List.contains_iff_mem, List.mem_filter] at hy
        exact hnat y (List.contains_iff_mem.mpr hy.1)
      · intro y hy
        simp only [List.contains_iff_mem, List.mem_filter] at hy
        exact hstr y (List.contains_iff_mem.mpr hy.1)
    | cons v vs' =>
      have hv : SafeVal v := hvs v (List.Mem.head _)
      have hvs' : ∀ u ∈ vs', SafeVal u := fun u hu => hvs u (List.Mem.tail _ hu)
      have hrec := ih hvs'
      have hstep := safeEnv_cons_gen (x := x) hrec hv
      rcases hstep with ⟨hall, hnat, hstr⟩
      refine ⟨hall, ?_, ?_⟩
      · intro y hy
        simp only [List.contains_iff_mem, List.mem_filter, Bool.not_eq_true'] at hy
        rcases hy with ⟨hy1, hy2⟩
        simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hy2
        apply hnat
        simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne, Bool.not_eq_true']
        exact ⟨⟨hy1, hy2.2⟩, hy2.1⟩
      · intro y hy
        simp only [List.contains_iff_mem, List.mem_filter, Bool.not_eq_true'] at hy
        rcases hy with ⟨hy1, hy2⟩
        simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hy2
        apply hstr
        simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne, Bool.not_eq_true']
        exact ⟨⟨hy1, hy2.2⟩, hy2.1⟩

private theorem safeVal_boolVal (b : Bool) : SafeVal (boolVal b) := by
  cases b <;> exact SafeVal.con _ [] (by decide) (by decide) (by decide) (fun _ h => by cases h)

private theorem evalPrim_safe {op : String} {vs : List Val} {r : Val}
    (hp : evalPrim op vs = Result.val r) : SafeVal r := by
  unfold evalPrim at hp
  split at hp
  · injection hp with hr; subst hr; exact SafeVal.int _
  · injection hp with hr; subst hr; exact SafeVal.int _
  · injection hp with hr; subst hr; exact SafeVal.int _
  · split at hp
    · simp [typeError] at hp
    · injection hp with hr; subst hr; exact SafeVal.int _
  · split at hp
    · simp [typeError] at hp
    · injection hp with hr; subst hr; exact SafeVal.int _
  · injection hp with hr; subst hr
    unfold boolVal; split <;> exact SafeVal.con _ [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
  · injection hp with hr; subst hr
    unfold boolVal; split <;> exact SafeVal.con _ [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
  · injection hp with hr; subst hr; exact safeVal_boolVal true
  · injection hp with hr; subst hr; exact safeVal_boolVal false
  · split at hp
    · injection hp with hr; subst hr; exact safeVal_boolVal _
    · simp [typeError] at hp
  · simp [typeError] at hp

private theorem lookupEnv_safe {env : Env} {x : String} {v : Val}
    (hall : ∀ p ∈ env, SafeVal p.2) (hl : lookupEnv env x = some v) : SafeVal v := by
  induction env with
  | nil => simp [lookupEnv] at hl
  | cons p rest ih =>
    unfold lookupEnv at hl
    split at hl
    · injection hl with hv; subst hv; exact hall p (List.Mem.head _)
    · exact ih (fun q hq => hall q (List.Mem.tail _ hq)) hl

private theorem safeVal_encodeIntList (cs : List Int) : SafeVal (O_LIT_1_2.encodeIntList cs) := by
  induction cs with
  | nil => exact SafeVal.con "Nil" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
  | cons c rest ih =>
    refine SafeVal.con "Cons" [Val.int c, O_LIT_1_2.encodeIntList rest] (by decide) (by decide) (by decide) ?_
    intro v hv; cases hv with | head => exact SafeVal.int _ | tail _ hv' => cases hv' with | head => exact ih | tail _ h0 => cases h0

private theorem safeVal_mkNm2 (a b : List Int) : SafeVal (O_LIT_1_2.mkNm2 a b) := by
  refine SafeVal.con "Str" _ (by decide) (by decide) (by decide) ?_
  intro v hv; cases hv with
  | head =>
    refine SafeVal.con "Str" _ (by decide) (by decide) (by decide) ?_
    intro u hu; cases hu with
    | head => exact SafeVal.con "Anon" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
    | tail _ hu' => cases hu' with | head => exact safeVal_encodeIntList a | tail _ h0 => cases h0
  | tail _ hv' => cases hv' with | head => exact safeVal_encodeIntList b | tail _ h0 => cases h0

private theorem safeVal_constNil (nm : Val) (hnm : SafeVal nm) : SafeVal (Val.con "Const" [nm, Val.con "Nil" []]) := by
  refine SafeVal.con "Const" _ (by decide) (by decide) (by decide) ?_
  intro v hv; cases hv with
  | head => exact hnm
  | tail _ hv' => cases hv' with | head => exact SafeVal.con "Nil" [] (by decide) (by decide) (by decide) (fun _ h => by cases h) | tail _ h0 => cases h0

private theorem safeVal_natopExpected (op : O_LIT_1_2.MNatOp) (a b : Nat) :
    SafeVal (O_LIT_1_2.natopExpected op a b) := by
  cases op <;> simp only [O_LIT_1_2.natopExpected]
  all_goals first
    | exact SafeVal.natLit _
    | (split <;> exact safeVal_constNil _ (safeVal_mkNm2 _ _))

private theorem eval_natop_compute_safe {opv : Val} {a b : Nat} {r : Val}
    (h : Eval prog [("op", opv), ("a", Val.int ↑a), ("b", Val.int ↑b)] fn_natop_compute.body (Result.val r)) :
    SafeVal r := by
  have hop : ∃ op : O_LIT_1_2.MNatOp, opv = O_LIT_1_2.encodeNatOp op := by
    unfold fn_natop_compute at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vop, hvop, hmop⟩; cases eval_var_eq hvop rfl
    cases hmop with
    | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.beq, heq⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2 with
      | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.ble, heq⟩
      | conMiss _ _ _ _ _ _ _ _ hm3 => cases hm3 with
        | default _ _ _ _ _ hnat =>
          rcases eval_con_inv hnat with ⟨nvs, hnvs, _⟩
          rcases evalList_1_inv hnvs with ⟨_, rfl, hm_inner⟩
          rcases eval_matchE_inv hm_inner with ⟨vop2, hvop2, hmop2⟩; cases eval_var_eq hvop2 rfl
          cases hmop2 with
          | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.add, heq⟩
          | conMiss _ _ _ _ _ _ _ _ hm4 => cases hm4 with
            | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.sub, heq⟩
            | conMiss _ _ _ _ _ _ _ _ hm5 => cases hm5 with
              | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.mul, heq⟩
              | conMiss _ _ _ _ _ _ _ _ hm6 => cases hm6 with
                | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.div, heq⟩
                | conMiss _ _ _ _ _ _ _ _ hm7 => cases hm7 with
                  | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.mod, heq⟩
                  | conMiss _ _ _ _ _ _ _ _ hm8 => cases hm8 with
                    | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.gcd, heq⟩
                    | conMiss _ _ _ _ _ _ _ _ hm9 => cases hm9 with
                      | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.land, heq⟩
                      | conMiss _ _ _ _ _ _ _ _ hm10 => cases hm10 with
                        | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.lor, heq⟩
                        | conMiss _ _ _ _ _ _ _ _ hm11 => cases hm11 with
                          | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.xor, heq⟩
                          | conMiss _ _ _ _ _ _ _ _ hm12 => cases hm12 with
                            | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.shiftLeft, heq⟩
                            | conMiss _ _ _ _ _ _ _ _ hm13 => cases hm13 with
                              | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.shiftRight, heq⟩
                              | conMiss _ _ _ _ _ _ _ _ hm14 => cases hm14 with
                                | conHit _ _ _ _ _ _ _ va heq hl _ => rw [vargs_0 hl] at heq; exact ⟨.pow, heq⟩
                                | conMiss _ _ _ _ _ _ _ _ hm15 => cases hm15
  rcases hop with ⟨op, rfl⟩
  rw [O_LIT_1_2.O_LIT_2_natop_compute_sound O_END_TO_END.litProg_KCModel op a b r h]
  exact safeVal_natopExpected op a b

private theorem safeVal_mkStrName (a : List Int) : SafeVal (O_LIT_1_2.mkStrName a) := by
  refine SafeVal.con "Str" _ (by decide) (by decide) (by decide) ?_
  intro u hu; cases hu with
  | head => exact SafeVal.con "Anon" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
  | tail _ hu' => cases hu' with | head => exact safeVal_encodeIntList a | tail _ h0 => cases h0

private theorem safeVal_nat_lit_expand {env r : Val} {k : Nat}
    (h : Eval prog [("env", env), ("n", Val.int ↑k)] fn_nat_lit_expand.body (Result.val r)) :
    SafeVal r := by
  unfold fn_nat_lit_expand at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨_, _, hm⟩
  cases hm with
  | conHit _ _ _ _ _ _ _ _ _ _ hnone =>
    rcases eval_con_inv hnone with ⟨nvs, hnvs, hr⟩; rw [evalList_0_inv hnvs] at hr; subst hr
    exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ hm => by cases hm)
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hif =>
      rcases eval_matchE_inv hif with ⟨veq, hveq, hmeq⟩
      rcases eval_prim_inv hveq with ⟨pvs, hpvs, hp⟩
      rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
      cases eval_var_eq hp1 rfl; cases eval_int_eq hp2
      simp [evalPrim] at hp; subst hp
      cases k with
      | zero =>
        simp [boolVal] at hmeq
        cases hmeq with
        | conHit _ _ _ _ _ _ _ _ _ _ hsome =>
          rcases eval_con_inv hsome with ⟨svs, hsvs, hr⟩
          rcases evalList_1_inv hsvs with ⟨vz, rfl, hvz⟩; subst hr
          have h_expand := O_LIT_1_2.O_LIT_1_nat_lit_expand_sound O_END_TO_END.litProg_KCModel env 0 vz h
          rcases h_expand with ⟨_, _, hvz_eq, _⟩
          subst hvz_eq
          refine SafeVal.con "Some" _ (by decide) (by decide) (by decide) ?_
          intro u hu; cases hu with
          | head => exact safeVal_constNil _ (safeVal_mkNm2 _ _)
          | tail _ h0 => cases h0
        | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
      | succ k' =>
        simp [boolVal] at hmeq
        cases hmeq with
        | conHit _ _ _ _ _ _ _ _ heq _ _ =>
          split at heq
          · omega
          · simp at heq
        | conMiss _ _ _ _ _ _ _ _ hmeq2 =>
          cases hmeq2 with
          | conHit _ _ _ _ _ _ _ _ _ _ hsome =>
            rcases eval_con_inv hsome with ⟨svs, hsvs, hr⟩
            rcases evalList_1_inv hsvs with ⟨vs, rfl, hvs⟩; subst hr
            have h_expand := O_LIT_1_2.O_LIT_1_nat_lit_expand_sound O_END_TO_END.litProg_KCModel env (k' + 1) vs h
            rcases h_expand with ⟨_, _, hvs_eq, _⟩
            subst hvs_eq
            refine SafeVal.con "Some" _ (by decide) (by decide) (by decide) ?_
            intro u hu; cases hu with
            | head =>
              refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
              intro w hw; cases hw with
              | head => exact safeVal_constNil _ (safeVal_mkNm2 _ _)
              | tail _ hw' => cases hw' with
                | head => exact SafeVal.natLit k'
                | tail _ h0 => cases h0
            | tail _ h0 => cases h0
          | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
    | conMiss _ _ _ _ _ _ _ _ hm3 => cases hm3

private theorem safeVal_strExpandVal {ks : List Nat} :
    SafeVal (O_LIT_1_2.strExpandVal (ks.map (fun k : Nat => Val.int ↑k))) := by
  have hcl : ∀ ls : List Nat, SafeVal (O_LIT_1_2.charListVal (ls.map (fun k : Nat => Val.int ↑k))) := by
    intro ls
    induction ls with
    | nil =>
      refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
      intro v hv; cases hv with
      | head =>
        refine SafeVal.con "Const" _ (by decide) (by decide) (by decide) ?_
        intro u hu; cases hu with
        | head => exact safeVal_mkNm2 _ _
        | tail _ hu' => cases hu' with
          | head =>
            refine SafeVal.con "Cons" _ (by decide) (by decide) (by decide) ?_
            intro w hw; cases hw with
            | head => exact SafeVal.con "Zero" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
            | tail _ hw' => cases hw' with
              | head => exact SafeVal.con "Nil" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
              | tail _ h0 => cases h0
          | tail _ h0 => cases h0
      | tail _ hv' => cases hv' with
        | head => exact safeVal_constNil _ (safeVal_mkStrName _)
        | tail _ h0 => cases h0
    | cons c rest ih =>
      refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
      intro v hv; cases hv with
      | head =>
        refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
        intro w hw; cases hw with
        | head =>
          refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
          intro x hx; cases hx with
          | head =>
            refine SafeVal.con "Const" _ (by decide) (by decide) (by decide) ?_
            intro u hu; cases hu with
            | head => exact safeVal_mkNm2 _ _
            | tail _ hu' => cases hu' with
              | head =>
                refine SafeVal.con "Cons" _ (by decide) (by decide) (by decide) ?_
                intro z hz; cases hz with
                | head => exact SafeVal.con "Zero" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                | tail _ hz' => cases hz' with
                  | head => exact SafeVal.con "Nil" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                  | tail _ h0 => cases h0
              | tail _ h0 => cases h0
          | tail _ hx' => cases hx' with
            | head => exact safeVal_constNil _ (safeVal_mkStrName _)
            | tail _ h0 => cases h0
        | tail _ hw' => cases hw' with
          | head =>
            refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
            intro x hx; cases hx with
            | head => exact safeVal_constNil _ (safeVal_mkNm2 _ _)
            | tail _ hx' => cases hx' with
              | head => exact SafeVal.natLit c
              | tail _ h0 => cases h0
          | tail _ h0 => cases h0
      | tail _ hv' => cases hv' with
        | head => exact ih
        | tail _ h0 => cases h0
  refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
  intro v hv; cases hv with
  | head => exact safeVal_constNil _ (safeVal_mkNm2 _ _)
  | tail _ hv' => cases hv' with
    | head => exact hcl ks
    | tail _ h0 => cases h0

private theorem encodeValList_eq_lit (xs : List Val) :
    encodeValList xs = O_LIT_1_2.encodeValList xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [encodeValList, O_LIT_1_2.encodeValList, ih]

private theorem safeVal_str_lit_expand {env cs r : Val} (hcs : NonNegIntList cs)
    (h : Eval prog [("env", env), ("cs", cs)] fn_str_lit_expand.body (Result.val r)) :
    SafeVal r := by
  rcases nonNegIntList_to_list hcs with ⟨ks, rfl⟩
  have h_orig := h
  unfold fn_str_lit_expand at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨_, _, hm⟩
  cases hm with
  | conHit _ _ _ _ _ _ _ _ _ _ hsome =>
    rcases eval_con_inv hsome with ⟨svs, hsvs, hr⟩
    rcases evalList_1_inv hsvs with ⟨ve, rfl, _⟩; subst hr
    rw [encodeValList_eq_lit] at h_orig
    have h_exp := O_LIT_1_2.O_LIT_1_str_lit_expand_sound O_END_TO_END.litProg_KCModel env
      (ks.map (fun k : Nat => Val.int ↑k)) ve h_orig
    rcases h_exp with ⟨_, _, rfl⟩
    refine SafeVal.con "Some" _ (by decide) (by decide) (by decide) ?_
    intro u hu; cases hu with | head => exact safeVal_strExpandVal | tail _ h0 => cases h0
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hnone =>
      rcases eval_con_inv hnone with ⟨nvs, hnvs, hr⟩; rw [evalList_0_inv hnvs] at hr; subst hr
      exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ hm => by cases hm)
    | conMiss _ _ _ _ _ _ _ _ hm3 => cases hm3

def encodeIntListExpr : List Int → Expr
  | [] => Expr.con "Nil" []
  | c :: rest => Expr.con "Cons" [Expr.int c, encodeIntListExpr rest]

private theorem eval_intList_expr_inv {env : Env} {cs : List Int} {v : Val}
    (h : Eval prog env (encodeIntListExpr cs) (Result.val v)) :
    v = declEncodeIntList cs := by
  induction cs generalizing v with
  | nil =>
    simp only [encodeIntListExpr] at h
    rcases eval_con_inv h with ⟨nvs, hnvs, hr⟩
    rw [evalList_0_inv hnvs] at hr; exact hr
  | cons c rest ih =>
    simp only [encodeIntListExpr] at h
    rcases eval_con_inv h with ⟨cvs, hcvs, hr⟩
    rcases evalList_2_inv hcvs with ⟨v1, v2, rfl, h1, h2⟩
    cases eval_int_eq h1
    rw [ih h2] at hr; exact hr

private theorem eval_nm2_val {env : Env} {a b : List Int} {v : Val}
    (h : Eval prog env (Expr.global "nm2" [encodeIntListExpr a, encodeIntListExpr b])
      (Result.val v)) :
    v = declMkNm2 a b := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hl, _, hb⟩
  have h0 : lookupProg prog "nm2" = some fn_nm2 := rfl
  rw [h0] at hl; injection hl with hd; subst hd
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  rw [eval_intList_expr_inv h1, eval_intList_expr_inv h2] at hb
  unfold fn_nm2 at hb; dsimp only at hb
  rcases eval_con_inv hb with ⟨cvs, hcvs, hr⟩
  rcases evalList_2_inv hcvs with ⟨p1, p2, rfl, hp1, hp2⟩
  cases eval_var_eq hp2 rfl
  rcases eval_con_inv hp1 with ⟨svs, hsvs, hsr⟩
  rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
  rcases eval_con_inv hs1 with ⟨avs, havs, har⟩
  rw [evalList_0_inv havs] at har; subst har
  cases eval_var_eq hs2 rfl; subst hsr; exact hr

private theorem eval_str_name_expr_val {env : Env} {a : List Int} {v : Val}
    (h : Eval prog env (Expr.con "Str" [Expr.con "Anon" [], encodeIntListExpr a]) (Result.val v)) :
    v = declMkStrName a := by
  rcases eval_con_inv h with ⟨svs, hsvs, hr⟩
  rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
  rcases eval_con_inv hs1 with ⟨avs, havs, har⟩; rw [evalList_0_inv havs] at har; subst har
  rw [eval_intList_expr_inv hs2] at hr; exact hr

private theorem eval_uint8_type_val {v : Val}
    (h : Eval prog [] fn_uint8_type.body (Result.val v)) :
    v = declUInt8TypeVal := by
  unfold fn_uint8_type at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, rfl⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_con_inv hv2 with ⟨nvs, hnvs, rfl⟩; rw [evalList_0_inv hnvs]
  have h1 : v1 = declNameUInt8 := eval_str_name_expr_val (a := [85, 73, 110, 116, 56]) hv1
  subst h1; rfl

private theorem eval_byte_array_type_val {v : Val}
    (h : Eval prog [] fn_byte_array_type.body (Result.val v)) :
    v = declByteArrayTypeVal := by
  unfold fn_byte_array_type at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, rfl⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_con_inv hv2 with ⟨nvs, hnvs, rfl⟩; rw [evalList_0_inv hnvs]
  have h1 : v1 = declNameByteArray :=
    eval_str_name_expr_val (a := [66, 121, 116, 101, 65, 114, 114, 97, 121]) hv1
  subst h1; rfl

private theorem eval_uint8_list_eq {bs r : Val}
    (h : Eval prog [("bs", bs)] fn_uint8_list.body (Result.val r)) :
    ∃ bsL : List Val, bs = encodeValList bsL ∧ r = declUInt8ListVal bsL := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing bs r with
  | ind n ih =>
    unfold fn_uint8_list at hn; dsimp only at hn
    rcases evalN_letE_inv hn with ⟨m1, hm1, u8v, hu8v, hmc⟩
    have hu8_eq : u8v = declUInt8TypeVal := by
      rcases evalN_global_inv hu8v with ⟨_, _, uvs, ud, huvs, hul, _, hub⟩
      have h0u : lookupProg prog "uint8-type" = some fn_uint8_type := rfl
      rw [h0u] at hul; injection hul with hud; subst hud
      rw [evalListN_0_inv huvs] at hub
      exact eval_uint8_type_val (evalN_to_eval hub)
    subst hu8_eq
    rcases evalN_matchE_inv hmc with ⟨m2, hm2, vbs, hvbs, hm⟩
    cases evalN_var_eq hvbs rfl
    cases hm with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen happ =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases evalN_con_inv happ with ⟨_, _, avs, havs, hr⟩
      rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
      cases evalN_var_eq ha2 rfl
      rcases evalN_con_inv ha1 with ⟨_, _, cvs, hcvs, hcr⟩
      rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
      have hc1_eq : c1 = declNameListNil :=
        eval_nm2_val (a := [76, 105, 115, 116]) (b := [110, 105, 108]) (evalN_to_eval hc1)
      subst hc1_eq
      rcases evalN_con_inv hc2 with ⟨_, _, lvs, hlvs, hlr⟩
      rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
      rcases evalN_con_inv hl1 with ⟨_, _, zvs, hzvs, hzr⟩; rw [evalListN_0_inv hzvs] at hzr; subst hzr
      rcases evalN_con_inv hl2 with ⟨_, _, nvs, hnvs, hnr⟩; rw [evalListN_0_inv hnvs] at hnr; subst hnr
      subst hlr; subst hcr; subst hr
      exact ⟨[], rfl, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit m3 _ _ _ _ _ _ vargs _ heq hlen happ =>
        rcases vargs_2 hlen with ⟨b, rest, rfl⟩; subst heq
        rcases evalN_con_inv happ with ⟨m4, hm4, avs, havs, hr⟩
        rcases evalListN_2_inv havs with ⟨_, mr, _, hmr, a1, a2, rfl, ha1, ha2⟩
        rcases evalN_global_inv ha2 with ⟨mr1, hmr1, rvs, rd, hrvs, hrl, _, hrb⟩
        have h0ul : lookupProg prog "uint8-list" = some fn_uint8_list := rfl
        rw [h0ul] at hrl; injection hrl with hrd; subst hrd
        rcases evalListN_1_inv hrvs with ⟨_, _, r1, rfl, hr1⟩; cases evalN_var_eq hr1 rfl
        have hlt : mr1 < n := Nat.lt_trans hmr1 (Nat.lt_trans hmr (Nat.lt_trans hm4
          (Nat.lt_trans (Nat.lt_succ_self m3) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm2 hm1)))))
        rcases ih mr1 hlt hrb with ⟨restL, rfl, rfl⟩
        rcases evalN_con_inv ha1 with ⟨_, _, bvs, hbvs, hbr⟩
        rcases evalListN_2_inv hbvs with ⟨_, _, _, _, b1, b2, rfl, hb1, hb2⟩
        rcases evalN_con_inv hb1 with ⟨_, _, cvs, hcvs, hcr⟩
        rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
        cases evalN_var_eq hc2 rfl
        rcases evalN_con_inv hc1 with ⟨_, _, dvs, hdvs, hdr⟩
        rcases evalListN_2_inv hdvs with ⟨_, _, _, _, d1, d2, rfl, hd1, hd2⟩
        have hd1_eq : d1 = declNameListCons :=
          eval_nm2_val (a := [76, 105, 115, 116]) (b := [99, 111, 110, 115]) (evalN_to_eval hd1)
        subst hd1_eq
        rcases evalN_con_inv hd2 with ⟨_, _, lvs, hlvs, hlr⟩
        rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
        rcases evalN_con_inv hl1 with ⟨_, _, zvs, hzvs, hzr⟩; rw [evalListN_0_inv hzvs] at hzr; subst hzr
        rcases evalN_con_inv hl2 with ⟨_, _, nvs, hnvs, hnr⟩; rw [evalListN_0_inv hnvs] at hnr; subst hnr
        subst hlr; subst hdr; subst hcr
        rcases evalN_con_inv hb2 with ⟨_, _, evs, hevs, her⟩
        rcases evalListN_2_inv hevs with ⟨_, _, _, _, e1, e2, rfl, he1, he2⟩
        rcases evalN_con_inv he1 with ⟨_, _, fvs, hfvs, hfr⟩
        rcases evalListN_2_inv hfvs with ⟨_, _, _, _, f1, f2, rfl, hf1, hf2⟩
        have hf1_eq : f1 = declNameUInt8OfNat :=
          eval_nm2_val (a := [85, 73, 110, 116, 56]) (b := [111, 102, 78, 97, 116]) (evalN_to_eval hf1)
        subst hf1_eq
        rcases evalN_con_inv hf2 with ⟨_, _, nvs', hnvs', hnr'⟩; rw [evalListN_0_inv hnvs'] at hnr'; subst hnr'
        subst hfr
        rcases evalN_con_inv he2 with ⟨_, _, gvs, hgvs, hgr⟩
        rcases evalListN_1_inv hgvs with ⟨_, _, g1, rfl, hg1⟩; cases evalN_var_eq hg1 rfl
        subst hgr; subst her; subst hbr; subst hr
        exact ⟨b :: restL, rfl, rfl⟩
      | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3

private theorem eval_byte_array_data_expand_eq {bs r : Val}
    (h : Eval prog [("bs", bs)] fn_byte_array_data_expand.body (Result.val r)) :
    ∃ bsL : List Val, bs = encodeValList bsL ∧ r = declByteArrayDataExpandVal bsL := by
  unfold fn_byte_array_data_expand at h; dsimp only at h
  rcases eval_letE_inv h with ⟨u8v, hu8v, happ⟩
  have hu8_eq : u8v = declUInt8TypeVal := by
    rcases eval_global_inv hu8v with ⟨uvs, ud, huvs, hul, _, hub⟩
    have h0u : lookupProg prog "uint8-type" = some fn_uint8_type := rfl
    rw [h0u] at hul; injection hul with hud; subst hud
    rw [evalList_0_inv huvs] at hub
    exact eval_uint8_type_val hub
  subst hu8_eq
  rcases eval_con_inv happ with ⟨avs, havs, hr⟩
  rcases evalList_2_inv havs with ⟨a1, a2, rfl, ha1, ha2⟩
  rcases eval_con_inv ha1 with ⟨bvs, hbvs, hbr⟩
  rcases evalList_2_inv hbvs with ⟨b1, b2, rfl, hb1, hb2⟩
  cases eval_var_eq hb2 rfl
  rcases eval_con_inv hb1 with ⟨cvs, hcvs, hcr⟩
  rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
  have hc1_eq : c1 = declNameArrayMk :=
    eval_nm2_val (a := [65, 114, 114, 97, 121]) (b := [109, 107]) hc1
  subst hc1_eq
  rcases eval_con_inv hc2 with ⟨lvs, hlvs, hlr⟩
  rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
  rcases eval_con_inv hl1 with ⟨zvs, hzvs, hzr⟩; rw [evalList_0_inv hzvs] at hzr; subst hzr
  rcases eval_con_inv hl2 with ⟨nvs, hnvs, hnr⟩; rw [evalList_0_inv hnvs] at hnr; subst hnr
  subst hlr; subst hcr; subst hbr
  rcases eval_global_inv ha2 with ⟨uvs, ud, huvs, hul, _, hub⟩
  have h0ul : lookupProg prog "uint8-list" = some fn_uint8_list := rfl
  rw [h0ul] at hul; injection hul with hud; subst hud
  rcases evalList_1_inv huvs with ⟨u1, rfl, hu1⟩; cases eval_var_eq hu1 rfl
  rcases eval_uint8_list_eq hub with ⟨bsL, rfl, rfl⟩
  subst hr; exact ⟨bsL, rfl, rfl⟩

private theorem safeVal_declEncodeIntList (cs : List Int) : SafeVal (declEncodeIntList cs) := by
  induction cs with
  | nil => exact SafeVal.con "Nil" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
  | cons c rest ih =>
    refine SafeVal.con "Cons" [Val.int c, declEncodeIntList rest] (by decide) (by decide) (by decide) ?_
    intro v hv; cases hv with | head => exact SafeVal.int _ | tail _ hv' => cases hv' with | head => exact ih | tail _ h0 => cases h0

private theorem safeVal_declMkStrName (a : List Int) : SafeVal (declMkStrName a) := by
  refine SafeVal.con "Str" _ (by decide) (by decide) (by decide) ?_
  intro u hu; cases hu with
  | head => exact SafeVal.con "Anon" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
  | tail _ hu' => cases hu' with | head => exact safeVal_declEncodeIntList a | tail _ h0 => cases h0

private theorem safeVal_declMkNm2 (a b : List Int) : SafeVal (declMkNm2 a b) := by
  refine SafeVal.con "Str" _ (by decide) (by decide) (by decide) ?_
  intro v hv; cases hv with
  | head => exact safeVal_declMkStrName a
  | tail _ hv' => cases hv' with | head => exact safeVal_declEncodeIntList b | tail _ h0 => cases h0

private theorem safeVal_declConstZero (nm : Val) (hnm : SafeVal nm) :
    SafeVal (Val.con "Const" [nm, Val.con "Cons" [Val.con "Zero" [], Val.con "Nil" []]]) := by
  refine SafeVal.con "Const" _ (by decide) (by decide) (by decide) ?_
  intro u hu; cases hu with
  | head => exact hnm
  | tail _ hu' => cases hu' with
    | head =>
      refine SafeVal.con "Cons" _ (by decide) (by decide) (by decide) ?_
      intro w hw; cases hw with
      | head => exact SafeVal.con "Zero" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
      | tail _ hw' => cases hw' with
        | head => exact SafeVal.con "Nil" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
        | tail _ h0 => cases h0
    | tail _ h0 => cases h0

private theorem safeVal_byteArrayDataExpandVal {ks : List Nat} :
    SafeVal (declByteArrayDataExpandVal (ks.map (fun k : Nat => Val.int ↑k))) := by
  have hu8 : SafeVal declUInt8TypeVal := safeVal_constNil _ (safeVal_declMkStrName _)
  have hul : ∀ ls : List Nat, SafeVal (declUInt8ListVal (ls.map (fun k : Nat => Val.int ↑k))) := by
    intro ls
    induction ls with
    | nil =>
      refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
      intro v hv; cases hv with
      | head => exact safeVal_declConstZero _ (safeVal_declMkNm2 _ _)
      | tail _ hv' => cases hv' with | head => exact hu8 | tail _ h0 => cases h0
    | cons b rest ih =>
      refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
      intro v hv; cases hv with
      | head =>
        refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
        intro w hw; cases hw with
        | head =>
          refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
          intro x hx; cases hx with
          | head => exact safeVal_declConstZero _ (safeVal_declMkNm2 _ _)
          | tail _ hx' => cases hx' with | head => exact hu8 | tail _ h0 => cases h0
        | tail _ hw' => cases hw' with
          | head =>
            refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
            intro x hx; cases hx with
            | head => exact safeVal_constNil _ (safeVal_declMkNm2 _ _)
            | tail _ hx' => cases hx' with | head => exact SafeVal.natLit b | tail _ h0 => cases h0
          | tail _ h0 => cases h0
      | tail _ hv' => cases hv' with | head => exact ih | tail _ h0 => cases h0
  refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
  intro v hv; cases hv with
  | head =>
    refine SafeVal.con "App" _ (by decide) (by decide) (by decide) ?_
    intro w hw; cases hw with
    | head => exact safeVal_declConstZero _ (safeVal_declMkNm2 _ _)
    | tail _ hw' => cases hw' with | head => exact hu8 | tail _ h0 => cases h0
  | tail _ hv' => cases hv' with | head => exact hul ks | tail _ h0 => cases h0

private theorem safeVal_byte_array_data_expand {bs r : Val} (hbs : NonNegIntList bs)
    (h : Eval prog [("bs", bs)] fn_byte_array_data_expand.body (Result.val r)) :
    SafeVal r := by
  rcases nonNegIntList_to_list hbs with ⟨ks, rfl⟩
  rcases eval_byte_array_data_expand_eq h with ⟨bsL, heq, rfl⟩
  have hL := encodeValList_inj heq
  subst hL
  exact safeVal_byteArrayDataExpandVal

private theorem eval_prim_int_bin {env : Env} {op : String} {e1 e2 : Expr} {a b : Int} {r : Val}
    (h : Eval prog env (Expr.prim op [e1, e2]) (Result.val r))
    (h1 : ∀ v, Eval prog env e1 (Result.val v) → v = Val.int a)
    (h2 : ∀ v, Eval prog env e2 (Result.val v) → v = Val.int b) :
    evalPrim op [Val.int a, Val.int b] = Result.val r := by
  rcases eval_prim_inv h with ⟨vs, hvs, hp⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rw [h1 v1 hv1, h2 v2 hv2] at hp; exact hp

private theorem eval_utf8_encode_cp_eq {cv tailv r : Val} {tail : List Int}
    (htail : tailv = declEncodeIntList tail)
    (h : Eval prog [("c", cv), ("tail", tailv)] fn_utf8_encode_cp.body (Result.val r)) :
    ∃ c : Int, cv = Val.int c ∧ r = declEncodeIntList (declUtf8EncodeCp c tail) := by
  subst htail
  unfold fn_utf8_encode_cp at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc1, hvc1, hmc1⟩
  rcases eval_prim_inv hvc1 with ⟨pvs1, hpvs1, hp1⟩
  rcases evalList_2_inv hpvs1 with ⟨p1a, p1b, rfl, hp1a, hp1b⟩
  cases eval_var_eq hp1a rfl; cases eval_int_eq hp1b
  cases cv with
  | con _ _ => simp [evalPrim, typeError] at hp1
  | closure _ _ _ => simp [evalPrim, typeError] at hp1
  | int c =>
    refine ⟨c, rfl, ?_⟩
    simp [evalPrim] at hp1; subst hp1
    unfold declUtf8EncodeCp
    by_cases h128 : c < 128
    · simp only [h128, ↓reduceIte, boolVal, decide_true] at hmc1 ⊢
      cases hmc1 with
      | conHit _ _ _ _ _ _ _ va _ hl hb =>
        rw [vargs_0 hl] at hb
        rcases eval_con_inv hb with ⟨cvs, hcvs, hr⟩
        rcases evalList_2_inv hcvs with ⟨x1, x2, rfl, hx1, hx2⟩
        cases eval_var_eq hx1 rfl; cases eval_var_eq hx2 rfl; exact hr
      | conMiss _ _ _ _ _ _ _ hm _ => exact absurd rfl (hm [] rfl)
    · simp only [h128, ↓reduceIte, boolVal, decide_false] at hmc1 ⊢
      cases hmc1 with
      | conHit _ _ _ _ _ _ _ _ heq _ _ => simp at heq
      | conMiss _ _ _ _ _ _ _ _ hmc1' =>
        cases hmc1' with
        | conHit _ _ _ _ _ _ _ va _ hl h2 =>
          rw [vargs_0 hl] at h2
          rcases eval_matchE_inv h2 with ⟨vc2, hvc2, hmc2⟩
          rcases eval_prim_inv hvc2 with ⟨pvs2, hpvs2, hp2⟩
          rcases evalList_2_inv hpvs2 with ⟨p2a, p2b, rfl, hp2a, hp2b⟩
          cases eval_var_eq hp2a rfl; cases eval_int_eq hp2b
          simp [evalPrim] at hp2; subst hp2
          by_cases h2048 : c < 2048
          · simp only [h2048, ↓reduceIte, boolVal, decide_true] at hmc2 ⊢
            cases hmc2 with
            | conHit _ _ _ _ _ _ _ va2 _ hl2 hb2 =>
              rw [vargs_0 hl2] at hb2
              rcases eval_con_inv hb2 with ⟨cvs, hcvs, hr⟩
              rcases evalList_2_inv hcvs with ⟨b1, t1, rfl, hb1, ht1⟩
              have hb1_eq : b1 = Val.int (192 + Int.ediv c 64) := by
                have hp := eval_prim_int_bin hb1 (fun _ hv => eval_int_eq hv) (fun _ hv => by
                  have hp' := eval_prim_int_bin hv (fun _ hu => eval_var_eq hu rfl) (fun _ hu => eval_int_eq hu)
                  simp [evalPrim] at hp'; exact hp'.symm)
                simp [evalPrim] at hp; exact hp.symm
              rcases eval_con_inv ht1 with ⟨cvs2, hcvs2, ht1r⟩
              rcases evalList_2_inv hcvs2 with ⟨b2, t2, rfl, hb2', ht2⟩
              cases eval_var_eq ht2 rfl
              have hb2_eq : b2 = Val.int (128 + Int.emod c 64) := by
                have hp := eval_prim_int_bin hb2' (fun _ hv => eval_int_eq hv) (fun _ hv => by
                  have hp' := eval_prim_int_bin hv (fun _ hu => eval_var_eq hu rfl) (fun _ hu => eval_int_eq hu)
                  simp [evalPrim] at hp'; exact hp'.symm)
                simp [evalPrim] at hp; exact hp.symm
              subst hb1_eq; subst hb2_eq; subst ht1r; exact hr
            | conMiss _ _ _ _ _ _ _ hm _ => exact absurd rfl (hm [] rfl)
          · simp only [h2048, ↓reduceIte, boolVal, decide_false] at hmc2 ⊢
            cases hmc2 with
            | conHit _ _ _ _ _ _ _ _ heq _ _ => simp at heq
            | conMiss _ _ _ _ _ _ _ _ hmc2' =>
              cases hmc2' with
              | conHit _ _ _ _ _ _ _ va2 _ hl2 h3 =>
                rw [vargs_0 hl2] at h3
                rcases eval_matchE_inv h3 with ⟨vc3, hvc3, hmc3⟩
                rcases eval_prim_inv hvc3 with ⟨pvs3, hpvs3, hp3⟩
                rcases evalList_2_inv hpvs3 with ⟨p3a, p3b, rfl, hp3a, hp3b⟩
                cases eval_var_eq hp3a rfl; cases eval_int_eq hp3b
                simp [evalPrim] at hp3; subst hp3
                by_cases h65536 : c < 65536
                · simp only [h65536, ↓reduceIte, boolVal, decide_true] at hmc3 ⊢
                  cases hmc3 with
                  | conHit _ _ _ _ _ _ _ va3 _ hl3 hb3 =>
                    rw [vargs_0 hl3] at hb3
                    rcases eval_con_inv hb3 with ⟨cvs, hcvs, hr⟩
                    rcases evalList_2_inv hcvs with ⟨b1, t1, rfl, hb1, ht1⟩
                    have hb1_eq : b1 = Val.int (224 + Int.ediv c 4096) := by
                      have hp := eval_prim_int_bin hb1 (fun _ hv => eval_int_eq hv) (fun _ hv => by
                        have hp' := eval_prim_int_bin hv (fun _ hu => eval_var_eq hu rfl) (fun _ hu => eval_int_eq hu)
                        simp [evalPrim] at hp'; exact hp'.symm)
                      simp [evalPrim] at hp; exact hp.symm
                    rcases eval_con_inv ht1 with ⟨cvs2, hcvs2, ht1r⟩
                    rcases evalList_2_inv hcvs2 with ⟨b2, t2, rfl, hb2', ht2⟩
                    have hb2_eq : b2 = Val.int (128 + Int.emod (Int.ediv c 64) 64) := by
                      have hp := eval_prim_int_bin hb2' (fun _ hv => eval_int_eq hv) (fun _ hv => by
                        have hp' := eval_prim_int_bin hv (fun _ hu => by
                          have hp'' := eval_prim_int_bin hu (fun _ hw => eval_var_eq hw rfl) (fun _ hw => eval_int_eq hw)
                          simp [evalPrim] at hp''; exact hp''.symm) (fun _ hu => eval_int_eq hu)
                        simp [evalPrim] at hp'; exact hp'.symm)
                      simp [evalPrim] at hp; exact hp.symm
                    rcases eval_con_inv ht2 with ⟨cvs3, hcvs3, ht2r⟩
                    rcases evalList_2_inv hcvs3 with ⟨b3, t3, rfl, hb3', ht3⟩
                    cases eval_var_eq ht3 rfl
                    have hb3_eq : b3 = Val.int (128 + Int.emod c 64) := by
                      have hp := eval_prim_int_bin hb3' (fun _ hv => eval_int_eq hv) (fun _ hv => by
                        have hp' := eval_prim_int_bin hv (fun _ hu => eval_var_eq hu rfl) (fun _ hu => eval_int_eq hu)
                        simp [evalPrim] at hp'; exact hp'.symm)
                      simp [evalPrim] at hp; exact hp.symm
                    subst hb1_eq; subst hb2_eq; subst hb3_eq; subst ht2r; subst ht1r; exact hr
                  | conMiss _ _ _ _ _ _ _ hm _ => exact absurd rfl (hm [] rfl)
                · simp only [h65536, ↓reduceIte, boolVal, decide_false] at hmc3 ⊢
                  cases hmc3 with
                  | conHit _ _ _ _ _ _ _ _ heq _ _ => simp at heq
                  | conMiss _ _ _ _ _ _ _ _ hmc3' =>
                    cases hmc3' with
                    | conHit _ _ _ _ _ _ _ va3 _ hl3 hb4 =>
                      rw [vargs_0 hl3] at hb4
                      rcases eval_con_inv hb4 with ⟨cvs, hcvs, hr⟩
                      rcases evalList_2_inv hcvs with ⟨b1, t1, rfl, hb1, ht1⟩
                      have hb1_eq : b1 = Val.int (240 + Int.ediv c 262144) := by
                        have hp := eval_prim_int_bin hb1 (fun _ hv => eval_int_eq hv) (fun _ hv => by
                          have hp' := eval_prim_int_bin hv (fun _ hu => eval_var_eq hu rfl) (fun _ hu => eval_int_eq hu)
                          simp [evalPrim] at hp'; exact hp'.symm)
                        simp [evalPrim] at hp; exact hp.symm
                      rcases eval_con_inv ht1 with ⟨cvs2, hcvs2, ht1r⟩
                      rcases evalList_2_inv hcvs2 with ⟨b2, t2, rfl, hb2', ht2⟩
                      have hb2_eq : b2 = Val.int (128 + Int.emod (Int.ediv c 4096) 64) := by
                        have hp := eval_prim_int_bin hb2' (fun _ hv => eval_int_eq hv) (fun _ hv => by
                          have hp' := eval_prim_int_bin hv (fun _ hu => by
                            have hp'' := eval_prim_int_bin hu (fun _ hw => eval_var_eq hw rfl) (fun _ hw => eval_int_eq hw)
                            simp [evalPrim] at hp''; exact hp''.symm) (fun _ hu => eval_int_eq hu)
                          simp [evalPrim] at hp'; exact hp'.symm)
                        simp [evalPrim] at hp; exact hp.symm
                      rcases eval_con_inv ht2 with ⟨cvs3, hcvs3, ht2r⟩
                      rcases evalList_2_inv hcvs3 with ⟨b3, t3, rfl, hb3', ht3⟩
                      have hb3_eq : b3 = Val.int (128 + Int.emod (Int.ediv c 64) 64) := by
                        have hp := eval_prim_int_bin hb3' (fun _ hv => eval_int_eq hv) (fun _ hv => by
                          have hp' := eval_prim_int_bin hv (fun _ hu => by
                            have hp'' := eval_prim_int_bin hu (fun _ hw => eval_var_eq hw rfl) (fun _ hw => eval_int_eq hw)
                            simp [evalPrim] at hp''; exact hp''.symm) (fun _ hu => eval_int_eq hu)
                          simp [evalPrim] at hp'; exact hp'.symm)
                        simp [evalPrim] at hp; exact hp.symm
                      rcases eval_con_inv ht3 with ⟨cvs4, hcvs4, ht3r⟩
                      rcases evalList_2_inv hcvs4 with ⟨b4, t4, rfl, hb4', ht4⟩
                      cases eval_var_eq ht4 rfl
                      have hb4_eq : b4 = Val.int (128 + Int.emod c 64) := by
                        have hp := eval_prim_int_bin hb4' (fun _ hv => eval_int_eq hv) (fun _ hv => by
                          have hp' := eval_prim_int_bin hv (fun _ hu => eval_var_eq hu rfl) (fun _ hu => eval_int_eq hu)
                          simp [evalPrim] at hp'; exact hp'.symm)
                        simp [evalPrim] at hp; exact hp.symm
                      subst hb1_eq; subst hb2_eq; subst hb3_eq; subst hb4_eq
                      subst ht3r; subst ht2r; subst ht1r; exact hr
                    | conMiss _ _ _ _ _ _ _ hm _ => exact absurd rfl (hm [] rfl)
              | conMiss _ _ _ _ _ _ _ hm _ => exact absurd rfl (hm [] rfl)
        | conMiss _ _ _ _ _ _ _ hm _ => exact absurd rfl (hm [] rfl)

private theorem eval_utf8_encode_eq {cs r : Val}
    (h : Eval prog [("cs", cs)] fn_utf8_encode.body (Result.val r)) :
    ∃ csL : List Int, cs = declEncodeIntList csL ∧ r = declEncodeIntList (declUtf8Encode csL) := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing cs r with
  | ind n ih =>
    unfold fn_utf8_encode at hn; dsimp only at hn
    rcases evalN_matchE_inv hn with ⟨m1, hm1, vcs, hvcs, hm⟩
    cases evalN_var_eq hvcs rfl
    cases hm with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hnil =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases evalN_con_inv hnil with ⟨_, _, nvs, hnvs, hr⟩; rw [evalListN_0_inv hnvs] at hr; subst hr
      exact ⟨[], rfl, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hcp =>
        rcases vargs_2 hlen with ⟨c, rest, rfl⟩; subst heq
        rcases evalN_global_inv hcp with ⟨m3, hm3, cpvs, cpd, hcpvs, hcpl, _, hcpb⟩
        have h0cp : lookupProg prog "utf8-encode-cp" = some fn_utf8_encode_cp := rfl
        rw [h0cp] at hcpl; injection hcpl with hcpd; subst hcpd
        rcases evalListN_2_inv hcpvs with ⟨_, m4, _, hm4, v1, v2, rfl, hv1, hv2⟩
        cases evalN_var_eq hv1 rfl
        rcases evalN_global_inv hv2 with ⟨m5, hm5, evs, ed, hevs, hel, _, heb⟩
        have h0e : lookupProg prog "utf8-encode" = some fn_utf8_encode := rfl
        rw [h0e] at hel; injection hel with hed; subst hed
        rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩; cases evalN_var_eq he1 rfl
        have hlt : m5 < n := Nat.lt_trans hm5 (Nat.lt_trans hm4 (Nat.lt_trans hm3
          (Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1))))
        rcases ih m5 hlt heb with ⟨restL, rfl, rfl⟩
        rcases eval_utf8_encode_cp_eq rfl (evalN_to_eval hcpb) with ⟨ci, rfl, rfl⟩
        exact ⟨ci :: restL, rfl, rfl⟩
      | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3

private theorem declUtf8EncodeCp_nonneg {c : Int} (hc : 0 ≤ c) {ts : List Int}
    (ht : ∀ t ∈ ts, 0 ≤ t) : ∀ b ∈ declUtf8EncodeCp c ts, 0 ≤ b := by
  intro b hb
  unfold declUtf8EncodeCp at hb
  split at hb
  · cases hb with | head => exact hc | tail _ h => exact ht b h
  · split at hb
    · cases hb with
      | head => exact Int.add_nonneg (by decide) (Int.ediv_nonneg hc (by decide))
      | tail _ h1 => cases h1 with
        | head => exact Int.add_nonneg (by decide) (Int.emod_nonneg c (by decide))
        | tail _ h2 => exact ht b h2
    · split at hb
      · cases hb with
        | head => exact Int.add_nonneg (by decide) (Int.ediv_nonneg hc (by decide))
        | tail _ h1 => cases h1 with
          | head => exact Int.add_nonneg (by decide) (Int.emod_nonneg (Int.ediv c 64) (by decide))
          | tail _ h2 => cases h2 with
            | head => exact Int.add_nonneg (by decide) (Int.emod_nonneg c (by decide))
            | tail _ h3 => exact ht b h3
      · cases hb with
        | head => exact Int.add_nonneg (by decide) (Int.ediv_nonneg hc (by decide))
        | tail _ h1 => cases h1 with
          | head => exact Int.add_nonneg (by decide) (Int.emod_nonneg (Int.ediv c 4096) (by decide))
          | tail _ h2 => cases h2 with
            | head => exact Int.add_nonneg (by decide) (Int.emod_nonneg (Int.ediv c 64) (by decide))
            | tail _ h3 => cases h3 with
              | head => exact Int.add_nonneg (by decide) (Int.emod_nonneg c (by decide))
              | tail _ h4 => exact ht b h4

private theorem declUtf8Encode_nonneg {cs : List Int} (h : ∀ c ∈ cs, 0 ≤ c) :
    ∀ b ∈ declUtf8Encode cs, 0 ≤ b := by
  induction cs with
  | nil => intro _ hb; cases hb
  | cons c rest ih =>
    exact declUtf8EncodeCp_nonneg (h c (List.Mem.head _)) (ih (fun x hx => h x (List.Mem.tail _ hx)))

private theorem nonNegIntList_of_all_nonneg {bs : List Int} (h : ∀ b ∈ bs, 0 ≤ b) :
    NonNegIntList (declEncodeIntList bs) := by
  induction bs with
  | nil => exact NonNegIntList.nil
  | cons b rest ih =>
    have hb : 0 ≤ b := h b (List.Mem.head _)
    have hbeq : b = ↑b.toNat := by omega
    rw [declEncodeIntList, hbeq]
    exact NonNegIntList.cons b.toNat _ (ih (fun x hx => h x (List.Mem.tail _ hx)))

private theorem nonNegIntList_declEncodeIntList_inv {csL : List Int}
    (h : NonNegIntList (declEncodeIntList csL)) : ∀ c ∈ csL, 0 ≤ c := by
  induction csL with
  | nil => intro _ hm; cases hm
  | cons c rest ih =>
    generalize heq : declEncodeIntList (c :: rest) = v at h
    cases h with
    | nil => simp [declEncodeIntList] at heq
    | cons k rest' hrest =>
      simp only [declEncodeIntList] at heq
      injection heq with _ hargs; injection hargs with hc htl; injection htl with htl' _
      injection hc with hc'; subst hc'; subst htl'
      intro x hx
      cases hx with
      | head => omega
      | tail _ hx' => exact ih hrest x hx'

private theorem eval_utf8_encode_nonneg {cs r : Val} (hcs : NonNegIntList cs)
    (h : Eval prog [("cs", cs)] fn_utf8_encode.body (Result.val r)) :
    NonNegIntList r := by
  rcases eval_utf8_encode_eq h with ⟨csL, rfl, rfl⟩
  exact nonNegIntList_of_all_nonneg (declUtf8Encode_nonneg (nonNegIntList_declEncodeIntList_inv hcs))

private theorem eval_nth_byte_eq : ∀ {bs : List Nat} {idx : Nat} {r : Val},
    Eval prog [("bs", encodeValList (bs.map (fun k : Nat => Val.int ↑k))), ("i", Val.int ↑idx)]
      fn_nth_byte.body (Result.val r) →
    r = Val.int ↑(bs.getD idx 0) := by
  intro bs
  induction bs with
  | nil =>
    intro idx r h
    unfold fn_nth_byte at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vbs, hvbs, hm⟩; cases eval_var_eq hvbs rfl
    cases hm with
    | conHit _ _ _ _ _ _ _ _ _ _ hz => exact eval_int_eq hz
    | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
  | cons b rest ih =>
    intro idx r h
    unfold fn_nth_byte at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vbs, hvbs, hm⟩; cases eval_var_eq hvbs rfl
    cases hm with
    | conHit _ _ _ _ _ _ _ _ heq _ _ => simp [encodeValList] at heq
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ _ vargs heq hlen hif =>
        rcases vargs_2 hlen with ⟨b', rest', rfl⟩
        injection heq with _ hargs; injection hargs with hb' hrest'
        injection hrest' with hrest''; subst hb'; subst hrest''
        rcases eval_matchE_inv hif with ⟨veq, hveq, hmeq⟩
        rcases eval_prim_inv hveq with ⟨pvs, hpvs, hp⟩
        rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
        cases eval_var_eq hp1 rfl; cases eval_int_eq hp2
        simp [evalPrim] at hp; subst hp
        cases idx with
        | zero =>
          simp [boolVal] at hmeq
          cases hmeq with
          | conHit _ _ _ _ _ _ _ _ _ _ hret =>
            cases eval_var_eq hret rfl; rfl
          | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
        | succ j =>
          simp [boolVal] at hmeq
          cases hmeq with
          | conHit _ _ _ _ _ _ _ _ heq' _ _ =>
            split at heq'
            · omega
            · simp at heq'
          | conMiss _ _ _ _ _ _ _ _ hmeq2 =>
            cases hmeq2 with
            | conHit _ _ _ _ _ _ _ _ _ _ hrec =>
              rcases eval_global_inv hrec with ⟨rvs, rd, hrvs, hrl, _, hrb⟩
              have h0nb : lookupProg prog "nth-byte" = some fn_nth_byte := rfl
              rw [h0nb] at hrl; injection hrl with hrd; subst hrd
              rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
              cases eval_var_eq hr1 rfl
              rcases eval_prim_inv hr2 with ⟨svs, hsvs, hsp⟩
              rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
              cases eval_var_eq hs1 rfl; cases eval_int_eq hs2
              simp [evalPrim] at hsp; subst hsp
              exact ih hrb
            | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
      | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [Val.int ↑b, encodeValList (rest.map (fun k : Nat => Val.int ↑k))] rfl)

private theorem evalN_whnf_nat_value_nonneg {n : Nat} {s e r : Val}
    (hwhnf : ∀ {m : Nat} {w : Val}, m < n →
      EvalN prog m [("s", s), ("e", e)] fn_whnf.body (Result.val w) → SafeVal w)
    (h : EvalN prog n [("s", s), ("e", e)] fn_whnf_nat_value.body (Result.val (Val.con "Some" [r]))) :
    ∃ k : Nat, r = Val.int ↑k := by
  unfold fn_whnf_nat_value at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vw, hvw, hmw⟩
  rcases evalN_global_inv hvw with ⟨m2, hm2, wvs, wd, hwvs, hwl, _, hwb⟩
  have h0w : lookupProg prog "whnf" = some fn_whnf := rfl
  rw [h0w] at hwl; injection hwl with hwd; subst hwd
  rcases evalListN_2_inv hwvs with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
  cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
  have hsw : SafeVal vw := hwhnf (Nat.lt_trans hm2 hm1) hwb
  cases hmw with
  | conHit _ _ _ _ _ _ _ vargs _ heq hlen hsome =>
    rcases vargs_1 hlen with ⟨nv, rfl⟩; subst heq
    rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs, hr⟩
    rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩
    cases evalN_var_eq hs1 rfl
    injection hr with _ hargs; injection hargs with hr'; subst hr'
    exact safeVal_natLit_inv hsw
  | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
    cases hmw2 with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hif =>
      rcases vargs_2 hlen with ⟨c, ls, rfl⟩; subst heq
      rcases evalN_matchE_inv hif with ⟨_, _, _, _, hmif⟩
      cases hmif with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hsome0 =>
        rcases evalN_con_inv hsome0 with ⟨_, _, svs, hsvs, hr⟩
        rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩
        cases evalN_int_eq hs1
        injection hr with _ hargs; injection hargs with hr'; subst hr'
        exact ⟨0, rfl⟩
      | conMiss _ _ _ _ _ _ _ _ _ hmif2 =>
        cases hmif2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
          rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
        | conMiss _ _ _ _ _ _ _ _ _ hmif3 => cases hmif3
    | conMiss _ _ _ _ _ _ _ _ _ hmw3 =>
      cases hmw3 with
      | default _ _ _ _ _ _ hnone =>
        rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr

private theorem exprSafe_con_other {natVars strVars : List String} {tag : String} {args : List Expr}
    (h1 : tag ≠ "NatLit") (h2 : tag ≠ "StrLit") (h3 : tag ≠ "ByteArrayLit")
    (h : exprSafe natVars strVars (Expr.con tag args) = true) :
    exprListSafe natVars strVars args = true := by
  unfold exprSafe at h
  cases htag1 : (tag == "NatLit")
  · cases htag2 : (tag == "StrLit")
    · cases htag3 : (tag == "ByteArrayLit")
      · simp [h1, h3] at h; exact h
      · exact absurd (eq_of_beq htag3) h3
    · exact absurd (eq_of_beq htag2) h2
  · exact absurd (eq_of_beq htag1) h1

private theorem clauseListSafe_con_other {natVars strVars : List String}
    {tag : String} {vars : List String} {body : Expr} {rest : List Clause}
    (h1 : tag ≠ "NatLit" ∨ vars.length ≠ 1) (h2 : tag ≠ "StrLit" ∨ vars.length ≠ 1)
    (h3 : tag ≠ "ByteArrayLit" ∨ vars.length ≠ 1)
    (h : clauseListSafe natVars strVars (Clause.con tag vars body :: rest) = true) :
    exprSafe (natVars.filter (fun w => !vars.contains w))
      (strVars.filter (fun w => !vars.contains w)) body = true := by
  have hnot1 : ¬ (tag = "NatLit" ∧ vars.length = 1) := by
    intro ⟨a, b⟩; rcases h1 with h1 | h1; exact h1 a; exact h1 b
  have hnot2 : ¬ (tag = "StrLit" ∧ vars.length = 1) := by
    intro ⟨a, b⟩; rcases h2 with h2 | h2; exact h2 a; exact h2 b
  have hnot3 : ¬ (tag = "ByteArrayLit" ∧ vars.length = 1) := by
    intro ⟨a, b⟩; rcases h3 with h3 | h3; exact h3 a; exact h3 b
  match tag, vars with
  | "NatLit", [_] => exact absurd ⟨rfl, rfl⟩ hnot1
  | "StrLit", [_] => exact absurd ⟨rfl, rfl⟩ hnot2
  | "ByteArrayLit", [_] => exact absurd ⟨rfl, rfl⟩ hnot3
  | tag, [] => simp only [clauseListSafe, Bool.and_eq_true] at h; exact h.1
  | tag, _ :: _ :: _ => simp only [clauseListSafe, Bool.and_eq_true] at h; exact h.1
  | tag, [x] =>
    have ht1 : tag ≠ "NatLit" := fun ht => hnot1 ⟨ht, rfl⟩
    have ht2 : tag ≠ "StrLit" := fun ht => hnot2 ⟨ht, rfl⟩
    have ht3 : tag ≠ "ByteArrayLit" := fun ht => hnot3 ⟨ht, rfl⟩
    unfold clauseListSafe at h
    split at h
    · rename_i heq; cases heq
    · rename_i heq; injection heq with hcl; cases hcl
    · rename_i heq; injection heq with hcl; injection hcl with htag _; exact absurd htag ht1
    · rename_i heq; injection heq with hcl; injection hcl with htag _; exact absurd htag ht2
    · rename_i heq; injection heq with hcl; injection hcl with htag _; exact absurd htag ht3
    · rename_i heq; injection heq with hcl _; injection hcl with _ hvs hb
      subst hvs; subst hb; exact (Bool.and_eq_true _ _ |>.mp h).1

private theorem clauseListSafe_tail {natVars strVars : List String}
    {c : Clause} {rest : List Clause}
    (h : clauseListSafe natVars strVars (c :: rest) = true) :
    clauseListSafe natVars strVars rest = true := by
  cases c with
  | default body => simp only [clauseListSafe, Bool.and_eq_true] at h; exact h.2
  | con tag vars body =>
    unfold clauseListSafe at h
    split at h
    · rename_i heq; cases heq
    · rename_i heq; injection heq with _ hrest; subst hrest; exact (Bool.and_eq_true _ _ |>.mp h).2
    · rename_i heq; injection heq with _ hrest; subst hrest; exact (Bool.and_eq_true _ _ |>.mp h).2
    · rename_i heq; injection heq with _ hrest; subst hrest; exact (Bool.and_eq_true _ _ |>.mp h).2
    · rename_i heq; injection heq with _ hrest; subst hrest; exact (Bool.and_eq_true _ _ |>.mp h).2
    · rename_i heq; injection heq with _ hrest; subst hrest; exact (Bool.and_eq_true _ _ |>.mp h).2

private theorem safeEnv_1 {x : String} {v : Val} (hv : SafeVal v) :
    SafeEnv [] [] [(x, v)] :=
  safeEnv_nil_vars (fun p hp => by cases hp with | head => exact hv | tail _ h0 => cases h0)

private theorem safeEnv_2 {x1 x2 : String} {v1 v2 : Val} (h1 : SafeVal v1) (h2 : SafeVal v2) :
    SafeEnv [] [] [(x1, v1), (x2, v2)] :=
  safeEnv_nil_vars (fun p hp => by
    cases hp with | head => exact h1 | tail _ hp1 => cases hp1 with | head => exact h2 | tail _ h0 => cases h0)

private theorem safeEnv_3 {x1 x2 x3 : String} {v1 v2 v3 : Val}
    (h1 : SafeVal v1) (h2 : SafeVal v2) (h3 : SafeVal v3) :
    SafeEnv [] [] [(x1, v1), (x2, v2), (x3, v3)] :=
  safeEnv_nil_vars (fun p hp => by
    cases hp with
    | head => exact h1
    | tail _ hp1 => cases hp1 with | head => exact h2 | tail _ hp2 => cases hp2 with | head => exact h3 | tail _ h0 => cases h0)

private theorem evalListN_5_inv {n : Nat} {env : Env} {e1 e2 e3 e4 e5 : Expr} {vs : List Val}
    (h : EvalListN prog n env [e1, e2, e3, e4, e5] vs) :
    ∃ m1 m2 m3 m4 m5, m1 < n ∧ m2 < n ∧ m3 < n ∧ m4 < n ∧ m5 < n ∧
      ∃ v1 v2 v3 v4 v5, vs = [v1, v2, v3, v4, v5] ∧
        EvalN prog m1 env e1 (Result.val v1) ∧ EvalN prog m2 env e2 (Result.val v2) ∧
        EvalN prog m3 env e3 (Result.val v3) ∧ EvalN prog m4 env e4 (Result.val v4) ∧
        EvalN prog m5 env e5 (Result.val v5) := by
  cases h with
  | cons m _ _ _ v1 _ h1 hr =>
    rcases evalListN_4_inv hr with ⟨m2, m3, m4, m5, hm2, hm3, hm4, hm5, v2, v3, v4, v5, rfl, h2, h3, h4, h5⟩
    exact ⟨m, m2, m3, m4, m5, Nat.lt_succ_self m,
      Nat.lt_trans hm2 (Nat.lt_succ_self m), Nat.lt_trans hm3 (Nat.lt_succ_self m),
      Nat.lt_trans hm4 (Nat.lt_succ_self m), Nat.lt_trans hm5 (Nat.lt_succ_self m),
      v1, v2, v3, v4, v5, rfl, h1, h2, h3, h4, h5⟩

private theorem evalN_safe :
    ∀ (n : Nat),
      (∀ {natVars strVars : List String} {env : Env} {e : Expr} {r : Val},
        exprSafe natVars strVars e = true →
        SafeEnv natVars strVars env →
        EvalN prog n env e (Result.val r) →
        SafeVal r) ∧
      (∀ {natVars strVars : List String} {env : Env} {es : List Expr} {vs : List Val},
        exprListSafe natVars strVars es = true →
        SafeEnv natVars strVars env →
        EvalListN prog n env es vs →
        ∀ v ∈ vs, SafeVal v) ∧
      (∀ {natVars strVars : List String} {env : Env} {v : Val} {cls : List Clause} {r : Val},
        clauseListSafe natVars strVars cls = true →
        SafeEnv natVars strVars env →
        SafeVal v →
        MatchClauseN prog n env v cls (Result.val r) →
        SafeVal r) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro natVars strVars env e r hsafe henv hev
      cases hev with
      | int _ _ _ => exact SafeVal.int _
      | var _ _ _ _ hl => exact lookupEnv_safe henv.1 hl
      | lam _ _ _ _ =>
        simp only [exprSafe] at hsafe
        exact SafeVal.closure _ _ _ hsafe henv.1
      | prim m _ _ _ _ _ _ hp => exact evalPrim_safe hp
      | con m _ tag args vs hargs =>
        have hlt : m < m + 1 := Nat.lt_succ_self m
        by_cases hnl : tag = "NatLit"
        · subst hnl
          match args with
          | [Expr.int k] =>
            simp only [exprSafe, decide_eq_true_eq] at hsafe
            rcases evalListN_1_inv hargs with ⟨_, _, v1, rfl, hv1⟩
            cases evalN_int_eq hv1
            have hk : Val.int k = Val.int ↑k.toNat := congrArg Val.int (by omega)
            rw [hk]; exact SafeVal.natLit k.toNat
          | [] => simp [exprSafe] at hsafe
          | [Expr.var _] | [Expr.con _ _] | [Expr.global _ _] | [Expr.prim _ _]
          | [Expr.lam _ _] | [Expr.letE _ _ _] | [Expr.abort _ _] | [Expr.matchE _ _]
          | [Expr.call _ _] | _ :: _ :: _ => simp [exprSafe] at hsafe
        · by_cases hsl : tag = "StrLit"
          · subst hsl; simp [exprSafe] at hsafe
          · by_cases hbal : tag = "ByteArrayLit"
            · subst hbal
              match args with
              | [Expr.global "utf8-encode" [Expr.var x]] =>
                simp only [exprSafe] at hsafe
                rcases evalListN_1_inv hargs with ⟨_, _, v1, rfl, hv1⟩
                rcases evalN_global_inv hv1 with ⟨_, _, evs, ed, hevs, hel, _, heb⟩
                have h0u : lookupProg prog "utf8-encode" = some fn_utf8_encode := rfl
                rw [h0u] at hel; injection hel with hed; subst hed
                rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩
                rcases henv.2.2 x hsafe with ⟨cs, hcsx, hnn⟩
                cases evalN_var_eq he1 hcsx
                exact SafeVal.byteArrayLit v1 (eval_utf8_encode_nonneg hnn (evalN_to_eval heb))
              | [] => simp [exprSafe] at hsafe
              | [Expr.int _] | [Expr.var _] | [Expr.con _ _] | [Expr.prim _ _]
              | [Expr.lam _ _] | [Expr.letE _ _ _] | [Expr.abort _ _] | [Expr.matchE _ _]
              | [Expr.call _ _] | _ :: _ :: _ => simp [exprSafe] at hsafe
              | [Expr.global g' gargs] =>
                by_cases hg' : g' = "utf8-encode"
                · subst hg'
                  match gargs with
                  | [Expr.var x] =>
                    simp only [exprSafe] at hsafe
                    rcases evalListN_1_inv hargs with ⟨_, _, v1, rfl, hv1⟩
                    rcases evalN_global_inv hv1 with ⟨_, _, evs, ed, hevs, hel, _, heb⟩
                    have h0u : lookupProg prog "utf8-encode" = some fn_utf8_encode := rfl
                    rw [h0u] at hel; injection hel with hed; subst hed
                    rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩
                    rcases henv.2.2 x hsafe with ⟨cs, hcsx, hnn⟩
                    cases evalN_var_eq he1 hcsx
                    exact SafeVal.byteArrayLit v1 (eval_utf8_encode_nonneg hnn (evalN_to_eval heb))
                  | [] | [Expr.int _] | [Expr.con _ _] | [Expr.global _ _] | [Expr.prim _ _]
                  | [Expr.lam _ _] | [Expr.letE _ _ _] | [Expr.abort _ _] | [Expr.matchE _ _]
                  | [Expr.call _ _] | _ :: _ :: _ => simp [exprSafe] at hsafe
                · unfold exprSafe at hsafe; split at hsafe <;> simp_all
            · have hlsafe : exprListSafe natVars strVars args = true :=
                exprSafe_con_other hnl hsl hbal hsafe
              exact SafeVal.con tag vs hnl hsl hbal ((ih m hlt).2.1 hlsafe henv hargs)
      | letE m _ x e1 e2 v1 _ h1 h2 =>
        simp only [exprSafe, Bool.and_eq_true] at hsafe
        have hv1 := (ih m (Nat.lt_succ_self m)).1 hsafe.1 henv h1
        exact (ih m (Nat.lt_succ_self m)).1 hsafe.2 (safeEnv_cons_gen (x := x) henv hv1) h2
      | matchE m _ scrut cls v _ hs hm =>
        simp only [exprSafe, Bool.and_eq_true] at hsafe
        have hv := (ih m (Nat.lt_succ_self m)).1 hsafe.1 henv hs
        exact (ih m (Nat.lt_succ_self m)).2.2 hsafe.2 henv hv hm
      | call m _ f args ps body cenv vs _ hf hargs _ hbody =>
        simp only [exprSafe, Bool.and_eq_true] at hsafe
        have hlt := Nat.lt_succ_self m
        have hsf := (ih m hlt).1 hsafe.1 henv hf
        have hsvs := (ih m hlt).2.1 hsafe.2 henv hargs
        cases hsf with
        | closure _ _ _ hbsafe hcenv =>
          have he : SafeEnv [] [] (ps.zip vs ++ cenv) :=
            safeEnv_nil_vars (fun p hp => by
              rcases List.mem_append.mp hp with h1 | h2
              · exact hsvs p.2 (List.of_mem_zip h1).2
              · exact hcenv p h2)
          exact (ih m hlt).1 hbsafe he hbody
      | global m _ g args vs d _ hargs hl hlen_p hbody =>
        have hlt := Nat.lt_succ_self m
        have hnotf : isForbiddenFn g = false := by
          unfold exprSafe at hsafe
          cases hf : isForbiddenFn g with
          | false => rfl
          | true => simp [hf] at hsafe
        by_cases hspec : isSpecialLitFn g = false
        · have hlsafe : exprListSafe natVars strVars args = true := by
            unfold exprSafe at hsafe
            have h1 : g ≠ "nat-lit-expand" := fun h => by subst h; simp [isSpecialLitFn] at hspec
            have h2 : g ≠ "str-lit-expand" := fun h => by subst h; simp [isSpecialLitFn] at hspec
            have h3 : g ≠ "nat-lit-vs" := fun h => by subst h; simp [isSpecialLitFn] at hspec
            have h4 : g ≠ "str-vs" := fun h => by subst h; simp [isSpecialLitFn] at hspec
            have h5 : g ≠ "char-list" := fun h => by subst h; simp [isSpecialLitFn] at hspec
            have h6 : g ≠ "natop-compute" := fun h => by subst h; simp [isSpecialLitFn] at hspec
            have h7 : g ≠ "byte-array-data-expand" := fun h => by subst h; simp [isSpecialLitFn] at hspec
            have h8 : g ≠ "uint8-list" := fun h => by subst h; simp [isSpecialLitFn] at hspec
            simp [hnotf, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
              beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6,
              beq_false_of_ne h7, beq_false_of_ne h8] at hsafe
            exact hsafe
          have hsvs := (ih m hlt).2.1 hlsafe henv hargs
          have hdsafe := lookupProg_safeCheck progSafeCheck_prog hl hnotf hspec
          have he : SafeEnv [] [] (d.params.zip vs) :=
            safeEnv_nil_vars (fun p hp => hsvs p.2 (List.of_mem_zip hp).2)
          exact (ih m hlt).1 hdsafe he hbody
        · -- g is one of the 11 special literal functions
          simp only [isSpecialLitFn, Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hspec
          rcases hspec with (((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
          · -- nat-lit-expand
            have h0 : lookupProg prog "nat-lit-expand" = some fn_nat_lit_expand := rfl
            rw [h0] at hl; injection hl with hd; subst hd
            match args with
            | [e1, Expr.var x] =>
              have hsafe' : natVars.contains x = true ∧ exprSafe natVars strVars e1 = true := by
                unfold exprSafe at hsafe; simpa [isForbiddenFn] using hsafe
              rcases evalListN_2_inv hargs with ⟨_, _, _, _, v1, v2, rfl, _, hv2⟩
              rcases henv.2.1 x hsafe'.1 with ⟨k, hkx⟩
              cases evalN_var_eq hv2 hkx
              exact safeVal_nat_lit_expand (evalN_to_eval hbody)
            | [] | [_] | [_, Expr.int _] | [_, Expr.con _ _] | [_, Expr.global _ _]
            | [_, Expr.prim _ _] | [_, Expr.lam _ _] | [_, Expr.letE _ _ _]
            | [_, Expr.abort _ _] | [_, Expr.matchE _ _] | [_, Expr.call _ _] | _ :: _ :: _ :: _ =>
              unfold exprSafe at hsafe; simp [isForbiddenFn] at hsafe
          · -- str-lit-expand
            have h0 : lookupProg prog "str-lit-expand" = some fn_str_lit_expand := rfl
            rw [h0] at hl; injection hl with hd; subst hd
            match args with
            | [e1, Expr.var x] =>
              have hsafe' : strVars.contains x = true ∧ exprSafe natVars strVars e1 = true := by
                unfold exprSafe at hsafe; simpa [isForbiddenFn] using hsafe
              rcases evalListN_2_inv hargs with ⟨_, _, _, _, v1, v2, rfl, _, hv2⟩
              rcases henv.2.2 x hsafe'.1 with ⟨cs, hcsx, hnn⟩
              cases evalN_var_eq hv2 hcsx
              exact safeVal_str_lit_expand hnn (evalN_to_eval hbody)
            | [] | [_] | [_, Expr.int _] | [_, Expr.con _ _] | [_, Expr.global _ _]
            | [_, Expr.prim _ _] | [_, Expr.lam _ _] | [_, Expr.letE _ _ _]
            | [_, Expr.abort _ _] | [_, Expr.matchE _ _] | [_, Expr.call _ _] | _ :: _ :: _ :: _ =>
              unfold exprSafe at hsafe; simp [isForbiddenFn] at hsafe
          · -- char-list (forbidden directly in exprSafe)
            unfold exprSafe at hsafe; simp [isForbiddenFn] at hsafe
          · -- str-vs
            have h0 : lookupProg prog "str-vs" = some fn_str_vs := rfl
            rw [h0] at hl; injection hl with hd; subst hd
            match args with
            | [e1, Expr.var x, e3, e4] =>
              have hsafe' : strVars.contains x = true ∧ exprSafe natVars strVars e1 = true ∧
                  exprSafe natVars strVars e3 = true ∧ exprSafe natVars strVars e4 = true := by
                unfold exprSafe at hsafe
                have htmp : ((strVars.contains x && exprSafe natVars strVars e1) && exprSafe natVars strVars e3) &&
                    exprSafe natVars strVars e4 = true := by
                  simpa [isForbiddenFn] using hsafe
                simp only [Bool.and_eq_true] at htmp
                exact ⟨htmp.1.1.1, htmp.1.1.2, htmp.1.2, htmp.2⟩
              rcases evalListN_4_inv hargs with ⟨m1, _, m3, m4, hm1, _, hm3, hm4, v1, v2, v3, v4, rfl, hv1, hv2, hv3, hv4⟩
              rcases henv.2.2 x hsafe'.1 with ⟨cs, hcsx, hnn⟩
              cases evalN_var_eq hv2 hcsx
              have hsv1 := (ih m1 (Nat.lt_trans hm1 hlt)).1 hsafe'.2.1 henv hv1
              have hsv3 := (ih m3 (Nat.lt_trans hm3 hlt)).1 hsafe'.2.2.1 henv hv3
              -- Unfold fn_str_vs: calls str-lit-expand, then defeq (or False)
              unfold fn_str_vs at hbody; dsimp only at hbody
              rcases evalN_matchE_inv hbody with ⟨m5, hm5, ve, hve, hme⟩
              rcases evalN_global_inv hve with ⟨_, _, svs, sd, hsvs, hsl, _, hsb⟩
              have h0se : lookupProg prog "str-lit-expand" = some fn_str_lit_expand := rfl
              rw [h0se] at hsl; injection hsl with hsd; subst hsd
              rcases evalListN_2_inv hsvs with ⟨_, _, _, _, se1, se2, rfl, _, hse2⟩
              cases evalN_var_eq hse2 rfl
              have hsve := safeVal_str_lit_expand hnn (evalN_to_eval hsb)
              cases hme with
              | conHit m6 _ _ _ _ _ _ evargs _ eheq ehlen hif =>
                rcases vargs_1 ehlen with ⟨x0, rfl⟩; subst eheq
                have hsx0 : SafeVal x0 := safeVal_con_mem hsve (List.Mem.head _)
                have hdefeq_safe : exprSafe [] [] fn_defeq.body = true :=
                  lookupProg_safeCheck progSafeCheck_prog (g := "defeq") rfl rfl rfl
                rcases evalN_matchE_inv hif with ⟨m7, hm7, _, _, hmif⟩
                cases hmif with
                | conHit m8 _ _ _ _ _ _ _ _ _ _ hd1 =>
                  rcases evalN_global_inv hd1 with ⟨m9, hm9, dvs, dd, hdvs, hdl, _, hdb⟩
                  have h0d : lookupProg prog "defeq" = some fn_defeq := rfl
                  rw [h0d] at hdl; injection hdl with hdd; subst hdd
                  rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1', hd2', hd3'⟩
                  cases evalN_var_eq hd1' rfl; cases evalN_var_eq hd2' rfl; cases evalN_var_eq hd3' rfl
                  have hlt9 : m9 < m + 1 := Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self m8)
                    (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self m6) (Nat.lt_trans hm5 hlt))))
                  exact (ih m9 hlt9).1 hdefeq_safe (safeEnv_3 hsv1 hsx0 hsv3) hdb
                | conMiss _ _ _ _ _ _ _ _ _ hmif2 =>
                  cases hmif2 with
                  | conHit m8 _ _ _ _ _ _ _ _ _ _ hd2 =>
                    rcases evalN_global_inv hd2 with ⟨m9, hm9, dvs, dd, hdvs, hdl, _, hdb⟩
                    have h0d : lookupProg prog "defeq" = some fn_defeq := rfl
                    rw [h0d] at hdl; injection hdl with hdd; subst hdd
                    rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1', hd2', hd3'⟩
                    cases evalN_var_eq hd1' rfl; cases evalN_var_eq hd2' rfl; cases evalN_var_eq hd3' rfl
                    have hlt9 : m9 < m + 1 := Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self m8)
                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm7
                        (Nat.lt_trans (Nat.lt_succ_self m6) (Nat.lt_trans hm5 hlt)))))
                    exact (ih m9 hlt9).1 hdefeq_safe (safeEnv_3 hsv1 hsv3 hsx0) hdb
                  | conMiss _ _ _ _ _ _ _ _ _ hmif3 => cases hmif3
              | conMiss _ _ _ _ _ _ _ _ _ hme2 =>
                cases hme2 with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hf =>
                  rcases evalN_con_inv hf with ⟨_, _, nvs, hnvs, hr⟩
                  rw [evalListN_0_inv hnvs] at hr; subst hr
                  exact safeVal_boolVal false
                | conMiss _ _ _ _ _ _ _ _ _ hme3 => cases hme3
            | [] | [_] | [_, _] | [_, _, _]
            | [_, Expr.int _, _, _] | [_, Expr.con _ _, _, _] | [_, Expr.global _ _, _, _]
            | [_, Expr.prim _ _, _, _] | [_, Expr.lam _ _, _, _] | [_, Expr.letE _ _ _, _, _]
            | [_, Expr.abort _ _, _, _] | [_, Expr.matchE _ _, _, _] | [_, Expr.call _ _, _, _]
            | _ :: _ :: _ :: _ :: _ :: _ =>
              unfold exprSafe at hsafe; simp [isForbiddenFn] at hsafe
          · -- nat-lit-vs: always returns True or False (via and / defeq)
            have h0 : lookupProg prog "nat-lit-vs" = some fn_nat_lit_vs := rfl
            rw [h0] at hl; injection hl with hd; subst hd
            match args with
            | [e1, Expr.var x, e3] =>
              have hsafe' : natVars.contains x = true ∧ exprSafe natVars strVars e1 = true ∧
                  exprSafe natVars strVars e3 = true := by
                unfold exprSafe at hsafe
                have htmp : (natVars.contains x && exprSafe natVars strVars e1) &&
                    exprSafe natVars strVars e3 = true := by
                  simpa [isForbiddenFn] using hsafe
                simp only [Bool.and_eq_true] at htmp
                exact ⟨htmp.1.1, htmp.1.2, htmp.2⟩
              rcases evalListN_3_inv hargs with ⟨m1, _, m3, hm1, _, hm3, v1, v2, v3, rfl, hv1, hv2, hv3⟩
              rcases henv.2.1 x hsafe'.1 with ⟨k, hkx⟩
              cases evalN_var_eq hv2 hkx
              have hsv1 := (ih m1 (Nat.lt_trans hm1 hlt)).1 hsafe'.2.1 henv hv1
              have hsv3 := (ih m3 (Nat.lt_trans hm3 hlt)).1 hsafe'.2.2 henv hv3
              unfold fn_nat_lit_vs at hbody; dsimp only at hbody
              rcases evalN_bool_match_inv hbody with ⟨_, mb, _, hmb, ⟨_, hm_head⟩ | ⟨_, rfl⟩⟩
              · rcases evalN_matchE_inv hm_head with ⟨m4, hm4, _, _, hmh⟩
                cases hmh with
                | conHit m5 _ _ _ _ _ _ cvargs _ _ chlen hand1 =>
                  rcases vargs_2 chlen with ⟨c, ls, rfl⟩
                  rcases evalN_bool_match_inv hand1 with ⟨_, mb2, _, hmb2, ⟨_, hlet⟩ | ⟨_, rfl⟩⟩
                  · rcases evalN_letE_inv hlet with ⟨m6, hm6, vargs', hvargs', hif0⟩
                    have hsafe_aa : exprSafe [] [] fn_app_args.body = true :=
                      lookupProg_safeCheck progSafeCheck_prog (g := "app-args") rfl rfl rfl
                    rcases evalN_global_inv hvargs' with ⟨m7, hm7, aavs, aad, haavs, haal, _, haab⟩
                    have h0aa : lookupProg prog "app-args" = some fn_app_args := rfl
                    rw [h0aa] at haal; injection haal with haad; subst haad
                    rcases evalListN_1_inv haavs with ⟨_, _, aa1, rfl, haa1⟩
                    cases evalN_var_eq haa1 rfl
                    have hlt7 : m7 < m + 1 := Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hmb2
                      (Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans hm4 (Nat.lt_trans hmb hlt)))))
                    have hsvargs' := (ih m7 hlt7).1 hsafe_aa (safeEnv_1 hsv3) haab
                    rcases evalN_matchE_inv hif0 with ⟨m8, hm8, veq0, hveq0, hmeq0⟩
                    rcases evalN_prim_inv hveq0 with ⟨_, _, pvs, hpvs, hp⟩
                    rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                    cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2
                    simp [evalPrim] at hp; subst hp
                    cases k with
                    | zero =>
                      simp [boolVal] at hmeq0
                      cases hmeq0 with
                      | conHit _ _ _ _ _ _ _ _ _ _ _ hand0 =>
                        rcases evalN_bool_match_inv hand0 with ⟨_, _, _, _, ⟨_, heq2⟩ | ⟨_, rfl⟩⟩
                        · rcases evalN_prim_inv heq2 with ⟨_, _, _, _, hp'⟩; exact evalPrim_safe hp'
                        · exact safeVal_boolVal false
                      | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
                    | succ k' =>
                      simp [boolVal] at hmeq0
                      cases hmeq0 with
                      | conHit _ _ _ _ _ _ _ _ _ heqf _ _ =>
                        split at heqf
                        · omega
                        · simp at heqf
                      | conMiss _ _ _ _ _ _ _ _ _ hmeq0' =>
                        cases hmeq0' with
                        | conHit m9 _ _ _ _ _ _ _ _ _ _ hands =>
                          rcases evalN_bool_match_inv hands with ⟨_, mb3, _, hmb3, ⟨_, hmargs⟩ | ⟨_, rfl⟩⟩
                          · rcases evalN_matchE_inv hmargs with ⟨m10, hm10, va, hva, hma⟩
                            cases evalN_var_eq hva rfl
                            cases hma with
                            | conHit m11 _ _ _ _ _ _ avargs _ aheq ahlen handr =>
                              rcases vargs_2 ahlen with ⟨x0, rest0, rfl⟩; subst aheq
                              have hsx0 : SafeVal x0 := safeVal_con_mem hsvargs' (List.Mem.head _)
                              rcases evalN_bool_match_inv handr with ⟨_, mb4, _, hmb4, ⟨_, hdef⟩ | ⟨_, rfl⟩⟩
                              · rcases evalN_global_inv hdef with ⟨m12, hm12, dvs, dd, hdvs, hdl, _, hdb⟩
                                have h0d : lookupProg prog "defeq" = some fn_defeq := rfl
                                rw [h0d] at hdl; injection hdl with hdd; subst hdd
                                rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1, hd2, hd3⟩
                                cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd3 rfl
                                rcases evalN_con_inv hd2 with ⟨_, _, nvs, hnvs, hnr⟩
                                rcases evalListN_1_inv hnvs with ⟨_, _, n1, rfl, hn1⟩
                                rcases evalN_prim_inv hn1 with ⟨_, _, svs', hsvs', hsp⟩
                                rcases evalListN_2_inv hsvs' with ⟨_, _, _, _, s1, s2, rfl, hs1, hs2⟩
                                cases evalN_var_eq hs1 rfl; cases evalN_int_eq hs2
                                simp [evalPrim] at hsp; subst hsp; subst hnr
                                have hdefeq_safe : exprSafe [] [] fn_defeq.body = true :=
                                  lookupProg_safeCheck progSafeCheck_prog (g := "defeq") rfl rfl rfl
                                have hlt12 : m12 < m + 1 := Nat.lt_trans hm12 (Nat.lt_trans hmb4
                                  (Nat.lt_trans (Nat.lt_succ_self m11) (Nat.lt_trans hm10 (Nat.lt_trans hmb3
                                    (Nat.lt_trans (Nat.lt_succ_self m9) (Nat.lt_trans (Nat.lt_succ_self _)
                                      (Nat.lt_trans hm8 (Nat.lt_trans hm6 (Nat.lt_trans hmb2
                                        (Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans hm4
                                          (Nat.lt_trans hmb hlt))))))))))))
                                exact (ih m12 hlt12).1 hdefeq_safe (safeEnv_3 hsv1 (SafeVal.natLit k') hsx0) hdb
                              · exact safeVal_boolVal false
                            | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
                              cases hma2 with
                              | conHit _ _ _ _ _ _ _ _ _ _ _ hf =>
                                rcases evalN_con_inv hf with ⟨_, _, nvs, hnvs, hr⟩
                                rw [evalListN_0_inv hnvs] at hr; subst hr; exact safeVal_boolVal false
                              | conMiss _ _ _ _ _ _ _ _ _ hma3 => cases hma3
                          · exact safeVal_boolVal false
                        | conMiss _ _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
                  · exact safeVal_boolVal false
                | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
                  cases hmh2 with
                  | default _ _ _ _ _ _ hf =>
                    rcases evalN_con_inv hf with ⟨_, _, nvs, hnvs, hr⟩
                    rw [evalListN_0_inv hnvs] at hr; subst hr; exact safeVal_boolVal false
              · exact safeVal_boolVal false
            | [] | [_] | [_, _]
            | [_, Expr.int _, _] | [_, Expr.con _ _, _] | [_, Expr.global _ _, _]
            | [_, Expr.prim _ _, _] | [_, Expr.lam _ _, _] | [_, Expr.letE _ _ _, _]
            | [_, Expr.abort _ _, _] | [_, Expr.matchE _ _, _] | [_, Expr.call _ _, _]
            | _ :: _ :: _ :: _ :: _ =>
              unfold exprSafe at hsafe; simp [isForbiddenFn] at hsafe
          · -- succ-step
            have h0 : lookupProg prog "succ-step" = some fn_succ_step := rfl
            rw [h0] at hl; injection hl with hd; subst hd
            have hlsafe : exprListSafe natVars strVars args = true := by
              unfold exprSafe at hsafe; simpa [isForbiddenFn] using hsafe
            have hsvs := (ih m hlt).2.1 hlsafe henv hargs
            rcases vargs_3 hlen_p with ⟨vs1, vs2, vs3, rfl⟩
            have hsv1 : SafeVal vs1 := hsvs vs1 (List.Mem.head _)
            have hsv3 : SafeVal vs3 := hsvs vs3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
            unfold fn_succ_step at hbody; dsimp only at hbody
            rcases evalN_matchE_inv hbody with ⟨m1, hm1, va, hva, hma⟩
            cases evalN_var_eq hva rfl
            cases hma with
            | conHit m2 _ _ _ _ _ _ avargs _ aheq ahlen hif =>
              rcases vargs_2 ahlen with ⟨a, rest, rfl⟩; subst aheq
              have hsa : SafeVal a := safeVal_con_mem hsv3 (List.Mem.head _)
              rcases evalN_matchE_inv hif with ⟨m3, hm3, _, _, hmif⟩
              cases hmif with
              | conHit m4 _ _ _ _ _ _ _ _ _ _ hwnv =>
                rcases evalN_matchE_inv hwnv with ⟨m5, hm5, vw, hvw, hmw⟩
                rcases evalN_global_inv hvw with ⟨m6, hm6, wvs, wd, hwvs, hwl, _, hwb⟩
                have h0wnv : lookupProg prog "whnf-nat-value" = some fn_whnf_nat_value := rfl
                rw [h0wnv] at hwl; injection hwl with hwd; subst hwd
                rcases evalListN_2_inv hwvs with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
                cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
                cases hmw with
                | conHit _ _ _ _ _ _ _ wvargs _ wheq whlen hsome =>
                  rcases vargs_1 whlen with ⟨nv, rfl⟩; subst wheq
                  have hwhnf_safe : exprSafe [] [] fn_whnf.body = true :=
                    lookupProg_safeCheck progSafeCheck_prog (g := "whnf") rfl rfl rfl
                  have hlt6 : m6 < m + 1 := Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4)
                    (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans hm1 hlt)))))
                  rcases evalN_whnf_nat_value_nonneg (fun {mw w} hmw' hwb' =>
                    (ih mw (Nat.lt_trans hmw' hlt6)).1 hwhnf_safe (safeEnv_2 hsv1 hsa) hwb') hwb with ⟨k, rfl⟩
                  rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs', hr⟩
                  rcases evalListN_1_inv hsvs' with ⟨_, _, nl, rfl, hnl⟩
                  rcases evalN_con_inv hnl with ⟨_, _, nlvs, hnlvs, hnlr⟩
                  rcases evalListN_1_inv hnlvs with ⟨_, _, addv, rfl, haddv⟩
                  rcases evalN_prim_inv haddv with ⟨_, _, pvs, hpvs, hp⟩
                  rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                  cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2
                  simp [evalPrim] at hp; subst hp; subst hnlr; subst hr
                  refine SafeVal.con "Some" _ (by decide) (by decide) (by decide) ?_
                  intro u hu; cases hu with
                  | head =>
                    have : (↑k : Int) + 1 = ↑(k + 1) := by omega
                    rw [this]; exact SafeVal.natLit (k + 1)
                  | tail _ h0 => cases h0
                | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
                  cases hmw2 with
                  | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                    rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                    rw [evalListN_0_inv hnvs] at hr; subst hr
                    exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                  | conMiss _ _ _ _ _ _ _ _ _ hmw3 => cases hmw3
              | conMiss _ _ _ _ _ _ _ _ _ hmif2 =>
                cases hmif2 with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                  rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                  rw [evalListN_0_inv hnvs] at hr; subst hr
                  exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                | conMiss _ _ _ _ _ _ _ _ _ hmif3 => cases hmif3
            | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
              cases hma2 with
              | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                rw [evalListN_0_inv hnvs] at hr; subst hr
                exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
              | conMiss _ _ _ _ _ _ _ _ _ hma3 => cases hma3
          · -- natop-step
            have h0 : lookupProg prog "natop-step" = some fn_natop_step := rfl
            rw [h0] at hl; injection hl with hd; subst hd
            have hlsafe : exprListSafe natVars strVars args = true := by
              unfold exprSafe at hsafe; simpa [isForbiddenFn] using hsafe
            have hsvs := (ih m hlt).2.1 hlsafe henv hargs
            rcases vargs_5 hlen_p with ⟨vs1, vs2, vs3, vs4, vs5, rfl⟩
            have hsv1 : SafeVal vs1 := hsvs vs1 (List.Mem.head _)
            have hsv5 : SafeVal vs5 := hsvs vs5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
            unfold fn_natop_step at hbody; dsimp only at hbody
            rcases evalN_letE_inv hbody with ⟨m1, hm1, _, _, hm_el⟩
            rcases evalN_matchE_inv hm_el with ⟨m2, hm2, _, _, hmel⟩
            cases hmel with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
              rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
              rw [evalListN_0_inv hnvs] at hr; subst hr
              exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
            | conMiss _ _ _ _ _ _ _ _ _ hmel2 =>
              cases hmel2 with
              | conHit m3 _ _ _ _ _ _ ivargs _ _ ihlen hlet1 =>
                rcases vargs_1 ihlen with ⟨info0, rfl⟩
                rcases evalN_letE_inv hlet1 with ⟨m4, hm4, _, _, hlet2⟩
                rcases evalN_letE_inv hlet2 with ⟨m5, hm5, _, _, hif⟩
                rcases evalN_matchE_inv hif with ⟨m6, hm6, _, _, hmif⟩
                cases hmif with
                | conHit m7 _ _ _ _ _ _ tvargs _ _ thlen hwa =>
                  rw [vargs_0 thlen] at hwa
                  rcases evalN_matchE_inv hwa with ⟨m8, hm8, va, hva, hma⟩
                  rcases evalN_global_inv hva with ⟨m9, hm9, wvs1, wd1, hwvs1, hwl1, _, hwb1⟩
                  have h0wnv : lookupProg prog "whnf-nat-value" = some fn_whnf_nat_value := rfl
                  rw [h0wnv] at hwl1; injection hwl1 with hwd1; subst hwd1
                  rcases evalListN_2_inv hwvs1 with ⟨_, mn1, _, hmn1, w1, e0, rfl, hw1, he0⟩
                  cases evalN_var_eq hw1 rfl
                  rcases evalN_global_inv he0 with ⟨mn1', hmn1', nvs1, nd1, hnvs1, hnl1, _, hnb1⟩
                  have h0nth : lookupProg prog "nth" = some fn_nth := rfl
                  rw [h0nth] at hnl1; injection hnl1 with hnd1; subst hnd1
                  rcases evalListN_2_inv hnvs1 with ⟨_, _, _, _, n1a, n1b, rfl, hn1a, hn1b⟩
                  cases evalN_var_eq hn1a rfl; cases evalN_int_eq hn1b
                  have hsafe_nth : exprSafe [] [] fn_nth.body = true :=
                    lookupProg_safeCheck progSafeCheck_prog (g := "nth") rfl rfl rfl
                  have hbase7 : m7 < m + 1 := Nat.lt_trans (Nat.lt_succ_self m7) (Nat.lt_trans hm6
                    (Nat.lt_trans hm5 (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self m3)
                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm2 (Nat.lt_trans hm1 hlt)))))))
                  have hse0 := (ih mn1' (Nat.lt_trans hmn1' (Nat.lt_trans hmn1 (Nat.lt_trans hm9 (Nat.lt_trans hm8 hbase7))))).1
                    hsafe_nth (safeEnv_2 hsv5 (SafeVal.int 0)) hnb1
                  cases hma with
                  | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                    rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                    rw [evalListN_0_inv hnvs] at hr; subst hr
                    exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                  | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
                    cases hma2 with
                    | conHit m10 _ _ _ _ _ _ avargs _ aheq ahlen hwb_m =>
                      rcases vargs_1 ahlen with ⟨av, rfl⟩; subst aheq
                      have hwhnf_safe : exprSafe [] [] fn_whnf.body = true :=
                        lookupProg_safeCheck progSafeCheck_prog (g := "whnf") rfl rfl rfl
                      rcases evalN_whnf_nat_value_nonneg (fun {mw w} hmw' hwb' =>
                        (ih mw (Nat.lt_trans hmw' (Nat.lt_trans hm9 (Nat.lt_trans hm8 hbase7)))).1 hwhnf_safe
                          (safeEnv_2 hsv1 hse0) hwb') hwb1 with ⟨ka, rfl⟩
                      rcases evalN_matchE_inv hwb_m with ⟨m11, hm11, vb, hvb, hmb⟩
                      rcases evalN_global_inv hvb with ⟨m12, hm12, wvs2, wd2, hwvs2, hwl2, _, hwb2⟩
                      rw [h0wnv] at hwl2; injection hwl2 with hwd2; subst hwd2
                      rcases evalListN_2_inv hwvs2 with ⟨_, mn2, _, hmn2, w2, e1, rfl, hw2, he1⟩
                      cases evalN_var_eq hw2 rfl
                      rcases evalN_global_inv he1 with ⟨mn2', hmn2', nvs2, nd2, hnvs2, hnl2, _, hnb2⟩
                      rw [h0nth] at hnl2; injection hnl2 with hnd2; subst hnd2
                      rcases evalListN_2_inv hnvs2 with ⟨_, _, _, _, n2a, n2b, rfl, hn2a, hn2b⟩
                      cases evalN_var_eq hn2a rfl; cases evalN_int_eq hn2b
                      have hbase10 : m10 < m + 1 := Nat.lt_trans (Nat.lt_succ_self m10)
                        (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm8 hbase7))
                      have hse1 := (ih mn2' (Nat.lt_trans hmn2' (Nat.lt_trans hmn2 (Nat.lt_trans hm12 (Nat.lt_trans hm11 hbase10))))).1
                        hsafe_nth (safeEnv_2 hsv5 (SafeVal.int 1)) hnb2
                      cases hmb with
                      | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                        rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                        rw [evalListN_0_inv hnvs] at hr; subst hr
                        exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                      | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
                        cases hmb2 with
                        | conHit _ _ _ _ _ _ _ bvargs _ bheq bhlen hguard =>
                          rcases vargs_1 bhlen with ⟨bv, rfl⟩; subst bheq
                          rcases evalN_whnf_nat_value_nonneg (fun {mw w} hmw' hwb' =>
                            (ih mw (Nat.lt_trans hmw' (Nat.lt_trans hm12 (Nat.lt_trans hm11 hbase10)))).1 hwhnf_safe
                              (safeEnv_2 hsv1 hse1) hwb') hwb2 with ⟨kb, rfl⟩
                          rcases evalN_matchE_inv hguard with ⟨_, _, _, _, hmg⟩
                          cases hmg with
                          | conHit _ _ _ _ _ _ _ _ _ _ _ hab => cases hab
                          | conMiss _ _ _ _ _ _ _ _ _ hmg2 =>
                            cases hmg2 with
                            | conHit _ _ _ _ _ _ _ gvargs _ _ ghlen hchk =>
                              rw [vargs_0 ghlen] at hchk
                              rcases evalN_matchE_inv hchk with ⟨_, _, _, _, hmc⟩
                              cases hmc with
                              | conHit _ _ _ _ _ _ _ _ _ _ _ hab => cases hab
                              | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
                                cases hmc2 with
                                | conHit _ _ _ _ _ _ _ cvargs _ _ chlen hsome =>
                                  rw [vargs_0 chlen] at hsome
                                  rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs', hr⟩
                                  rcases evalListN_1_inv hsvs' with ⟨_, _, rc, rfl, hrc⟩
                                  rcases evalN_global_inv hrc with ⟨_, _, cvs, cd, hcvs, hcl, _, hcb⟩
                                  have h0nc : lookupProg prog "natop-compute" = some fn_natop_compute := rfl
                                  rw [h0nc] at hcl; injection hcl with hcd; subst hcd
                                  rcases evalListN_3_inv hcvs with ⟨_, _, _, _, _, _, c1, c2, c3, rfl, hc1, hc2, hc3⟩
                                  cases evalN_var_eq hc1 rfl; cases evalN_var_eq hc2 rfl; cases evalN_var_eq hc3 rfl
                                  subst hr
                                  refine SafeVal.con "Some" _ (by decide) (by decide) (by decide) ?_
                                  intro u hu; cases hu with
                                  | head => exact eval_natop_compute_safe (evalN_to_eval hcb)
                                  | tail _ h0 => cases h0
                                | conMiss _ _ _ _ _ _ _ _ _ hmc3 => cases hmc3
                            | conMiss _ _ _ _ _ _ _ _ _ hmg3 => cases hmg3
                        | conMiss _ _ _ _ _ _ _ _ _ hmb3 => cases hmb3
                    | conMiss _ _ _ _ _ _ _ _ _ hma3 => cases hma3
                | conMiss _ _ _ _ _ _ _ _ _ hmif2 =>
                  cases hmif2 with
                  | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                    rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                    rw [evalListN_0_inv hnvs] at hr; subst hr
                    exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                  | conMiss _ _ _ _ _ _ _ _ _ hmif3 => cases hmif3
              | conMiss _ _ _ _ _ _ _ _ _ hmel3 => cases hmel3
          · -- natop-compute (forbidden directly in exprSafe)
            unfold exprSafe at hsafe; simp [isForbiddenFn] at hsafe
          · -- byte-array-data-expand
            have h0 : lookupProg prog "byte-array-data-expand" = some fn_byte_array_data_expand := rfl
            rw [h0] at hl; injection hl with hd; subst hd
            match args with
            | [Expr.var x] =>
              have hsafe' : strVars.contains x = true := by
                unfold exprSafe at hsafe; simpa [isForbiddenFn] using hsafe
              rcases evalListN_1_inv hargs with ⟨_, _, v1, rfl, hv1⟩
              rcases henv.2.2 x hsafe' with ⟨bs, hbsx, hnn⟩
              cases evalN_var_eq hv1 hbsx
              exact safeVal_byte_array_data_expand hnn (evalN_to_eval hbody)
            | [] | [Expr.int _] | [Expr.con _ _] | [Expr.global _ _] | [Expr.prim _ _]
            | [Expr.lam _ _] | [Expr.letE _ _ _] | [Expr.abort _ _] | [Expr.matchE _ _]
            | [Expr.call _ _] | _ :: _ :: _ =>
              unfold exprSafe at hsafe; simp [isForbiddenFn] at hsafe
          · -- uint8-list (forbidden directly in exprSafe)
            unfold exprSafe at hsafe; simp [isForbiddenFn] at hsafe
          · -- byte-array-op-step
            have h0 : lookupProg prog "byte-array-op-step" = some fn_byte_array_op_step := rfl
            rw [h0] at hl; injection hl with hd; subst hd
            have hlsafe : exprListSafe natVars strVars args = true := by
              unfold exprSafe at hsafe; simpa [isForbiddenFn] using hsafe
            have hsvs := (ih m hlt).2.1 hlsafe henv hargs
            rcases vargs_4 hlen_p with ⟨vs1, vs2, vs3, vs4, rfl⟩
            have hsv1 : SafeVal vs1 := hsvs vs1 (List.Mem.head _)
            have hsv4 : SafeVal vs4 := hsvs vs4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
            unfold fn_byte_array_op_step at hbody; dsimp only at hbody
            rcases evalN_letE_inv hbody with ⟨m1, hm1, _, _, hcond1⟩
            rcases evalN_matchE_inv hcond1 with ⟨m2, hm2, _, _, hmcond1⟩
            cases hmcond1 with
            | conHit m3 _ _ _ _ _ _ _ _ _ _ hel1 =>
              -- ByteArray.size branch
              rcases evalN_matchE_inv hel1 with ⟨m4, hm4, _, _, hmel1⟩
              cases hmel1 with
              | conHit m5 _ _ _ _ _ _ ivargs _ _ ihlen hif1 =>
                rcases vargs_1 ihlen with ⟨info1, rfl⟩
                rcases evalN_matchE_inv hif1 with ⟨m6, hm6, _, _, hmif1⟩
                cases hmif1 with
                | conHit m7 _ _ _ _ _ _ _ _ _ _ hw1 =>
                  rcases evalN_matchE_inv hw1 with ⟨m8, hm8, _, _, hmw1⟩
                  cases hmw1 with
                  | conHit _ _ _ _ _ _ _ bvargs _ _ bhlen hsome =>
                    rcases vargs_1 bhlen with ⟨bs, rfl⟩
                    rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs', hr⟩
                    rcases evalListN_1_inv hsvs' with ⟨_, _, nl, rfl, hnl⟩
                    rcases evalN_con_inv hnl with ⟨_, _, nlvs, hnlvs, hnlr⟩
                    rcases evalListN_1_inv hnlvs with ⟨_, _, lv, rfl, hlv⟩
                    rcases evalN_global_inv hlv with ⟨_, _, lvs, ld, hlvs, hll, _, hlb⟩
                    have h0len : lookupProg prog "length" = some fn_length := rfl
                    rw [h0len] at hll; injection hll with hld; subst hld
                    rcases evalListN_1_inv hlvs with ⟨_, _, l1, rfl, hl1⟩; cases evalN_var_eq hl1 rfl
                    rcases eval_length_to_decl (evalN_to_eval hlb) with ⟨bsL, _, rfl⟩
                    subst hnlr; subst hr
                    refine SafeVal.con "Some" _ (by decide) (by decide) (by decide) ?_
                    intro u hu; cases hu with
                    | head => exact SafeVal.natLit bsL.length
                    | tail _ h0 => cases h0
                  | conMiss _ _ _ _ _ _ _ _ _ hmw1' =>
                    cases hmw1' with
                    | default _ _ _ _ _ _ hnone =>
                      rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                      rw [evalListN_0_inv hnvs] at hr; subst hr
                      exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                | conMiss _ _ _ _ _ _ _ _ _ hmif1' =>
                  cases hmif1' with
                  | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                    rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                    rw [evalListN_0_inv hnvs] at hr; subst hr
                    exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                  | conMiss _ _ _ _ _ _ _ _ _ hmif1'' => cases hmif1''
              | conMiss _ _ _ _ _ _ _ _ _ hmel1' =>
                cases hmel1' with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                  rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                  rw [evalListN_0_inv hnvs] at hr; subst hr
                  exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                | conMiss _ _ _ _ _ _ _ _ _ hmel1'' => cases hmel1''
            | conMiss _ _ _ _ _ _ _ _ _ hmcond1' =>
              cases hmcond1' with
              | conHit m3 _ _ _ _ _ _ _ _ _ _ hcond2 =>
                rcases evalN_matchE_inv hcond2 with ⟨m4, hm4, _, _, hmcond2⟩
                cases hmcond2 with
                | conHit m5 _ _ _ _ _ _ _ _ _ _ hel2 =>
                  -- ByteArray.getAsNat! branch
                  rcases evalN_matchE_inv hel2 with ⟨m6, hm6, _, _, hmel2⟩
                  cases hmel2 with
                  | conHit m7 _ _ _ _ _ _ ivargs _ _ ihlen helu =>
                    rcases vargs_1 ihlen with ⟨info2, rfl⟩
                    rcases evalN_matchE_inv helu with ⟨m8, hm8, _, _, hmelu⟩
                    cases hmelu with
                    | conHit m9 _ _ _ _ _ _ uvargs _ _ uhlen hif2 =>
                      rcases vargs_1 uhlen with ⟨uinfo2, rfl⟩
                      rcases evalN_matchE_inv hif2 with ⟨m10, hm10, _, _, hmif2⟩
                      cases hmif2 with
                      | conHit m11 _ _ _ _ _ _ _ _ _ _ hw2 =>
                        have hbase11 : m11 < m + 1 := Nat.lt_trans (Nat.lt_succ_self m11) (Nat.lt_trans hm10
                          (Nat.lt_trans (Nat.lt_succ_self m9) (Nat.lt_trans hm8 (Nat.lt_trans (Nat.lt_succ_self m7)
                            (Nat.lt_trans hm6 (Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans hm4
                              (Nat.lt_trans (Nat.lt_succ_self m3) (Nat.lt_trans (Nat.lt_succ_self _)
                                (Nat.lt_trans hm2 (Nat.lt_trans hm1 hlt)))))))))))
                        rcases evalN_matchE_inv hw2 with ⟨m12, hm12, vw0, hvw0, hmw2⟩
                        rcases evalN_global_inv hvw0 with ⟨m13, hm13, wvs0, wd0, hwvs0, hwl0, _, hwb0⟩
                        have h0w : lookupProg prog "whnf" = some fn_whnf := rfl
                        rw [h0w] at hwl0; injection hwl0 with hwd0; subst hwd0
                        rcases evalListN_2_inv hwvs0 with ⟨_, mn0, _, hmn0, w0a, e0, rfl, hw0a, he0⟩
                        cases evalN_var_eq hw0a rfl
                        rcases evalN_global_inv he0 with ⟨mn0', hmn0', nvs0, nd0, hnvs0, hnl0, _, hnb0⟩
                        have h0nth : lookupProg prog "nth" = some fn_nth := rfl
                        rw [h0nth] at hnl0; injection hnl0 with hnd0; subst hnd0
                        rcases evalListN_2_inv hnvs0 with ⟨_, _, _, _, n0a, n0b, rfl, hn0a, hn0b⟩
                        cases evalN_var_eq hn0a rfl; cases evalN_int_eq hn0b
                        have hsafe_nth : exprSafe [] [] fn_nth.body = true :=
                          lookupProg_safeCheck progSafeCheck_prog (g := "nth") rfl rfl rfl
                        have hwhnf_safe : exprSafe [] [] fn_whnf.body = true :=
                          lookupProg_safeCheck progSafeCheck_prog (g := "whnf") rfl rfl rfl
                        have hse0 := (ih mn0' (Nat.lt_trans hmn0' (Nat.lt_trans hmn0 (Nat.lt_trans hm13 (Nat.lt_trans hm12 hbase11))))).1
                          hsafe_nth (safeEnv_2 hsv4 (SafeVal.int 0)) hnb0
                        have hsw0 := (ih m13 (Nat.lt_trans hm13 (Nat.lt_trans hm12 hbase11))).1
                          hwhnf_safe (safeEnv_2 hsv1 hse0) hwb0
                        cases hmw2 with
                        | conHit m14 _ _ _ _ _ _ bvargs _ bheq bhlen hwnv2 =>
                          rcases vargs_1 bhlen with ⟨bs, rfl⟩; subst bheq
                          have hnn_bs : NonNegIntList bs := safeVal_byteArrayLit_inv hsw0
                          rcases nonNegIntList_to_list hnn_bs with ⟨ks, rfl⟩
                          have hbase14 : m14 < m + 1 := Nat.lt_trans (Nat.lt_succ_self m14) (Nat.lt_trans hm12 hbase11)
                          rcases evalN_matchE_inv hwnv2 with ⟨m15, hm15, vi, hvi, hmi⟩
                          rcases evalN_global_inv hvi with ⟨m16, hm16, wvs1, wd1, hwvs1, hwl1, _, hwb1⟩
                          have h0wnv : lookupProg prog "whnf-nat-value" = some fn_whnf_nat_value := rfl
                          rw [h0wnv] at hwl1; injection hwl1 with hwd1; subst hwd1
                          rcases evalListN_2_inv hwvs1 with ⟨_, mn1, _, hmn1, w1a, e1, rfl, hw1a, he1⟩
                          cases evalN_var_eq hw1a rfl
                          rcases evalN_global_inv he1 with ⟨mn1', hmn1', nvs1, nd1, hnvs1, hnl1, _, hnb1⟩
                          rw [h0nth] at hnl1; injection hnl1 with hnd1; subst hnd1
                          rcases evalListN_2_inv hnvs1 with ⟨_, _, _, _, n1a, n1b, rfl, hn1a, hn1b⟩
                          cases evalN_var_eq hn1a rfl; cases evalN_int_eq hn1b
                          have hse1 := (ih mn1' (Nat.lt_trans hmn1' (Nat.lt_trans hmn1 (Nat.lt_trans hm16 (Nat.lt_trans hm15 hbase14))))).1
                            hsafe_nth (safeEnv_2 hsv4 (SafeVal.int 1)) hnb1
                          cases hmi with
                          | conHit _ _ _ _ _ _ _ ivargs' _ iheq' ihlen' hsome =>
                            rcases vargs_1 ihlen' with ⟨idxv, rfl⟩; subst iheq'
                            rcases evalN_whnf_nat_value_nonneg (fun {mw w} hmw' hwb' =>
                              (ih mw (Nat.lt_trans hmw' (Nat.lt_trans hm16 (Nat.lt_trans hm15 hbase14)))).1 hwhnf_safe
                                (safeEnv_2 hsv1 hse1) hwb') hwb1 with ⟨idx, rfl⟩
                            rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs', hr⟩
                            rcases evalListN_1_inv hsvs' with ⟨_, _, nl, rfl, hnl⟩
                            rcases evalN_con_inv hnl with ⟨_, _, nlvs, hnlvs, hnlr⟩
                            rcases evalListN_1_inv hnlvs with ⟨_, _, nbv, rfl, hnbv⟩
                            rcases evalN_global_inv hnbv with ⟨_, _, nbvs, nbd, hnbvs, hnbl, _, hnbb⟩
                            have h0nb : lookupProg prog "nth-byte" = some fn_nth_byte := rfl
                            rw [h0nb] at hnbl; injection hnbl with hnbd; subst hnbd
                            rcases evalListN_2_inv hnbvs with ⟨_, _, _, _, nb1, nb2, rfl, hnb1', hnb2'⟩
                            cases evalN_var_eq hnb1' rfl; cases evalN_var_eq hnb2' rfl
                            have hnb_eq := eval_nth_byte_eq (evalN_to_eval hnbb)
                            subst hnb_eq; subst hnlr; subst hr
                            refine SafeVal.con "Some" _ (by decide) (by decide) (by decide) ?_
                            intro u hu; cases hu with
                            | head => exact SafeVal.natLit (ks.getD idx 0)
                            | tail _ h0 => cases h0
                          | conMiss _ _ _ _ _ _ _ _ _ hmi' =>
                            cases hmi' with
                            | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                              rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                              rw [evalListN_0_inv hnvs] at hr; subst hr
                              exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                            | conMiss _ _ _ _ _ _ _ _ _ hmi'' => cases hmi''
                        | conMiss _ _ _ _ _ _ _ _ _ hmw2' =>
                          cases hmw2' with
                          | default _ _ _ _ _ _ hnone =>
                            rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                            rw [evalListN_0_inv hnvs] at hr; subst hr
                            exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                      | conMiss _ _ _ _ _ _ _ _ _ hmif2' =>
                        cases hmif2' with
                        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                          rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                          rw [evalListN_0_inv hnvs] at hr; subst hr
                          exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                        | conMiss _ _ _ _ _ _ _ _ _ hmif2'' => cases hmif2''
                    | conMiss _ _ _ _ _ _ _ _ _ hmelu' =>
                      cases hmelu' with
                      | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                        rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                        rw [evalListN_0_inv hnvs] at hr; subst hr
                        exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                      | conMiss _ _ _ _ _ _ _ _ _ hmelu'' => cases hmelu''
                  | conMiss _ _ _ _ _ _ _ _ _ hmel2' =>
                    cases hmel2' with
                    | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                      rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                      rw [evalListN_0_inv hnvs] at hr; subst hr
                      exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                    | conMiss _ _ _ _ _ _ _ _ _ hmel2'' => cases hmel2''
                | conMiss _ _ _ _ _ _ _ _ _ hmcond2' =>
                  cases hmcond2' with
                  | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                    rcases evalN_con_inv hnone with ⟨_, _, nvs, hnvs, hr⟩
                    rw [evalListN_0_inv hnvs] at hr; subst hr
                    exact SafeVal.con "None" [] (by decide) (by decide) (by decide) (fun _ h => by cases h)
                  | conMiss _ _ _ _ _ _ _ _ _ hmcond2'' => cases hmcond2''
              | conMiss _ _ _ _ _ _ _ _ _ hmcond1'' => cases hmcond1''
    · -- EvalListN
      intro natVars strVars env es vs hsafe henv hargs
      cases hargs with
      | nil _ _ => intro _ hm; cases hm
      | cons m _ e rest v vs' he hrest =>
        simp only [exprListSafe, Bool.and_eq_true] at hsafe
        have hlt := Nat.lt_succ_self m
        intro u hu
        cases hu with
        | head => exact (ih m hlt).1 hsafe.1 henv he
        | tail _ hu' => exact (ih m hlt).2.1 hsafe.2 henv hrest u hu'
    · -- MatchClauseN
      intro natVars strVars env v cls r hsafe henv hsv hm
      cases hm with
      | default m _ _ body rest _ hb =>
        simp only [clauseListSafe, Bool.and_eq_true] at hsafe
        exact (ih m (Nat.lt_succ_self m)).1 hsafe.1 henv hb
      | conHit m _ _ tag vars body rest vargs _ heq hlen hb =>
        have hlt := Nat.lt_succ_self m
        by_cases hnl : tag = "NatLit"
        · subst hnl
          match vars with
          | [x] =>
            simp only [clauseListSafe, Bool.and_eq_true] at hsafe
            rcases vargs_1 hlen with ⟨nv, rfl⟩; subst heq
            rcases safeVal_natLit_inv hsv with ⟨k, rfl⟩
            have hstep := safeEnv_cons_gen (x := x) henv (SafeVal.int ↑k)
            have henv' : SafeEnv (x :: natVars.filter (· != x)) (strVars.filter (· != x)) ((x, Val.int ↑k) :: env) := by
              refine ⟨hstep.1, ?_, hstep.2.2⟩
              intro y hy
              simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hy
              rcases hy with rfl | hy'
              · exact ⟨k, by simp [lookupEnv]⟩
              · exact hstep.2.1 y hy'
            exact (ih m hlt).1 hsafe.1 henv' hb
          | [] | _ :: _ :: _ =>
            have hbsafe := clauseListSafe_con_other (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) hsafe
            subst heq
            exact (ih m hlt).1 hbsafe (safeEnv_zip_append henv (fun u hu => safeVal_con_mem hsv hu)) hb
        · by_cases hsl : tag = "StrLit"
          · subst hsl
            match vars with
            | [x] =>
              simp only [clauseListSafe, Bool.and_eq_true] at hsafe
              rcases vargs_1 hlen with ⟨cs, rfl⟩; subst heq
              have hnn := safeVal_strLit_inv hsv
              have hstep := safeEnv_cons_gen (x := x) henv (nonNegIntList_safeVal hnn)
              have henv' : SafeEnv (natVars.filter (· != x)) (x :: strVars.filter (· != x)) ((x, cs) :: env) := by
                refine ⟨hstep.1, hstep.2.1, ?_⟩
                intro y hy
                simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hy
                rcases hy with rfl | hy'
                · exact ⟨cs, by simp [lookupEnv], hnn⟩
                · exact hstep.2.2 y hy'
              exact (ih m hlt).1 hsafe.1 henv' hb
            | [] | _ :: _ :: _ =>
              have hbsafe := clauseListSafe_con_other (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) hsafe
              subst heq
              exact (ih m hlt).1 hbsafe (safeEnv_zip_append henv (fun u hu => safeVal_con_mem hsv hu)) hb
          · by_cases hbal : tag = "ByteArrayLit"
            · subst hbal
              match vars with
              | [x] =>
                simp only [clauseListSafe, Bool.and_eq_true] at hsafe
                rcases vargs_1 hlen with ⟨bs, rfl⟩; subst heq
                have hnn := safeVal_byteArrayLit_inv hsv
                have hstep := safeEnv_cons_gen (x := x) henv (nonNegIntList_safeVal hnn)
                have henv' : SafeEnv (natVars.filter (· != x)) (x :: strVars.filter (· != x)) ((x, bs) :: env) := by
                  refine ⟨hstep.1, hstep.2.1, ?_⟩
                  intro y hy
                  simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hy
                  rcases hy with rfl | hy'
                  · exact ⟨bs, by simp [lookupEnv], hnn⟩
                  · exact hstep.2.2 y hy'
                exact (ih m hlt).1 hsafe.1 henv' hb
              | [] | _ :: _ :: _ =>
                have hbsafe := clauseListSafe_con_other (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) hsafe
                subst heq
                exact (ih m hlt).1 hbsafe (safeEnv_zip_append henv (fun u hu => safeVal_con_mem hsv hu)) hb
            · have hbsafe := clauseListSafe_con_other (Or.inl hnl) (Or.inl hsl) (Or.inl hbal) hsafe
              subst heq
              exact (ih m hlt).1 hbsafe (safeEnv_zip_append henv (fun u hu => safeVal_con_mem hsv hu)) hb
      | conMiss m _ _ tag vars body rest _ _ hrest =>
        have hlt := Nat.lt_succ_self m
        exact (ih m hlt).2.2 (clauseListSafe_tail hsafe) henv hsv hrest

/-- Every non-forbidden, non-special global function in `KCModel.prog` preserves `SafeVal`. -/
theorem evalN_safe_global {n : Nat} {g : String} {d : FnDef} {args : List Val} {r : Val}
    (hl : lookupProg prog g = some d)
    (hnotf : isForbiddenFn g = false)
    (hnots : isSpecialLitFn g = false)
    (hargs : ∀ v ∈ args, SafeVal v)
    (hb : EvalN prog n (d.params.zip args) d.body (Result.val r)) :
    SafeVal r :=
  (evalN_safe n).1 (lookupProg_safeCheck progSafeCheck_prog hl hnotf hnots)
    (safeEnv_nil_vars (fun p hp => hargs p.2 (List.of_mem_zip hp).2)) hb

theorem eval_safe_global {g : String} {d : FnDef} {args : List Val} {r : Val}
    (hl : lookupProg prog g = some d)
    (hnotf : isForbiddenFn g = false)
    (hnots : isSpecialLitFn g = false)
    (hargs : ∀ v ∈ args, SafeVal v)
    (hb : Eval prog (d.params.zip args) d.body (Result.val r)) :
    SafeVal r := by
  rcases eval_to_evalN hb with ⟨n, hn⟩
  exact evalN_safe_global hl hnotf hnots hargs hn

/-! ### 5. Literal Soundness Discharge (`O_LIT_1_2` + `SafeVal` → `DeclTT`) -/

private theorem declEncodeIntList_eq (cs : List Int) :
    O_LIT_1_2.encodeIntList cs = declEncodeIntList cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [O_LIT_1_2.encodeIntList, declEncodeIntList, ih]

private theorem typedConstIn_to_decl {E name ty : Val} {defOnly : Bool}
    (h : O_LIT_1_2.TypedConstIn prog E name ty defOnly) :
    DeclTypedConstIn E name ty defOnly := by
  rcases h with ⟨cn, ck, cv, ch, chint, cax, cok, hel, hdef⟩
  refine ⟨Val.con "Constant" [cn, ck, Val.con "Nil" [], ty, cv, ch, chint, cax, cok],
    eval_env_lookup_some_to_decl hel, ?_, ⟨cn, ck, ty, cv, ch, chint, cax, cok, rfl⟩,
    ⟨cn, ck, Val.con "Nil" [], cv, ch, chint, cax, cok, rfl⟩⟩
  intro hd
  rw [hdef hd]
  exact ⟨cn, Val.con "Nil" [], ty, cv, ch, chint, cax, cok, rfl⟩

theorem natShapeOk_to_decl {E : Val} (h : O_LIT_1_2.NatShapeOk prog E) : DeclNatShapeOk E := by
  rcases h with ⟨⟨cn1, isRec, isRefl, lvl, cv1, ch1, chint1, cax1, cok1, h1⟩,
    ⟨cn2, i0, ci0, np0, nf0, cv2, ch2, chint2, cax2, cok2, h2⟩,
    ⟨cn3, i1, ci1, np1, nf1, cv3, ch3, chint3, cax3, cok3, h3⟩⟩
  have hnNat : O_LIT_1_2.nameNat = declNameNat := rfl
  have hnZero : O_LIT_1_2.nameNatZero = declNameNatZero := rfl
  have hnSucc : O_LIT_1_2.nameNatSucc = declNameNatSucc := rfl
  have hty1 : O_LIT_1_2.type1Val = declType1Val := rfl
  have htyN : O_LIT_1_2.natTypeVal = declNatTypeVal := rfl
  rw [hnNat, hnZero, hnSucc, hty1, ← encodeValList_eq_lit, ← encodeValList_eq_lit] at h1
  rw [hnZero, htyN] at h2
  rw [hnSucc, htyN] at h3
  exact ⟨_, _, isRec, isRefl, lvl, _, _, i0, ci0, np0, nf0, i1, ci1, np1, nf1,
    eval_env_lookup_some_to_decl h1,
    ⟨cn1, Val.con "Nil" [], declType1Val, cv1, ch1, chint1, cax1, cok1, rfl⟩,
    ⟨_, eval_env_lookup_some_to_decl h1, (fun h => by cases h),
      ⟨cn1, _, declType1Val, cv1, ch1, chint1, cax1, cok1, rfl⟩,
      ⟨cn1, _, Val.con "Nil" [], cv1, ch1, chint1, cax1, cok1, rfl⟩⟩,
    eval_env_lookup_some_to_decl h2,
    ⟨cn2, Val.con "Nil" [], declNatTypeVal, cv2, ch2, chint2, cax2, cok2, rfl⟩,
    ⟨_, eval_env_lookup_some_to_decl h2, (fun h => by cases h),
      ⟨cn2, _, declNatTypeVal, cv2, ch2, chint2, cax2, cok2, rfl⟩,
      ⟨cn2, _, Val.con "Nil" [], cv2, ch2, chint2, cax2, cok2, rfl⟩⟩,
    eval_env_lookup_some_to_decl h3,
    ⟨cn3, Val.con "Nil" [], Val.con "Pi" [declNatTypeVal, declNatTypeVal], cv3, ch3, chint3, cax3, cok3, rfl⟩,
    ⟨_, eval_env_lookup_some_to_decl h3, (fun h => by cases h),
      ⟨cn3, _, Val.con "Pi" [declNatTypeVal, declNatTypeVal], cv3, ch3, chint3, cax3, cok3, rfl⟩,
      ⟨cn3, _, Val.con "Nil" [], cv3, ch3, chint3, cax3, cok3, rfl⟩⟩⟩

theorem boolShapeOk_to_decl {E : Val} (h : O_LIT_1_2.BoolShapeOk prog E) : DeclBoolShapeOk E := by
  rcases h with ⟨⟨cn1, isRec, isRefl, lvl, cv1, ch1, chint1, cax1, cok1, h1⟩,
    ⟨cn2, i0, ci0, np0, nf0, cv2, ch2, chint2, cax2, cok2, h2⟩,
    ⟨cn3, i1, ci1, np1, nf1, cv3, ch3, chint3, cax3, cok3, h3⟩⟩
  have hnB : O_LIT_1_2.nameBool = declNameBool := rfl
  have hnF : O_LIT_1_2.nameBoolFalse = declNameBoolFalse := rfl
  have hnT : O_LIT_1_2.nameBoolTrue = declNameBoolTrue := rfl
  have hty1 : O_LIT_1_2.type1Val = declType1Val := rfl
  have htyB : O_LIT_1_2.boolTypeVal = declBoolTypeVal := rfl
  rw [hnB, hnF, hnT, hty1, ← encodeValList_eq_lit, ← encodeValList_eq_lit] at h1
  rw [hnF, htyB] at h2
  rw [hnT, htyB] at h3
  exact ⟨_, _, isRec, isRefl, lvl, _, _, i0, ci0, np0, nf0, i1, ci1, np1, nf1,
    eval_env_lookup_some_to_decl h1,
    ⟨cn1, Val.con "Nil" [], declType1Val, cv1, ch1, chint1, cax1, cok1, rfl⟩,
    ⟨_, eval_env_lookup_some_to_decl h1, (fun h => by cases h),
      ⟨cn1, _, declType1Val, cv1, ch1, chint1, cax1, cok1, rfl⟩,
      ⟨cn1, _, Val.con "Nil" [], cv1, ch1, chint1, cax1, cok1, rfl⟩⟩,
    eval_env_lookup_some_to_decl h2,
    ⟨cn2, Val.con "Nil" [], declBoolTypeVal, cv2, ch2, chint2, cax2, cok2, rfl⟩,
    ⟨_, eval_env_lookup_some_to_decl h2, (fun h => by cases h),
      ⟨cn2, _, declBoolTypeVal, cv2, ch2, chint2, cax2, cok2, rfl⟩,
      ⟨cn2, _, Val.con "Nil" [], cv2, ch2, chint2, cax2, cok2, rfl⟩⟩,
    eval_env_lookup_some_to_decl h3,
    ⟨cn3, Val.con "Nil" [], declBoolTypeVal, cv3, ch3, chint3, cax3, cok3, rfl⟩,
    ⟨_, eval_env_lookup_some_to_decl h3, (fun h => by cases h),
      ⟨cn3, _, declBoolTypeVal, cv3, ch3, chint3, cax3, cok3, rfl⟩,
      ⟨cn3, _, Val.con "Nil" [], cv3, ch3, chint3, cax3, cok3, rfl⟩⟩⟩

theorem strShapeOk_to_decl {E : Val} (h : O_LIT_1_2.StrShapeOk prog E) : DeclStrShapeOk E := by
  rcases h with ⟨hnat, hchar, hofnat, hoflist, ⟨cn1, ck1, u1, cv1, ch1, chint1, cax1, cok1, hnil⟩,
    ⟨cn2, ck2, u2, cv2, ch2, chint2, cax2, cok2, hcons⟩⟩
  refine ⟨natShapeOk_to_decl hnat, typedConstIn_to_decl hchar, typedConstIn_to_decl hofnat,
    typedConstIn_to_decl hoflist, ?_, ?_⟩
  · exact ⟨_, u1, eval_env_lookup_some_to_decl hnil,
      ⟨cn1, ck1, _, cv1, ch1, chint1, cax1, cok1, rfl⟩,
      ⟨cn1, ck1, _, cv1, ch1, chint1, cax1, cok1, rfl⟩⟩
  · exact ⟨_, u2, eval_env_lookup_some_to_decl hcons,
      ⟨cn2, ck2, _, cv2, ch2, chint2, cax2, cok2, rfl⟩,
      ⟨cn2, ck2, _, cv2, ch2, chint2, cax2, cok2, rfl⟩⟩

def mnatOpToDecl : O_LIT_1_2.MNatOp → DeclNatOp
  | .add        => .add
  | .sub        => .sub
  | .mul        => .mul
  | .div        => .div
  | .mod        => .mod
  | .gcd        => .gcd
  | .beq        => .beq
  | .ble        => .ble
  | .land       => .land
  | .lor        => .lor
  | .xor        => .xor
  | .shiftLeft  => .shiftLeft
  | .shiftRight => .shiftRight
  | .pow        => .pow

private theorem declNatopName_eq (op : O_LIT_1_2.MNatOp) :
    O_LIT_1_2.natopName op = declNatopName (mnatOpToDecl op) := by
  cases op <;> rfl

private theorem declNatopIsBool_eq (op : O_LIT_1_2.MNatOp) :
    O_LIT_1_2.natopIsBool op = declNatopIsBool (mnatOpToDecl op) := by
  cases op <;> rfl

private theorem declNatopTypeVal_eq (op : O_LIT_1_2.MNatOp) :
    O_LIT_1_2.natopTypeVal op = declNatopTypeVal (mnatOpToDecl op) := by
  cases op <;> rfl

private theorem declNatopExpected_eq (op : O_LIT_1_2.MNatOp) (a b : Nat) :
    O_LIT_1_2.natopExpected op a b = declNatopExpected (mnatOpToDecl op) a b := by
  cases op <;> simp only [O_LIT_1_2.natopExpected, declNatopExpected, mnatOpToDecl] <;>
    first
    | rfl
    | (split <;> rfl)
    | (exact congrArg (fun k : Nat => Val.con "NatLit" [Val.int ↑k]) (Nat.shiftLeft_eq a b).symm)
    | (exact congrArg (fun k : Nat => Val.con "NatLit" [Val.int ↑k]) (Nat.shiftRight_eq_div_pow a b).symm)

private theorem declStrExpandVal_eq (cs : List Val) :
    O_LIT_1_2.strExpandVal cs = declStrExpandVal cs := by
  have hcl : ∀ xs : List Val, O_LIT_1_2.charListVal xs = declCharListVal xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons c rest ih => simp only [O_LIT_1_2.charListVal, declCharListVal, ih]; rfl
  simp only [O_LIT_1_2.strExpandVal, declStrExpandVal, hcl]; rfl

theorem decl_nat_lit_expand_defeq {E Δ : Val} {Γ : CtxData} {n e : Val}
    (hn : SafeVal (Val.con "NatLit" [n]))
    (h : Eval prog [("env", E), ("n", n)] fn_nat_lit_expand.body (Result.val (Val.con "Some" [e]))) :
    DeclDefEq E Δ Γ (Val.con "NatLit" [n]) e := by
  rcases safeVal_natLit_inv hn with ⟨k, rfl⟩
  have h_exp := O_LIT_1_2.O_LIT_1_nat_lit_expand_sound O_END_TO_END.litProg_KCModel E k e h
  rcases h_exp with ⟨hNat, _, hmatch⟩
  have hNatD := natShapeOk_to_decl hNat
  cases k with
  | zero =>
    rcases hmatch with ⟨rfl, _⟩
    exact DeclDefEq.c_red (DeclReduces.r_natlit_zero hNatD)
  | succ k' =>
    rcases hmatch with ⟨rfl, _⟩
    exact DeclDefEq.c_red (DeclReduces.r_natlit_succ (n := k') hNatD)

private theorem eval_char_list_is_list {cs r : Val}
    (h : Eval prog [("cs", cs)] fn_char_list.body (Result.val r)) :
    ∃ csL : List Val, cs = encodeValList csL := by
  rcases eval_to_evalN h with ⟨n, hn⟩; clear h
  induction n using Nat.strongRecOn generalizing cs r with
  | ind n ih =>
    unfold fn_char_list at hn; dsimp only at hn
    rcases evalN_letE_inv hn with ⟨m1, hm1, _, _, hmc⟩
    rcases evalN_matchE_inv hmc with ⟨m2, hm2, vcs, hvcs, hm⟩
    cases evalN_var_eq hvcs rfl
    cases hm with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_0 hlen] at heq; subst heq; exact ⟨[], rfl⟩
    | conMiss _ _ _ _ _ _ _ _ _ hm2' =>
      cases hm2' with
      | conHit m3 _ _ _ _ _ _ vargs _ heq hlen happ =>
        rcases vargs_2 hlen with ⟨c, rest, rfl⟩; subst heq
        rcases evalN_con_inv happ with ⟨m4, hm4, avs, havs, _⟩
        rcases evalListN_2_inv havs with ⟨_, mr, _, hmr, _, _, rfl, _, hrec⟩
        rcases evalN_global_inv hrec with ⟨mr1, hmr1, rvs, rd, hrvs, hrl, _, hrb⟩
        have h0 : lookupProg prog "char-list" = some fn_char_list := rfl
        rw [h0] at hrl; injection hrl with hrd; subst hrd
        rcases evalListN_1_inv hrvs with ⟨_, _, r1, rfl, hr1⟩
        cases evalN_var_eq hr1 rfl
        have hlt : mr1 < n := Nat.lt_trans hmr1 (Nat.lt_trans hmr (Nat.lt_trans hm4
          (Nat.lt_trans (Nat.lt_succ_self m3) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm2 hm1)))))
        rcases ih mr1 hlt hrb with ⟨restL, rfl⟩
        exact ⟨c :: restL, rfl⟩
      | conMiss _ _ _ _ _ _ _ _ _ hm3 => cases hm3

theorem decl_str_lit_expand_defeq {E Δ : Val} {Γ : CtxData} {cs e : Val}
    (h : Eval prog [("env", E), ("cs", cs)] fn_str_lit_expand.body (Result.val (Val.con "Some" [e]))) :
    DeclDefEq E Δ Γ (Val.con "StrLit" [cs]) e := by
  have hcs : ∃ csL : List Val, cs = encodeValList csL := by
    unfold fn_str_lit_expand at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨_, _, hm⟩
    cases hm with
    | conHit _ _ _ _ _ _ _ _ _ _ hsome =>
      rcases eval_con_inv hsome with ⟨svs, hsvs, _⟩
      rcases evalList_1_inv hsvs with ⟨_, rfl, happ⟩
      rcases eval_con_inv happ with ⟨avs, havs, _⟩
      rcases evalList_2_inv havs with ⟨_, _, rfl, _, hcl⟩
      rcases eval_global_inv hcl with ⟨cvs, cd, hcvs, hcll, _, hclb⟩
      have h0 : lookupProg prog "char-list" = some fn_char_list := rfl
      rw [h0] at hcll; injection hcll with hcd; subst hcd
      rcases evalList_1_inv hcvs with ⟨c1, rfl, hc1⟩; cases eval_var_eq hc1 rfl
      exact eval_char_list_is_list hclb
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hnone => rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
      | conMiss _ _ _ _ _ _ _ _ hm3 => cases hm3
  rcases hcs with ⟨csL, rfl⟩
  have h' : Eval prog [("env", E), ("cs", O_LIT_1_2.encodeValList csL)] fn_str_lit_expand.body
      (Result.val (Val.con "Some" [e])) := by
    rw [← encodeValList_eq_lit]; exact h
  rcases O_LIT_1_2.O_LIT_1_str_lit_expand_sound O_END_TO_END.litProg_KCModel E csL e h' with ⟨hStr, _, rfl⟩
  rw [declStrExpandVal_eq]
  exact DeclDefEq.c_red (DeclReduces.r_strlit (strShapeOk_to_decl hStr))

private theorem applyArgs_snoc (hd a : Val) (xs : List Val) :
    Val.con "App" [applyArgs hd xs, a] = applyArgs hd (xs ++ [a]) := by
  induction xs generalizing hd with
  | nil => rfl
  | cons x rest ih => simp only [List.cons_append, applyArgs]; exact ih _

private theorem eval_app_head_args_decomp {e hd args : Val}
    (hhd : Eval prog [("e", e)] fn_app_head.body (Result.val hd))
    (hargs : Eval prog [("e", e)] fn_app_args.body (Result.val args)) :
    ∃ argsL : List Val, args = encodeValList argsL ∧ e = applyArgs hd argsL := by
  have honto : ∀ accL : List Val, ∀ e0 r : Val,
      Eval prog [("e", e0), ("acc", encodeValList accL)] fn_app_args_onto.body (Result.val r) →
      ∀ hd0, Eval prog [("e", e0)] fn_app_head.body (Result.val hd0) →
      ∃ preL : List Val, r = encodeValList (preL ++ accL) ∧ e0 = applyArgs hd0 preL := by
    intro accL e0 r ho
    rcases eval_to_evalN ho with ⟨n, hn⟩; clear ho
    induction n using Nat.strongRecOn generalizing accL e0 r with
    | ind n ih =>
      intro hd0 hhd0
      unfold fn_app_args_onto at hn; dsimp only at hn
      rcases evalN_matchE_inv hn with ⟨m1, hm1, ve, hve, hme⟩
      cases evalN_var_eq hve rfl
      cases hme with
      | conHit m2 _ _ _ _ _ _ vargs _ heq hlen hrec =>
        rcases vargs_2 hlen with ⟨f, a, rfl⟩; subst heq
        rcases evalN_global_inv hrec with ⟨m3, hm3, rvs, rd, hrvs, hrl, _, hrb⟩
        have h0 : lookupProg prog "app-args-onto" = some fn_app_args_onto := rfl
        rw [h0] at hrl; injection hrl with hrd; subst hrd
        rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
        cases evalN_var_eq hr1 rfl
        rcases evalN_con_inv hr2 with ⟨_, _, cvs, hcvs, hcr⟩
        rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
        cases evalN_var_eq hc1 rfl; cases evalN_var_eq hc2 rfl; subst hcr
        -- Unpack app-head (App f a) = app-head f
        unfold fn_app_head at hhd0; dsimp only at hhd0
        rcases eval_matchE_inv hhd0 with ⟨vf, hvf, hmf⟩; cases eval_var_eq hvf rfl
        have hhd_f : Eval prog [("e", f)] fn_app_head.body (Result.val hd0) := by
          cases hmf with
          | conHit _ _ _ _ _ _ _ fvargs fheq fhlen hfrec =>
            rcases vargs_2 fhlen with ⟨f', a', rfl⟩
            injection fheq with _ fargs; injection fargs with hf' _; subst hf'
            rcases eval_global_inv hfrec with ⟨fvs, fd, hfvs, hfl, _, hfb⟩
            have h0h : lookupProg prog "app-head" = some fn_app_head := rfl
            rw [h0h] at hfl; injection hfl with hfd; subst hfd
            rcases evalList_1_inv hfvs with ⟨f1, rfl, hf1⟩; cases eval_var_eq hf1 rfl; exact hfb
          | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [f, a] rfl)
        have hlt : m3 < n := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self m2) hm1)
        rcases ih m3 hlt (a :: accL) f r hrb hd0 hhd_f with ⟨preL, rfl, rfl⟩
        refine ⟨preL ++ [a], ?_, ?_⟩
        · simp [List.append_assoc]
        · exact applyArgs_snoc hd0 a preL
      | conMiss _ _ _ _ _ _ _ _ hmiss hme2 =>
        cases hme2 with
        | default _ _ _ _ _ _ hret =>
          cases evalN_var_eq hret rfl
          unfold fn_app_head at hhd0; dsimp only at hhd0
          rcases eval_matchE_inv hhd0 with ⟨ve0, hve0, hmh⟩; cases eval_var_eq hve0 rfl
          cases hmh with
          | conHit _ _ _ _ _ _ _ fvargs fheq fhlen _ =>
            rcases vargs_2 fhlen with ⟨f', a', rfl⟩; exact absurd fheq (fun h => hmiss [f', a'] h rfl)
          | conMiss _ _ _ _ _ _ _ _ hmh2 =>
            cases hmh2 with
            | default _ _ _ _ _ hret2 =>
              cases eval_var_eq hret2 rfl; exact ⟨[], rfl, rfl⟩
  unfold fn_app_args at hargs; dsimp only at hargs
  rcases eval_global_inv hargs with ⟨avs, ad, havs, hal, _, hab⟩
  have h0 : lookupProg prog "app-args-onto" = some fn_app_args_onto := rfl
  rw [h0] at hal; injection hal with had; subst had
  rcases evalList_2_inv havs with ⟨a1, a2, rfl, ha1, ha2⟩
  cases eval_var_eq ha1 rfl
  rcases eval_con_inv ha2 with ⟨nvs, hnvs, hr⟩; rw [evalList_0_inv hnvs] at hr; subst hr
  rcases honto [] e args hab hd hhd with ⟨preL, rfl, rfl⟩
  exact ⟨preL, by simp, rfl⟩

private theorem eval_whnf_nat_value_defeq {m : Nat} {E Δ : Val} {Γ : CtxData} {e v : Val}
    (hNat : DeclNatShapeOk E)
    (hs : SafeVal (mkScope E Δ Γ)) (he : SafeVal e)
    (hwhnf : ∀ {m' : Nat} {E' Δ' : Val} {Γ' : CtxData} {x y : Val}, m' < m →
      SafeVal (mkScope E' Δ' Γ') → SafeVal x →
      EvalN prog m' [("s", mkScope E' Δ' Γ'), ("e", x)] fn_whnf.body (Result.val y) →
      DeclDefEq E' Δ' Γ' x y)
    (h : EvalN prog m [("s", mkScope E Δ Γ), ("e", e)] fn_whnf_nat_value.body (Result.val (Val.con "Some" [v]))) :
    ∃ k : Nat, v = Val.int ↑k ∧ DeclDefEq E Δ Γ e (Val.con "NatLit" [Val.int ↑k]) := by
  unfold fn_whnf_nat_value at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vw, hvw, hmw⟩
  rcases evalN_global_inv hvw with ⟨m2, hm2, wvs, wd, hwvs, hwl, _, hwb⟩
  have h0w : lookupProg prog "whnf" = some fn_whnf := rfl
  rw [h0w] at hwl; injection hwl with hwd; subst hwd
  rcases evalListN_2_inv hwvs with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
  cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
  have hlt2 : m2 < m := Nat.lt_trans hm2 hm1
  have hde := hwhnf hlt2 hs he hwb
  have hsw : SafeVal vw := evalN_safe_global h0w rfl rfl (fun u hu => by
    cases hu with | head => exact hs | tail _ hu' => cases hu' with | head => exact he | tail _ h0 => cases h0) hwb
  cases hmw with
  | conHit _ _ _ _ _ _ _ vargs _ heq hlen hsome =>
    rcases vargs_1 hlen with ⟨nv, rfl⟩; subst heq
    rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs, hr⟩
    rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩
    cases evalN_var_eq hs1 rfl
    injection hr with _ hargs; injection hargs with hr'; subst hr'
    rcases safeVal_natLit_inv hsw with ⟨k, rfl⟩
    exact ⟨k, rfl, hde⟩
  | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
    cases hmw2 with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hif =>
      rcases vargs_2 hlen with ⟨c, ls, rfl⟩; subst heq
      rcases evalN_matchE_inv hif with ⟨_, _, veq, hveq, hmif⟩
      cases hmif with
      | conHit _ _ _ _ _ _ _ _ _ heqt _ hsome0 =>
        rcases evalN_prim_inv hveq with ⟨_, _, pvs, hpvs, hp⟩
        rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
        cases evalN_var_eq hp1 rfl
        have hp2_eq : p2 = declNameNatZero :=
          eval_nm2_val (a := [78, 97, 116]) (b := [122, 101, 114, 111]) (evalN_to_eval hp2)
        subst hp2_eq
        simp [evalPrim] at hp
        have hc_eq : c = declNameNatZero := by
          cases hv : valEq c declNameNatZero with
          | none => simp [hv, typeError] at hp
          | some eq =>
            simp [hv] at hp; subst hp
            cases eq with
            | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
            | false => simp [boolVal] at heqt
        subst hc_eq
        rcases evalN_con_inv hsome0 with ⟨_, _, svs, hsvs, hr⟩
        rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩
        cases evalN_int_eq hs1
        injection hr with _ hargs; injection hargs with hr'; subst hr'
        exact ⟨0, rfl, DeclDefEq.c_trans hde (DeclDefEq.c_red (DeclReduces.r_nat_zero_fold hNat))⟩
      | conMiss _ _ _ _ _ _ _ _ _ hmif2 =>
        cases hmif2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
        | conMiss _ _ _ _ _ _ _ _ _ hmif3 => cases hmif3
    | conMiss _ _ _ _ _ _ _ _ _ hmw3 =>
      cases hmw3 with
      | default _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr

private theorem eval_cond_str_step {cs : Val} {target : List Int} {thenE elseE : Expr} {r : Val}
    (h : Eval prog [("cs", cs)]
      (Expr.matchE (Expr.prim "equal" [Expr.var "cs", encodeIntListExpr target])
        [Clause.con "True" [] thenE, Clause.con "False" [] elseE])
      (Result.val r)) :
    (cs = declEncodeIntList target ∧ Eval prog [("cs", cs)] thenE (Result.val r)) ∨
    Eval prog [("cs", cs)] elseE (Result.val r) := by
  rcases eval_matchE_inv h with ⟨veq, hveq, hm⟩
  rcases eval_prim_inv hveq with ⟨pvs, hpvs, hp⟩
  rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
  cases eval_var_eq hp1 rfl
  rw [eval_intList_expr_inv hp2] at hp
  simp [evalPrim] at hp
  cases hv : valEq cs (declEncodeIntList target) with
  | none => simp [hv, typeError] at hp
  | some eq =>
    simp [hv] at hp; subst hp
    cases eq with
    | true =>
      have hcs := O_LVL_1.valEq_eq_some_true _ _ hv
      cases hm with
      | conHit _ _ _ _ _ _ _ va _ hl ht => rw [vargs_0 hl] at ht; exact Or.inl ⟨hcs, ht⟩
      | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)
    | false =>
      cases hm with
      | conHit _ _ _ _ _ _ _ _ heq _ _ => simp [boolVal] at heq
      | conMiss _ _ _ _ _ _ _ _ hm2 =>
        cases hm2 with
        | conHit _ _ _ _ _ _ _ va _ hl he => rw [vargs_0 hl] at he; exact Or.inr he
        | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [] rfl)

private theorem evalN_and_true_inv {n : Nat} {env : Env} {e1 e2 : Expr}
    (h : EvalN prog n env (Expr.matchE e1 [Clause.con "True" [] e2, Clause.con "False" [] (Expr.con "False" [])])
      (Result.val (Val.con "True" []))) :
    ∃ m1 m2, m1 < n ∧ m2 < n ∧
      EvalN prog m1 env e1 (Result.val (Val.con "True" [])) ∧
      EvalN prog m2 env e2 (Result.val (Val.con "True" [])) := by
  rcases evalN_bool_match_inv h with ⟨m1, m2, hm1, hm2, ⟨h1, h2⟩ | ⟨_, hcf⟩⟩
  · exact ⟨m1, m2, hm1, hm2, h1, h2⟩
  · simp at hcf

private theorem eval_some_op_inv {env : Env} {tag : String} {opv : Val}
    (h : Eval prog env (Expr.con "Some" [Expr.con tag []]) (Result.val (Val.con "Some" [opv]))) :
    opv = Val.con tag [] := by
  rcases eval_con_inv h with ⟨svs, hsvs, hr⟩
  rcases evalList_1_inv hsvs with ⟨v1, rfl, hv1⟩
  rcases eval_con_inv hv1 with ⟨nvs, hnvs, hr1⟩
  rw [evalList_0_inv hnvs] at hr1; subst hr1
  injection hr with _ hargs; exact (List.cons.inj hargs).1

private theorem eval_natop_lookup_to_decl {cs opv : Val}
    (h : Eval prog [("cs", cs)] fn_natop_lookup.body (Result.val (Val.con "Some" [opv]))) :
    ∃ op : O_LIT_1_2.MNatOp, opv = O_LIT_1_2.encodeNatOp op ∧
      Val.con "Str" [declNameNat, cs] = declNatopName (mnatOpToDecl op) := by
  unfold fn_natop_lookup at h; dsimp only at h
  rcases eval_cond_str_step (target := [97, 100, 100]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.add, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [115, 117, 98]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.sub, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [109, 117, 108]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.mul, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [100, 105, 118]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.div, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [109, 111, 100]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.mod, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [103, 99, 100]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.gcd, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [98, 101, 113]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.beq, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [98, 108, 101]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.ble, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [108, 97, 110, 100]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.land, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [108, 111, 114]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.lor, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [120, 111, 114]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.xor, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [115, 104, 105, 102, 116, 76, 101, 102, 116]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.shiftLeft, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [115, 104, 105, 102, 116, 82, 105, 103, 104, 116]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.shiftRight, eval_some_op_inv ht, rfl⟩
  rcases eval_cond_str_step (target := [112, 111, 119]) h with ⟨rfl, ht⟩ | h
  · exact ⟨.pow, eval_some_op_inv ht, rfl⟩
  rcases eval_con_inv h with ⟨_, _, hcon⟩; simp at hcon

private theorem eval_natop_of_to_decl {c opv : Val}
    (h : Eval prog [("c", c)] fn_natop_of.body (Result.val (Val.con "Some" [opv]))) :
    ∃ op : O_LIT_1_2.MNatOp, opv = O_LIT_1_2.encodeNatOp op ∧ c = declNatopName (mnatOpToDecl op) := by
  unfold fn_natop_of at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
  cases hmc with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hif =>
    rcases vargs_2 hlen with ⟨p, cs, rfl⟩; subst heq
    rcases eval_matchE_inv hif with ⟨veq, hveq, hmif⟩
    cases hmif with
    | conHit _ _ _ _ _ _ _ _ heqt _ hlkp =>
      rcases eval_prim_inv hveq with ⟨pvs, hpvs, hp⟩
      rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
      cases eval_var_eq hp1 rfl
      rcases eval_con_inv hp2 with ⟨svs, hsvs, hsr⟩
      rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
      rcases eval_con_inv hs1 with ⟨avs, havs, har⟩; rw [evalList_0_inv havs] at har; subst har
      have hs2_eq := eval_intList_expr_inv (cs := [78, 97, 116]) hs2; subst hs2_eq; subst hsr
      simp [evalPrim] at hp
      have hp_eq : p = declNameNat := by
        change (match valEq p declNameNat with | some eq => Result.val (boolVal eq) | none => typeError p) = Result.val veq at hp
        cases hv : valEq p declNameNat with
        | none => simp [hv, typeError] at hp
        | some eq =>
          simp only [hv, Result.val.injEq] at hp; subst hp
          cases eq with
          | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
          | false => simp [boolVal] at heqt
      subst hp_eq
      rcases eval_global_inv hlkp with ⟨lvs, ld, hlvs, hll, _, hlb⟩
      have h0 : lookupProg prog "natop-lookup" = some fn_natop_lookup := rfl
      rw [h0] at hll; injection hll with hld; subst hld
      rcases evalList_1_inv hlvs with ⟨l1, rfl, hl1⟩; cases eval_var_eq hl1 rfl
      exact eval_natop_lookup_to_decl hlb
    | conMiss _ _ _ _ _ _ _ _ hmif2 =>
      cases hmif2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hnone => rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon
      | conMiss _ _ _ _ _ _ _ _ hmif3 => cases hmif3
  | conMiss _ _ _ _ _ _ _ _ hmc2 =>
    cases hmc2 with
    | default _ _ _ _ _ hnone => rcases eval_con_inv hnone with ⟨_, _, hcon⟩; simp at hcon

private theorem eval_call_inv {env : Env} {fn : Expr} {args : List Expr} {r : Result}
    (h : Eval prog env (Expr.call fn args) r) :
    ∃ ps body cenv vs,
      Eval prog env fn (Result.val (Val.closure ps body cenv)) ∧
      EvalList prog env args vs ∧ ps.length = vs.length ∧
      Eval prog (List.zip ps vs ++ cenv) body r := by
  cases h with
  | call _ _ _ ps body cenv vs _ hfn hargs hlen hb =>
    exact ⟨ps, body, cenv, vs, hfn, hargs, hlen, hb⟩

private theorem eval_and_true_inv {env : Env} {e1 e2 : Expr}
    (h : Eval prog env
      (Expr.matchE e1 [Clause.con "True" [] e2, Clause.con "False" [] (Expr.con "False" [])])
      (Result.val (Val.con "True" []))) :
    Eval prog env e1 (Result.val (Val.con "True" [])) ∧
    Eval prog env e2 (Result.val (Val.con "True" [])) := by
  rcases eval_matchE_inv h with ⟨v1, hv1, hm1⟩
  cases hm1 with
  | conHit _ _ _ _ _ _ _ va heq hl h2 =>
    rw [vargs_0 hl] at heq; subst heq; rw [vargs_0 hl] at h2
    exact ⟨hv1, h2⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
    | conMiss _ _ _ _ _ _ _ _ hm3 => cases hm3

private theorem eval_equal_true_inv {env : Env} {e1 e2 : Expr}
    (h : Eval prog env (Expr.prim "equal" [e1, e2]) (Result.val (Val.con "True" []))) :
    ∃ v1 v2, Eval prog env e1 (Result.val v1) ∧ Eval prog env e2 (Result.val v2) ∧ v1 = v2 := by
  rcases eval_prim_inv h with ⟨vs, hvs, hp⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  simp [evalPrim] at hp
  cases hv : valEq v1 v2 with
  | none => simp [hv, typeError] at hp
  | some eq =>
    simp [hv] at hp
    cases eq with
    | true => exact ⟨v1, v2, h1, h2, O_LVL_1.valEq_eq_some_true _ _ hv⟩
    | false => simp [boolVal] at hp

private theorem eval_int_eq_true_inv {env : Env} {e1 e2 : Expr}
    (h : Eval prog env (Expr.prim "=" [e1, e2]) (Result.val (Val.con "True" []))) :
    ∃ n : Int, Eval prog env e1 (Result.val (Val.int n)) ∧ Eval prog env e2 (Result.val (Val.int n)) := by
  rcases eval_prim_inv h with ⟨vs, hvs, hp⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases v1 with
  | con _ _ => simp [evalPrim, typeError] at hp
  | closure _ _ _ => simp [evalPrim, typeError] at hp
  | int n1 =>
    cases v2 with
    | con _ _ => simp [evalPrim, typeError] at hp
    | closure _ _ _ => simp [evalPrim, typeError] at hp
    | int n2 =>
      simp [evalPrim] at hp
      have hn : n1 = n2 := by
        unfold boolVal at hp; split at hp
        · exact eq_of_beq (by assumption)
        · simp at hp
      subst hn; exact ⟨n1, h1, h2⟩

private theorem eval_nat_type_val {v : Val}
    (h : Eval prog [] fn_nat_type.body (Result.val v)) :
    v = declNatTypeVal := by
  unfold fn_nat_type at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, rfl⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_con_inv hv2 with ⟨nvs, hnvs, rfl⟩; rw [evalList_0_inv hnvs]
  rcases eval_global_inv hv1 with ⟨gvs, gd, hgvs, hgl, _, hgb⟩
  have h0 : lookupProg prog "nat-name" = some fn_nat_name := rfl
  rw [h0] at hgl; injection hgl with hgd; subst hgd
  rw [evalList_0_inv hgvs] at hgb
  unfold fn_nat_name at hgb; dsimp only at hgb
  have h1 : v1 = declNameNat := eval_str_name_expr_val (a := [78, 97, 116]) hgb
  subst h1; rfl

private theorem eval_type_1_val {v : Val}
    (h : Eval prog [] fn_type_1.body (Result.val v)) :
    v = declType1Val := by
  unfold fn_type_1 at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, rfl⟩
  rcases evalList_1_inv hvs with ⟨v1, rfl, hv1⟩
  rcases eval_con_inv hv1 with ⟨svs, hsvs, rfl⟩
  rcases evalList_1_inv hsvs with ⟨v2, rfl, hv2⟩
  rcases eval_con_inv hv2 with ⟨zvs, hzvs, rfl⟩
  rw [evalList_0_inv hzvs]; rfl

private theorem eval_list_of_val {u a v : Val}
    (h : Eval prog [("u", u), ("a", a)] fn_list_of.body (Result.val v)) :
    v = declListOfVal u a := by
  unfold fn_list_of at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, rfl⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  cases eval_var_eq hv2 rfl
  rcases eval_con_inv hv1 with ⟨cvs, hcvs, rfl⟩
  rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
  have h1 : c1 = declNameList := eval_str_name_expr_val (a := [76, 105, 115, 116]) hc1
  subst h1
  rcases eval_con_inv hc2 with ⟨lvs, hlvs, rfl⟩
  rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
  cases eval_var_eq hl1 rfl
  rcases eval_con_inv hl2 with ⟨nvs, hnvs, rfl⟩; rw [evalList_0_inv hnvs]; rfl

private theorem eval_array_of_val {u a v : Val}
    (h : Eval prog [("u", u), ("a", a)] fn_array_of.body (Result.val v)) :
    v = declArrayOfVal u a := by
  unfold fn_array_of at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, rfl⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  cases eval_var_eq hv2 rfl
  rcases eval_con_inv hv1 with ⟨cvs, hcvs, rfl⟩
  rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
  have h1 : c1 = declNameArray := eval_str_name_expr_val (a := [65, 114, 114, 97, 121]) hc1
  subst h1
  rcases eval_con_inv hc2 with ⟨lvs, hlvs, rfl⟩
  rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
  cases eval_var_eq hl1 rfl
  rcases eval_con_inv hl2 with ⟨nvs, hnvs, rfl⟩; rw [evalList_0_inv hnvs]; rfl

private theorem eval_list_ctor_shape_to_decl {E name mk : Val}
    (h : Eval prog [("env", E), ("name", name), ("mk", mk)] fn_list_ctor_shape_p.body
      (Result.val (Val.con "True" []))) :
    ∃ c u cty ps body cenv,
      mk = Val.closure ps body cenv ∧ ps.length = 1 ∧
      Eval prog [("env", E), ("name", name)] fn_env_lookup.body (Result.val (Val.con "Some" [c])) ∧
      DeclEnvLookup E name (some c) ∧
      DeclConstUParams c (Val.con "Cons" [u, Val.con "Nil" []]) ∧
      DeclConstType c cty ∧
      Eval prog (ps.zip [Val.con "Param" [u]] ++ cenv) body (Result.val cty) := by
  unfold fn_list_ctor_shape_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vel, hvel, hmel⟩
  rcases eval_global_inv hvel with ⟨evs, ed, hevs, hel, _, heb⟩
  have h0el : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
  rw [h0el] at hel; injection hel with hed; subst hed
  rcases evalList_2_inv hevs with ⟨e1, e2, rfl, he1, he2⟩
  cases eval_var_eq he1 rfl; cases eval_var_eq he2 rfl
  cases hmel with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hmup =>
    rcases vargs_1 hlen with ⟨c, rfl⟩; subst heq
    rcases eval_matchE_inv hmup with ⟨vup, hvup, hmu⟩
    rcases eval_global_inv hvup with ⟨uvs, ud, huvs, hul, _, hub⟩
    have h0cu : lookupProg prog "constant-uparams" = some fn_constant_uparams := rfl
    rw [h0cu] at hul; injection hul with hud; subst hud
    rcases evalList_1_inv huvs with ⟨u1, rfl, hu1⟩; cases eval_var_eq hu1 rfl
    cases hmu with
    | conHit _ _ _ _ _ _ _ uvargs uheq uhlen hand =>
      rcases vargs_2 uhlen with ⟨u, rest, rfl⟩; subst uheq
      rcases eval_and_true_inv hand with ⟨hrest, hty⟩
      rcases eval_equal_true_inv hrest with ⟨r1, r2, hr1, hr2, hreq⟩
      cases eval_var_eq hr1 rfl
      rcases eval_con_inv hr2 with ⟨nvs, hnvs, hr2'⟩; rw [evalList_0_inv hnvs] at hr2'; subst hr2'; subst hreq
      rcases eval_equal_true_inv hty with ⟨t1, t2, ht1, ht2, hteq⟩
      rcases eval_global_inv ht1 with ⟨tvs, td, htvs, htl, _, htb⟩
      have h0ct : lookupProg prog "constant-type" = some fn_constant_type := rfl
      rw [h0ct] at htl; injection htl with htd; subst htd
      rcases evalList_1_inv htvs with ⟨tc1, rfl, htc1⟩; cases eval_var_eq htc1 rfl
      rcases eval_call_inv ht2 with ⟨ps, body, cenv, cvs, hfn, hcvs, hplen, hcb⟩
      cases eval_var_eq hfn rfl
      rcases evalList_1_inv hcvs with ⟨vp, rfl, hvp⟩
      rcases eval_con_inv hvp with ⟨pvs, hpvs, hpr⟩
      rcases evalList_1_inv hpvs with ⟨vu, rfl, hvu⟩; cases eval_var_eq hvu rfl; subst hpr; subst hteq
      exact ⟨c, u, t1, ps, body, cenv, rfl, hplen, heb,
        eval_env_lookup_some_to_decl heb,
        eval_const_uparams_to_decl hub,
        eval_const_type_to_decl htb, hcb⟩
    | conMiss _ _ _ _ _ _ _ _ hmu2 =>
      cases hmu2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
      | conMiss _ _ _ _ _ _ _ _ hmu3 => cases hmu3
  | conMiss _ _ _ _ _ _ _ _ hmel2 =>
    cases hmel2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
    | conMiss _ _ _ _ _ _ _ _ hmel3 => cases hmel3

private theorem eval_enumeration_shape_1_to_decl {E name cn cty : Val}
    (h : Eval prog [("env", E), ("name", name),
                    ("cnames", encodeValList [cn]), ("ctypes", encodeValList [cty])]
      fn_enumeration_shape_p.body (Result.val (Val.con "True" []))) :
    ∃ cInd isRec flags lvl cMk i0 ci0 np0 nf0,
      DeclEnvLookup E name (some cInd) ∧
      DeclConstKind cInd (Val.con "InductiveK" [Val.int 0, Val.int 0,
        encodeValList [name], encodeValList [cn], isRec, flags, lvl]) ∧
      DeclTypedConstIn E name declType1Val false ∧
      DeclEnvLookup E cn (some cMk) ∧
      DeclConstKind cMk (Val.con "CtorK" [i0, ci0, np0, nf0]) ∧
      DeclTypedConstIn E cn cty false := by
  unfold fn_enumeration_shape_p at h; dsimp only at h
  rcases eval_and_true_inv h with ⟨htc, hmel⟩
  have hTypedName : DeclTypedConstIn E name declType1Val false := by
    rcases eval_global_inv htc with ⟨tvs, td, htvs, htl, _, htb⟩
    have h0tc : lookupProg prog "typed-constant?" = some fn_typed_constant_p := rfl
    rw [h0tc] at htl; injection htl with htd; subst htd
    rcases evalList_4_inv htvs with ⟨t1, t2, t3, t4, rfl, ht1, ht2, ht3, ht4⟩
    cases eval_var_eq ht1 rfl; cases eval_var_eq ht2 rfl
    rcases eval_global_inv ht3 with ⟨t1vs, t1d, ht1vs, ht1l, _, ht1b⟩
    have h0t1 : lookupProg prog "type-1" = some fn_type_1 := rfl
    rw [h0t1] at ht1l; injection ht1l with ht1d; subst ht1d
    rw [evalList_0_inv ht1vs] at ht1b; rw [eval_type_1_val ht1b] at htb
    rcases eval_con_inv ht4 with ⟨nvs, hnvs, hr⟩; rw [evalList_0_inv hnvs] at hr; subst hr
    exact typedConstIn_to_decl (O_LIT_1_2.eval_typed_constant_true_inv O_END_TO_END.litProg_KCModel htb)
  rcases eval_matchE_inv hmel with ⟨vel, hvel, hm⟩
  rcases eval_global_inv hvel with ⟨evs, ed, hevs, hel, _, heb⟩
  have h0el : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
  rw [h0el] at hel; injection hel with hed; subst hed
  rcases evalList_2_inv hevs with ⟨e1, e2, rfl, he1, he2⟩
  cases eval_var_eq he1 rfl; cases eval_var_eq he2 rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ vargs heq hlen hmk =>
    rcases vargs_1 hlen with ⟨cInd, rfl⟩; subst heq
    rcases eval_matchE_inv hmk with ⟨vk, hvk, hmk'⟩
    rcases eval_global_inv hvk with ⟨kvs, kd, hkvs, hkl, _, hkb⟩
    have h0ck : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
    rw [h0ck] at hkl; injection hkl with hkd; subst hkd
    rcases evalList_1_inv hkvs with ⟨k1, rfl, hk1⟩; cases eval_var_eq hk1 rfl
    cases hmk' with
    | conHit _ _ _ _ _ _ _ ivargs iheq ihlen hand1 =>
      rcases vargs_7 ihlen with ⟨p, nidx, all, ctors, isRec, flags, lvl, rfl⟩; subst iheq
      rcases eval_and_true_inv hand1 with ⟨hp0, hand2⟩
      rcases eval_int_eq_true_inv hp0 with ⟨pv, hpv1, hpv2⟩
      cases eval_var_eq hpv1 rfl; have hp0' := eval_int_eq hpv2; injection hp0' with hp0''; subst hp0''
      rcases eval_and_true_inv hand2 with ⟨hn0, hand3⟩
      rcases eval_int_eq_true_inv hn0 with ⟨nv, hnv1, hnv2⟩
      cases eval_var_eq hnv1 rfl; have hn0' := eval_int_eq hnv2; injection hn0' with hn0''; subst hn0''
      rcases eval_and_true_inv hand3 with ⟨hall, hand4⟩
      rcases eval_equal_true_inv hall with ⟨a1, a2, ha1, ha2, haeq⟩
      cases eval_var_eq ha1 rfl
      rcases eval_con_inv ha2 with ⟨avs, havs, har⟩
      rcases evalList_2_inv havs with ⟨aa1, aa2, rfl, haa1, haa2⟩
      cases eval_var_eq haa1 rfl
      rcases eval_con_inv haa2 with ⟨nvs, hnvs, hnr⟩; rw [evalList_0_inv hnvs] at hnr; subst hnr; subst har; subst haeq
      rcases eval_and_true_inv hand4 with ⟨hct, hcs⟩
      rcases eval_equal_true_inv hct with ⟨ct1, ct2, hct1, hct2, hcteq⟩
      cases eval_var_eq hct1 rfl; cases eval_var_eq hct2 rfl; subst hcteq
      rcases eval_global_inv hcs with ⟨csvs, csd, hcsvs, hcsl, _, hcsb⟩
      have h0cs : lookupProg prog "ctor-shapes?" = some fn_ctor_shapes_p := rfl
      rw [h0cs] at hcsl; injection hcsl with hcsd; subst hcsd
      rcases evalList_3_inv hcsvs with ⟨cs1, cs2, cs3, rfl, hcs1, hcs2, hcs3⟩
      cases eval_var_eq hcs1 rfl; cases eval_var_eq hcs2 rfl; cases eval_var_eq hcs3 rfl
      unfold fn_ctor_shapes_p at hcsb; dsimp only at hcsb
      rcases eval_matchE_inv hcsb with ⟨vn, hvn, hmn⟩; cases eval_var_eq hvn rfl
      cases hmn with
      | conHit _ _ _ _ _ _ _ _ heq' _ _ => simp [encodeValList] at heq'
      | conMiss _ _ _ _ _ _ _ _ hmn2 =>
        cases hmn2 with
        | conHit _ _ _ _ _ _ _ nvargs nheq nhlen hmt =>
          rcases vargs_2 nhlen with ⟨cn', nrest, rfl⟩
          injection nheq with _ nargs; injection nargs with hcn' hnr'; injection hnr' with hnr'' _
          subst hcn'; subst hnr''
          rcases eval_matchE_inv hmt with ⟨vt, hvt, hmty⟩; cases eval_var_eq hvt rfl
          cases hmty with
          | conHit _ _ _ _ _ _ _ tvargs theq thlen handc =>
            rcases vargs_2 thlen with ⟨cty', trest, rfl⟩
            injection theq with _ targs; injection targs with hcty' htr'; injection htr' with htr'' _
            subst hcty'; subst htr''
            rcases eval_and_true_inv handc with ⟨htcc, handc2⟩
            rcases eval_and_true_inv handc2 with ⟨hlkc, _⟩
            have hTypedMk : DeclTypedConstIn E cn cty false := by
              rcases eval_global_inv htcc with ⟨tvs, td, htvs, htl, _, htb⟩
              have h0tc : lookupProg prog "typed-constant?" = some fn_typed_constant_p := rfl
              rw [h0tc] at htl; injection htl with htd; subst htd
              rcases evalList_4_inv htvs with ⟨t1, t2, t3, t4, rfl, ht1, ht2, ht3, ht4⟩
              cases eval_var_eq ht1 rfl; cases eval_var_eq ht2 rfl; cases eval_var_eq ht3 rfl
              rcases eval_con_inv ht4 with ⟨nvs, hnvs, hr⟩; rw [evalList_0_inv hnvs] at hr; subst hr
              exact typedConstIn_to_decl (O_LIT_1_2.eval_typed_constant_true_inv O_END_TO_END.litProg_KCModel htb)
            rcases eval_matchE_inv hlkc with ⟨vlk, hvlk, hmlk⟩
            rcases eval_global_inv hvlk with ⟨lvs, ld, hlvs, hll, _, hlb⟩
            have h0lk : lookupProg prog "lookup-kind" = some fn_lookup_kind := rfl
            rw [h0lk] at hll; injection hll with hld; subst hld
            rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
            cases eval_var_eq hl1 rfl; cases eval_var_eq hl2 rfl
            cases hmlk with
            | conHit _ _ _ _ _ _ _ lvargs lheq lhlen hmkc =>
              rcases vargs_1 lhlen with ⟨kc, rfl⟩; subst lheq
              rcases eval_matchE_inv hmkc with ⟨vkc, hvkc, hmkc'⟩; cases eval_var_eq hvkc rfl
              cases hmkc' with
              | conHit _ _ _ _ _ _ _ cvargs cheq chlen _ =>
                rcases vargs_4 chlen with ⟨i0, ci0, np0, nf0, rfl⟩; subst cheq
                rcases eval_lookup_kind_to_decl hlb with ⟨cMk, hElMk, hCkMk⟩
                exact ⟨cInd, isRec, flags, lvl, cMk, i0, ci0, np0, nf0,
                  eval_env_lookup_some_to_decl heb, eval_const_kind_to_decl hkb, hTypedName,
                  hElMk, hCkMk, hTypedMk⟩
              | conMiss _ _ _ _ _ _ _ _ hmkc2 =>
                cases hmkc2 with
                | default _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
            | conMiss _ _ _ _ _ _ _ _ hmlk2 => cases hmlk2
          | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [cty, Val.con "Nil" []] rfl)
        | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [cn, Val.con "Nil" []] rfl)
    | conMiss _ _ _ _ _ _ _ _ hmk2 =>
      cases hmk2 with
      | default _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
  | conMiss _ _ _ _ _ _ _ _ hm2 => cases hm2

theorem eval_byte_array_shape_to_decl {E : Val}
    (h : Eval prog [("env", E)] fn_byte_array_shape_p.body (Result.val (Val.con "True" []))) :
    DeclByteArrayShapeOk E := by
  unfold fn_byte_array_shape_p at h; dsimp only at h
  rcases eval_and_true_inv h with ⟨hbase, hu8of⟩
  have hU8Of : DeclTypedConstIn E declNameUInt8OfNat
      (Val.con "Pi" [declNatTypeVal, declUInt8TypeVal]) false := by
    rcases eval_global_inv hu8of with ⟨tvs, td, htvs, htl, _, htb⟩
    have h0tc : lookupProg prog "typed-constant?" = some fn_typed_constant_p := rfl
    rw [h0tc] at htl; injection htl with htd; subst htd
    rcases evalList_4_inv htvs with ⟨t1, t2, t3, t4, rfl, ht1, ht2, ht3, ht4⟩
    cases eval_var_eq ht1 rfl
    have ht2_eq : t2 = declNameUInt8OfNat :=
      eval_nm2_val (a := [85, 73, 110, 116, 56]) (b := [111, 102, 78, 97, 116]) ht2
    subst ht2_eq
    rcases eval_con_inv ht3 with ⟨pvs, hpvs, hpr⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    rcases eval_global_inv hp1 with ⟨nvs, nd, hnvs, hnl, _, hnb⟩
    have h0nt : lookupProg prog "nat-type" = some fn_nat_type := rfl
    rw [h0nt] at hnl; injection hnl with hnd; subst hnd
    rw [evalList_0_inv hnvs] at hnb; rw [eval_nat_type_val hnb] at hpr
    rcases eval_global_inv hp2 with ⟨uvs, ud, huvs, hul, _, hub⟩
    have h0ut : lookupProg prog "uint8-type" = some fn_uint8_type := rfl
    rw [h0ut] at hul; injection hul with hud; subst hud
    rw [evalList_0_inv huvs] at hub; rw [eval_uint8_type_val hub] at hpr; subst hpr
    rcases eval_con_inv ht4 with ⟨fvs, hfvs, hfr⟩; rw [evalList_0_inv hfvs] at hfr; subst hfr
    exact typedConstIn_to_decl (O_LIT_1_2.eval_typed_constant_true_inv O_END_TO_END.litProg_KCModel htb)
  rcases eval_global_inv hbase with ⟨bvs, bd, hbvs, hbl, _, hbb⟩
  have h0bb : lookupProg prog "byte-array-base-shape?" = some fn_byte_array_base_shape_p := rfl
  rw [h0bb] at hbl; injection hbl with hbd; subst hbd
  rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1⟩; cases eval_var_eq hb1 rfl
  unfold fn_byte_array_base_shape_p at hbb; dsimp only at hbb
  rcases eval_letE_inv hbb with ⟨u8v, hu8v, hand1⟩
  have hu8_eq : u8v = declUInt8TypeVal := by
    rcases eval_global_inv hu8v with ⟨uvs, ud, huvs, hul, _, hub⟩
    have h0ut : lookupProg prog "uint8-type" = some fn_uint8_type := rfl
    rw [h0ut] at hul; injection hul with hud; subst hud
    rw [evalList_0_inv huvs] at hub; exact eval_uint8_type_val hub
  subst hu8_eq
  rcases eval_and_true_inv hand1 with ⟨hnat, hand2⟩
  rcases eval_and_true_inv hand2 with ⟨hu8ty, hand3⟩
  rcases eval_and_true_inv hand3 with ⟨hnil, hand4⟩
  rcases eval_and_true_inv hand4 with ⟨hcons, hand5⟩
  rcases eval_and_true_inv hand5 with ⟨harrmk, hand6⟩
  rcases eval_and_true_inv hand6 with ⟨harrck, hand7⟩
  rcases eval_and_true_inv hand7 with ⟨henum, hsl⟩
  have hNatD : DeclNatShapeOk E := by
    rcases eval_global_inv hnat with ⟨nvs, nd, hnvs, hnl, _, hnb⟩
    have h0ns : lookupProg prog "nat-shape?" = some fn_nat_shape_p := rfl
    rw [h0ns] at hnl; injection hnl with hnd; subst hnd
    rcases evalList_1_inv hnvs with ⟨n1, rfl, hn1⟩; cases eval_var_eq hn1 rfl
    exact natShapeOk_to_decl (O_LIT_1_2.O_LIT_1_nat_shape_sound O_END_TO_END.litProg_KCModel E hnb)
  have hU8D : DeclTypedConstIn E declNameUInt8 declType1Val false := by
    rcases eval_global_inv hu8ty with ⟨tvs, td, htvs, htl, _, htb⟩
    have h0tc : lookupProg prog "typed-constant?" = some fn_typed_constant_p := rfl
    rw [h0tc] at htl; injection htl with htd; subst htd
    rcases evalList_4_inv htvs with ⟨t1, t2, t3, t4, rfl, ht1, ht2, ht3, ht4⟩
    cases eval_var_eq ht1 rfl
    have ht2_eq : t2 = declNameUInt8 := eval_str_name_expr_val (a := [85, 73, 110, 116, 56]) ht2
    subst ht2_eq
    rcases eval_global_inv ht3 with ⟨t1vs, t1d, ht1vs, ht1l, _, ht1b⟩
    have h0t1 : lookupProg prog "type-1" = some fn_type_1 := rfl
    rw [h0t1] at ht1l; injection ht1l with ht1d; subst ht1d
    rw [evalList_0_inv ht1vs] at ht1b; rw [eval_type_1_val ht1b] at htb
    rcases eval_con_inv ht4 with ⟨fvs, hfvs, hfr⟩; rw [evalList_0_inv hfvs] at hfr; subst hfr
    exact typedConstIn_to_decl (O_LIT_1_2.eval_typed_constant_true_inv O_END_TO_END.litProg_KCModel htb)
  have hNilD : ∃ cNil u, DeclEnvLookup E declNameListNil (some cNil) ∧
      DeclConstUParams cNil (Val.con "Cons" [u, Val.con "Nil" []]) ∧
      DeclConstType cNil
        (Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
                       declListOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 0])]) := by
    rcases eval_global_inv hnil with ⟨lvs, ld, hlvs, hll, _, hlb⟩
    have h0lc : lookupProg prog "list-ctor-shape?" = some fn_list_ctor_shape_p := rfl
    rw [h0lc] at hll; injection hll with hld; subst hld
    rcases evalList_3_inv hlvs with ⟨l1, l2, l3, rfl, hl1, hl2, hl3⟩
    cases eval_var_eq hl1 rfl
    have hl2_eq : l2 = declNameListNil :=
      eval_nm2_val (a := [76, 105, 115, 116]) (b := [110, 105, 108]) hl2
    subst hl2_eq; cases hl3
    rcases eval_list_ctor_shape_to_decl hlb with ⟨cNil, u, cty, ps, body, cenv, hcl, _, _, hel, hup, hcty, hcb⟩
    injection hcl with hps hbo hcenv; subst hps; subst hbo; subst hcenv
    rcases eval_con_inv hcb with ⟨pvs, hpvs, hpr⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    rcases eval_con_inv hp1 with ⟨svs, hsvs, hsr⟩
    rcases evalList_1_inv hsvs with ⟨s1, rfl, hs1⟩
    rcases eval_con_inv hs1 with ⟨scvs, hscvs, hscr⟩
    rcases evalList_1_inv hscvs with ⟨sc1, rfl, hsc1⟩; cases eval_var_eq hsc1 rfl; subst hscr; subst hsr
    rcases eval_global_inv hp2 with ⟨lovs, lod, hlovs, hlol, _, hlob⟩
    have h0lo : lookupProg prog "list-of" = some fn_list_of := rfl
    rw [h0lo] at hlol; injection hlol with hlod; subst hlod
    rcases evalList_2_inv hlovs with ⟨lo1, lo2, rfl, hlo1, hlo2⟩
    cases eval_var_eq hlo1 rfl
    rcases eval_con_inv hlo2 with ⟨bvs, hbvs, hbr⟩
    rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1⟩; cases eval_int_eq hb1; subst hbr
    rw [eval_list_of_val hlob] at hpr; subst hpr
    exact ⟨cNil, u, hel, hup, hcty⟩
  have hConsD : ∃ cCons u, DeclEnvLookup E declNameListCons (some cCons) ∧
      DeclConstUParams cCons (Val.con "Cons" [u, Val.con "Nil" []]) ∧
      DeclConstType cCons
        (Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
          Val.con "Pi" [Val.con "BVar" [Val.int 0],
            Val.con "Pi" [declListOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 1]),
                          declListOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 2])]]]) := by
    rcases eval_global_inv hcons with ⟨lvs, ld, hlvs, hll, _, hlb⟩
    have h0lc : lookupProg prog "list-ctor-shape?" = some fn_list_ctor_shape_p := rfl
    rw [h0lc] at hll; injection hll with hld; subst hld
    rcases evalList_3_inv hlvs with ⟨l1, l2, l3, rfl, hl1, hl2, hl3⟩
    cases eval_var_eq hl1 rfl
    have hl2_eq : l2 = declNameListCons :=
      eval_nm2_val (a := [76, 105, 115, 116]) (b := [99, 111, 110, 115]) hl2
    subst hl2_eq; cases hl3
    rcases eval_list_ctor_shape_to_decl hlb with ⟨cCons, u, cty, ps, body, cenv, hcl, _, _, hel, hup, hcty, hcb⟩
    injection hcl with hps hbo hcenv; subst hps; subst hbo; subst hcenv
    rcases eval_con_inv hcb with ⟨pvs, hpvs, hpr⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    rcases eval_con_inv hp1 with ⟨svs, hsvs, hsr⟩
    rcases evalList_1_inv hsvs with ⟨s1, rfl, hs1⟩
    rcases eval_con_inv hs1 with ⟨scvs, hscvs, hscr⟩
    rcases evalList_1_inv hscvs with ⟨sc1, rfl, hsc1⟩; cases eval_var_eq hsc1 rfl; subst hscr; subst hsr
    rcases eval_con_inv hp2 with ⟨p2vs, hp2vs, hp2r⟩
    rcases evalList_2_inv hp2vs with ⟨p2a, p2b, rfl, hp2a, hp2b⟩
    rcases eval_con_inv hp2a with ⟨b0vs, hb0vs, hb0r⟩
    rcases evalList_1_inv hb0vs with ⟨b0, rfl, hb0⟩; cases eval_int_eq hb0; subst hb0r
    rcases eval_con_inv hp2b with ⟨p3vs, hp3vs, hp3r⟩
    rcases evalList_2_inv hp3vs with ⟨p3a, p3b, rfl, hp3a, hp3b⟩
    have h0lo : lookupProg prog "list-of" = some fn_list_of := rfl
    rcases eval_global_inv hp3a with ⟨lovs1, lod1, hlovs1, hlol1, _, hlob1⟩
    rw [h0lo] at hlol1; injection hlol1 with hlod1; subst hlod1
    rcases evalList_2_inv hlovs1 with ⟨lo1a, lo1b, rfl, hlo1a, hlo1b⟩; cases eval_var_eq hlo1a rfl
    rcases eval_con_inv hlo1b with ⟨b1vs, hb1vs, hb1r⟩
    rcases evalList_1_inv hb1vs with ⟨b1, rfl, hb1⟩; cases eval_int_eq hb1; subst hb1r
    rw [eval_list_of_val hlob1] at hp3r
    rcases eval_global_inv hp3b with ⟨lovs2, lod2, hlovs2, hlol2, _, hlob2⟩
    rw [h0lo] at hlol2; injection hlol2 with hlod2; subst hlod2
    rcases evalList_2_inv hlovs2 with ⟨lo2a, lo2b, rfl, hlo2a, hlo2b⟩; cases eval_var_eq hlo2a rfl
    rcases eval_con_inv hlo2b with ⟨b2vs, hb2vs, hb2r⟩
    rcases evalList_1_inv hb2vs with ⟨b2, rfl, hb2⟩; cases eval_int_eq hb2; subst hb2r
    rw [eval_list_of_val hlob2] at hp3r; subst hp3r; subst hp2r; subst hpr
    exact ⟨cCons, u, hel, hup, hcty⟩
  have hArrMkD : ∃ cArrMk u i ci np nf, DeclEnvLookup E declNameArrayMk (some cArrMk) ∧
      DeclConstKind cArrMk (Val.con "CtorK" [i, ci, np, nf]) ∧
      DeclConstUParams cArrMk (Val.con "Cons" [u, Val.con "Nil" []]) ∧
      DeclConstType cArrMk
        (Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
          Val.con "Pi" [declListOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 0]),
                        declArrayOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 1])]]) := by
    rcases eval_global_inv harrmk with ⟨lvs, ld, hlvs, hll, _, hlb⟩
    have h0lc : lookupProg prog "list-ctor-shape?" = some fn_list_ctor_shape_p := rfl
    rw [h0lc] at hll; injection hll with hld; subst hld
    rcases evalList_3_inv hlvs with ⟨l1, l2, l3, rfl, hl1, hl2, hl3⟩
    cases eval_var_eq hl1 rfl
    have hl2_eq : l2 = declNameArrayMk :=
      eval_nm2_val (a := [65, 114, 114, 97, 121]) (b := [109, 107]) hl2
    subst hl2_eq; cases hl3
    rcases eval_list_ctor_shape_to_decl hlb with ⟨cArrMk, u, cty, ps, body, cenv, hcl, _, helEv, hel, hup, hcty, hcb⟩
    injection hcl with hps hbo hcenv; subst hps; subst hbo; subst hcenv
    rcases eval_con_inv hcb with ⟨pvs, hpvs, hpr⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    rcases eval_con_inv hp1 with ⟨svs, hsvs, hsr⟩
    rcases evalList_1_inv hsvs with ⟨s1, rfl, hs1⟩
    rcases eval_con_inv hs1 with ⟨scvs, hscvs, hscr⟩
    rcases evalList_1_inv hscvs with ⟨sc1, rfl, hsc1⟩; cases eval_var_eq hsc1 rfl; subst hscr; subst hsr
    rcases eval_con_inv hp2 with ⟨p2vs, hp2vs, hp2r⟩
    rcases evalList_2_inv hp2vs with ⟨p2a, p2b, rfl, hp2a, hp2b⟩
    rcases eval_global_inv hp2a with ⟨lovs, lod, hlovs, hlol, _, hlob⟩
    have h0lo : lookupProg prog "list-of" = some fn_list_of := rfl
    rw [h0lo] at hlol; injection hlol with hlod; subst hlod
    rcases evalList_2_inv hlovs with ⟨lo1, lo2, rfl, hlo1, hlo2⟩; cases eval_var_eq hlo1 rfl
    rcases eval_con_inv hlo2 with ⟨b0vs, hb0vs, hb0r⟩
    rcases evalList_1_inv hb0vs with ⟨b0, rfl, hb0⟩; cases eval_int_eq hb0; subst hb0r
    rw [eval_list_of_val hlob] at hp2r
    rcases eval_global_inv hp2b with ⟨aovs, aod, haovs, haol, _, haob⟩
    have h0ao : lookupProg prog "array-of" = some fn_array_of := rfl
    rw [h0ao] at haol; injection haol with haod; subst haod
    rcases evalList_2_inv haovs with ⟨ao1, ao2, rfl, hao1, hao2⟩; cases eval_var_eq hao1 rfl
    rcases eval_con_inv hao2 with ⟨b1vs, hb1vs, hb1r⟩
    rcases evalList_1_inv hb1vs with ⟨b1, rfl, hb1⟩; cases eval_int_eq hb1; subst hb1r
    rw [eval_array_of_val haob] at hp2r; subst hp2r; subst hpr
    -- Get CtorK from harrck
    rcases eval_matchE_inv harrck with ⟨vlk, hvlk, hmlk⟩
    rcases eval_global_inv hvlk with ⟨lkvs, lkd, hlkvs, hlkl, _, hlkb⟩
    have h0lk : lookupProg prog "lookup-kind" = some fn_lookup_kind := rfl
    rw [h0lk] at hlkl; injection hlkl with hlkd; subst hlkd
    rcases evalList_2_inv hlkvs with ⟨lk1, lk2, rfl, hlk1, hlk2⟩
    cases eval_var_eq hlk1 rfl
    have hlk2_eq : lk2 = declNameArrayMk :=
      eval_nm2_val (a := [65, 114, 114, 97, 121]) (b := [109, 107]) hlk2
    subst hlk2_eq
    cases hmlk with
    | conHit _ _ _ _ _ _ _ kvargs kheq khlen hmk =>
      rcases vargs_1 khlen with ⟨k, rfl⟩; subst kheq
      rcases eval_matchE_inv hmk with ⟨vk, hvk, hmk'⟩; cases eval_var_eq hvk rfl
      cases hmk' with
      | conHit _ _ _ _ _ _ _ cvargs cheq chlen _ =>
        rcases vargs_4 chlen with ⟨i, ci, np, nf, rfl⟩; subst cheq
        unfold fn_lookup_kind at hlkb; dsimp only at hlkb
        rcases eval_matchE_inv hlkb with ⟨velk, hvelk, hmelk⟩
        rcases eval_global_inv hvelk with ⟨ekvs, ekd, hekvs, hekl, _, hekb⟩
        have h0el : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
        rw [h0el] at hekl; injection hekl with hekd; subst hekd
        rcases evalList_2_inv hekvs with ⟨ek1, ek2, rfl, hek1, hek2⟩
        cases eval_var_eq hek1 rfl; cases eval_var_eq hek2 rfl
        have hdet := O_CORE.eval_det hekb helEv
        injection hdet with hdet'; subst hdet'
        cases hmelk with
        | conHit _ _ _ _ _ _ _ evargs' eheq' ehlen' hck' =>
          rcases vargs_1 ehlen' with ⟨cArrMk', rfl⟩
          injection eheq' with _ hargs'; injection hargs' with hcEq _; subst hcEq
          rcases eval_con_inv hck' with ⟨svs', hsvs', hsr'⟩
          rcases evalList_1_inv hsvs' with ⟨sk1, rfl, hsk1⟩
          injection hsr' with _ sargs'; injection sargs' with hsk1' _; subst hsk1'
          rcases eval_global_inv hsk1 with ⟨ckvs', ckd', hckvs', hckl', _, hckb'⟩
          have h0ck : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
          rw [h0ck] at hckl'; injection hckl' with hckd'; subst hckd'
          rcases evalList_1_inv hckvs' with ⟨ck1', rfl, hck1'⟩; cases eval_var_eq hck1' rfl
          exact ⟨cArrMk, u, i, ci, np, nf, hel, eval_const_kind_to_decl hckb', hup, hcty⟩
        | conMiss _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [cArrMk] rfl)
      | conMiss _ _ _ _ _ _ _ _ hmk2 =>
        cases hmk2 with | default _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
    | conMiss _ _ _ _ _ _ _ _ hmlk2 =>
      cases hmlk2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
      | conMiss _ _ _ _ _ _ _ _ hmlk3 => cases hmlk3
  have hEnumD : ∃ cInd isRec flags lvl cMk i0 ci0 np0 nf0,
      DeclEnvLookup E declNameByteArray (some cInd) ∧
      DeclConstKind cInd (Val.con "InductiveK" [Val.int 0, Val.int 0,
        encodeValList [declNameByteArray], encodeValList [declNameByteArrayMk], isRec, flags, lvl]) ∧
      DeclTypedConstIn E declNameByteArray declType1Val false ∧
      DeclEnvLookup E declNameByteArrayMk (some cMk) ∧
      DeclConstKind cMk (Val.con "CtorK" [i0, ci0, np0, nf0]) ∧
      DeclTypedConstIn E declNameByteArrayMk
        (Val.con "Pi" [declArrayOfVal (Val.con "Zero" []) declUInt8TypeVal, declByteArrayTypeVal]) false := by
    rcases eval_global_inv henum with ⟨evs, ed, hevs, hel, _, heb⟩
    have h0en : lookupProg prog "enumeration-shape?" = some fn_enumeration_shape_p := rfl
    rw [h0en] at hel; injection hel with hed; subst hed
    rcases evalList_4_inv hevs with ⟨e1, e2, e3, e4, rfl, he1, he2, he3, he4⟩
    cases eval_var_eq he1 rfl
    have he2_eq : e2 = declNameByteArray :=
      eval_str_name_expr_val (a := [66, 121, 116, 101, 65, 114, 114, 97, 121]) he2
    subst he2_eq
    rcases eval_con_inv he3 with ⟨c3vs, hc3vs, hc3r⟩
    rcases evalList_2_inv hc3vs with ⟨c3a, c3b, rfl, hc3a, hc3b⟩
    have hc3a_eq : c3a = declNameByteArrayMk :=
      eval_nm2_val (a := [66, 121, 116, 101, 65, 114, 114, 97, 121]) (b := [109, 107]) hc3a
    subst hc3a_eq
    rcases eval_con_inv hc3b with ⟨nvs, hnvs, hnr⟩; rw [evalList_0_inv hnvs] at hnr; subst hnr; subst hc3r
    rcases eval_con_inv he4 with ⟨c4vs, hc4vs, hc4r⟩
    rcases evalList_2_inv hc4vs with ⟨c4a, c4b, rfl, hc4a, hc4b⟩
    rcases eval_con_inv hc4b with ⟨nvs', hnvs', hnr'⟩; rw [evalList_0_inv hnvs'] at hnr'; subst hnr'
    rcases eval_con_inv hc4a with ⟨pvs, hpvs, hpr⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    rcases eval_global_inv hp1 with ⟨aovs, aod, haovs, haol, _, haob⟩
    have h0ao : lookupProg prog "array-of" = some fn_array_of := rfl
    rw [h0ao] at haol; injection haol with haod; subst haod
    rcases evalList_2_inv haovs with ⟨ao1, ao2, rfl, hao1, hao2⟩
    rcases eval_con_inv hao1 with ⟨zvs, hzvs, hzr⟩; rw [evalList_0_inv hzvs] at hzr; subst hzr
    cases eval_var_eq hao2 rfl; rw [eval_array_of_val haob] at hpr
    rcases eval_global_inv hp2 with ⟨btvs, btd, hbtvs, hbtl, _, hbtb⟩
    have h0bt : lookupProg prog "byte-array-type" = some fn_byte_array_type := rfl
    rw [h0bt] at hbtl; injection hbtl with hbtd; subst hbtd
    rw [evalList_0_inv hbtvs] at hbtb; rw [eval_byte_array_type_val hbtb] at hpr
    subst hpr; subst hc4r
    exact eval_enumeration_shape_1_to_decl heb
  have hSlD : ∃ k cinfo, DeclStructureLike E declNameByteArray k cinfo := by
    rcases eval_matchE_inv hsl with ⟨vsl, hvsl, hmsl⟩
    rcases eval_global_inv hvsl with ⟨svs, sd, hsvs, hsl', _, hsb⟩
    have h0sl : lookupProg prog "structure-like?" = some fn_structure_like_p := rfl
    rw [h0sl] at hsl'; injection hsl' with hsd; subst hsd
    rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
    cases eval_var_eq hs1 rfl
    have hs2_eq : s2 = declNameByteArray :=
      eval_str_name_expr_val (a := [66, 121, 116, 101, 65, 114, 114, 97, 121]) hs2
    subst hs2_eq
    cases hmsl with
    | conHit _ _ _ _ _ _ _ pvargs pheq phlen _ =>
      rcases vargs_1 phlen with ⟨pr, rfl⟩; subst pheq
      rcases eval_structure_like_some_pair hsb with ⟨k, cinfo, rfl⟩
      exact ⟨k, cinfo, eval_structure_like_to_decl hsb⟩
    | conMiss _ _ _ _ _ _ _ _ hmsl2 =>
      cases hmsl2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
      | conMiss _ _ _ _ _ _ _ _ hmsl3 => cases hmsl3
  rcases hEnumD with ⟨cInd, isRec, flags, lvl, cMk, i0, ci0, np0, nf0, h1, h2, h3, h4, h5, h6⟩
  rcases hSlD with ⟨k, cinfo, h7⟩
  exact ⟨hNatD, hU8D, hU8Of, hNilD, hConsD, hArrMkD,
    ⟨cInd, isRec, flags, lvl, cMk, i0, ci0, np0, nf0, k, cinfo, h1, h2, h3, h4, h5, h6, h7⟩⟩

theorem eval_str_shape_32_to_decl {E : Val}
    (h : Eval prog [("env", E)] fn_str_shape_32_p.body (Result.val (Val.con "True" []))) :
    DeclStrShape32Ok E := by
  unfold fn_str_shape_32_p at h; dsimp only at h
  rcases eval_and_true_inv h with ⟨hba, hand1⟩
  rcases eval_and_true_inv hand1 with ⟨hsty, hsl⟩
  have hBaD : DeclByteArrayShapeOk E := by
    rcases eval_global_inv hba with ⟨bvs, bd, hbvs, hbl, _, hbb⟩
    have h0ba : lookupProg prog "byte-array-shape?" = some fn_byte_array_shape_p := rfl
    rw [h0ba] at hbl; injection hbl with hbd; subst hbd
    rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1⟩; cases eval_var_eq hb1 rfl
    exact eval_byte_array_shape_to_decl hbb
  have hStrD : DeclTypedConstIn E declNameString declType1Val false := by
    rcases eval_global_inv hsty with ⟨tvs, td, htvs, htl, _, htb⟩
    have h0tc : lookupProg prog "typed-constant?" = some fn_typed_constant_p := rfl
    rw [h0tc] at htl; injection htl with htd; subst htd
    rcases evalList_4_inv htvs with ⟨t1, t2, t3, t4, rfl, ht1, ht2, ht3, ht4⟩
    cases eval_var_eq ht1 rfl
    have ht2_eq : t2 = declNameString :=
      eval_str_name_expr_val (a := [83, 116, 114, 105, 110, 103]) ht2
    subst ht2_eq
    rcases eval_global_inv ht3 with ⟨t1vs, t1d, ht1vs, ht1l, _, ht1b⟩
    have h0t1 : lookupProg prog "type-1" = some fn_type_1 := rfl
    rw [h0t1] at ht1l; injection ht1l with ht1d; subst ht1d
    rw [evalList_0_inv ht1vs] at ht1b; rw [eval_type_1_val ht1b] at htb
    rcases eval_con_inv ht4 with ⟨fvs, hfvs, hfr⟩; rw [evalList_0_inv hfvs] at hfr; subst hfr
    exact typedConstIn_to_decl (O_LIT_1_2.eval_typed_constant_true_inv O_END_TO_END.litProg_KCModel htb)
  rcases eval_matchE_inv hsl with ⟨vsl, hvsl, hmsl⟩
  rcases eval_global_inv hvsl with ⟨svs, sd, hsvs, hsl', _, hsb⟩
  have h0sl : lookupProg prog "structure-like?" = some fn_structure_like_p := rfl
  rw [h0sl] at hsl'; injection hsl' with hsd; subst hsd
  rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
  cases eval_var_eq hs1 rfl
  have hs2_eq : s2 = declNameString :=
    eval_str_name_expr_val (a := [83, 116, 114, 105, 110, 103]) hs2
  subst hs2_eq
  cases hmsl with
  | conHit _ _ _ _ _ _ _ pvargs pheq phlen hmpair =>
    rcases vargs_1 phlen with ⟨pair, rfl⟩; subst pheq
    rcases eval_matchE_inv hmpair with ⟨vpr, hvpr, hmpr⟩; cases eval_var_eq hvpr rfl
    cases hmpr with
    | conHit _ _ _ _ _ _ _ mpargs mpheq mphlen hmind =>
      rcases vargs_2 mphlen with ⟨ind, cinfo, rfl⟩; subst mpheq
      rcases eval_matchE_inv hmind with ⟨vi, hvi, hmi⟩; cases eval_var_eq hvi rfl
      cases hmi with
      | conHit _ _ _ _ _ _ _ ivargs iheq ihlen handp =>
        rcases vargs_7 ihlen with ⟨p, nidx, all, ctors, isRec, flags, lvl, rfl⟩; subst iheq
        rcases eval_and_true_inv handp with ⟨hp0, handn⟩
        rcases eval_int_eq_true_inv hp0 with ⟨pv, hpv1, hpv2⟩
        cases eval_var_eq hpv1 rfl; have hp0' := eval_int_eq hpv2; injection hp0' with hp0''; subst hp0''
        rcases eval_and_true_inv handn with ⟨hn0, handa⟩
        rcases eval_int_eq_true_inv hn0 with ⟨nv, hnv1, hnv2⟩
        cases eval_var_eq hnv1 rfl; have hn0' := eval_int_eq hnv2; injection hn0' with hn0''; subst hn0''
        rcases eval_and_true_inv handa with ⟨hall, handc⟩
        rcases eval_equal_true_inv hall with ⟨a1, a2, ha1, ha2, haeq⟩
        cases eval_var_eq ha1 rfl
        rcases eval_con_inv ha2 with ⟨avs, havs, har⟩
        rcases evalList_2_inv havs with ⟨aa1, aa2, rfl, haa1, haa2⟩
        have haa1_eq : aa1 = declNameString :=
          eval_str_name_expr_val (a := [83, 116, 114, 105, 110, 103]) haa1
        subst haa1_eq
        rcases eval_con_inv haa2 with ⟨nvs, hnvs, hnr⟩; rw [evalList_0_inv hnvs] at hnr; subst hnr; subst har; subst haeq
        rcases eval_and_true_inv handc with ⟨hct, handu⟩
        rcases eval_equal_true_inv hct with ⟨ct1, ct2, hct1, hct2, hcteq⟩
        cases eval_var_eq hct1 rfl
        rcases eval_con_inv hct2 with ⟨cv2s, hcv2s, hcv2r⟩
        rcases evalList_2_inv hcv2s with ⟨cv2a, cv2b, rfl, hcv2a, hcv2b⟩
        have hcv2a_eq : cv2a = declNameStringOfByteArray :=
          eval_nm2_val (a := [83, 116, 114, 105, 110, 103])
            (b := [111, 102, 66, 121, 116, 101, 65, 114, 114, 97, 121]) hcv2a
        subst hcv2a_eq
        rcases eval_con_inv hcv2b with ⟨nvs', hnvs', hnr'⟩; rw [evalList_0_inv hnvs'] at hnr'; subst hnr'; subst hcv2r; subst hcteq
        rcases eval_and_true_inv handu with ⟨hup, hmck⟩
        rcases eval_equal_true_inv hup with ⟨u1, u2, hu1, hu2, hueq⟩
        rcases eval_con_inv hu2 with ⟨nvs'', hnvs'', hnr''⟩; rw [evalList_0_inv hnvs''] at hnr''; subst hnr''; subst hueq
        rcases eval_global_inv hu1 with ⟨uvs, ud, huvs, hul, _, hub⟩
        have h0cu : lookupProg prog "constant-uparams" = some fn_constant_uparams := rfl
        rw [h0cu] at hul; injection hul with hud; subst hud
        rcases evalList_1_inv huvs with ⟨uu1, rfl, huu1⟩; cases eval_var_eq huu1 rfl
        rcases eval_matchE_inv hmck with ⟨vck, hvck, hmck'⟩
        rcases eval_global_inv hvck with ⟨ckvs, ckd, hckvs, hckl, _, hckb⟩
        have h0ck : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
        rw [h0ck] at hckl; injection hckl with hckd; subst hckd
        rcases evalList_1_inv hckvs with ⟨ck1, rfl, hck1⟩; cases eval_var_eq hck1 rfl
        cases hmck' with
        | conHit _ _ _ _ _ _ _ ckvargs ckheq ckhlen handnf =>
          rcases vargs_4 ckhlen with ⟨ci, ccidx, cnp, cnf, rfl⟩; subst ckheq
          rcases eval_and_true_inv handnf with ⟨hnf2, hmct⟩
          rcases eval_int_eq_true_inv hnf2 with ⟨nfv, hnfv1, hnfv2⟩
          cases eval_var_eq hnfv1 rfl; have hnf2' := eval_int_eq hnfv2; injection hnf2' with hnf2''; subst hnf2''
          rcases eval_matchE_inv hmct with ⟨vct, hvct, hmct'⟩
          rcases eval_global_inv hvct with ⟨ctvs, ctd, hctvs, hctl, _, hctb⟩
          have h0ct : lookupProg prog "constant-type" = some fn_constant_type := rfl
          rw [h0ct] at hctl; injection hctl with hctd; subst hctd
          rcases evalList_1_inv hctvs with ⟨ct1', rfl, hct1'⟩; cases eval_var_eq hct1' rfl
          cases hmct' with
          | conHit _ _ _ _ _ _ _ pi1args pi1heq pi1hlen handd1 =>
            rcases vargs_2 pi1hlen with ⟨d1, b1, rfl⟩; subst pi1heq
            rcases eval_and_true_inv handd1 with ⟨hd1, hmb1⟩
            rcases eval_equal_true_inv hd1 with ⟨d1a, d1b, hd1a, hd1b, hd1eq⟩
            cases eval_var_eq hd1a rfl
            rcases eval_global_inv hd1b with ⟨btvs, btd, hbtvs, hbtl, _, hbtb⟩
            have h0bt : lookupProg prog "byte-array-type" = some fn_byte_array_type := rfl
            rw [h0bt] at hbtl; injection hbtl with hbtd; subst hbtd
            rw [evalList_0_inv hbtvs] at hbtb; rw [eval_byte_array_type_val hbtb] at hd1eq; subst hd1eq
            rcases eval_matchE_inv hmb1 with ⟨vb1, hvb1, hmb1'⟩; cases eval_var_eq hvb1 rfl
            cases hmb1' with
            | conHit _ _ _ _ _ _ _ pi2args pi2heq pi2hlen hb2eq =>
              rcases vargs_2 pi2hlen with ⟨d2, b2, rfl⟩; subst pi2heq
              rcases eval_equal_true_inv hb2eq with ⟨b2a, b2b, hb2a, hb2b, hb2eq'⟩
              cases eval_var_eq hb2a rfl
              rcases eval_con_inv hb2b with ⟨svs2, hsvs2, hsr2⟩
              rcases evalList_2_inv hsvs2 with ⟨s2a, s2b, rfl, hs2a, hs2b⟩
              have hs2a_eq : s2a = declNameString :=
                eval_str_name_expr_val (a := [83, 116, 114, 105, 110, 103]) hs2a
              subst hs2a_eq
              rcases eval_con_inv hs2b with ⟨nvs3, hnvs3, hnr3⟩; rw [evalList_0_inv hnvs3] at hnr3; subst hnr3
              subst hsr2; subst hb2eq'
              exact ⟨hBaD, hStrD, isRec, flags, lvl, cinfo, ci, ccidx, cnp, d2,
                eval_structure_like_to_decl hsb,
                eval_const_uparams_to_decl hub,
                eval_const_kind_to_decl hckb,
                eval_const_type_to_decl hctb⟩
            | conMiss _ _ _ _ _ _ _ _ hmb1'' =>
              cases hmb1'' with | default _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
          | conMiss _ _ _ _ _ _ _ _ hmct2 =>
            cases hmct2 with | default _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
        | conMiss _ _ _ _ _ _ _ _ hmck2 =>
          cases hmck2 with | default _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
      | conMiss _ _ _ _ _ _ _ _ hmi2 => cases hmi2
    | conMiss _ _ _ _ _ _ _ _ hmpr2 => cases hmpr2
  | conMiss _ _ _ _ _ _ _ _ hmsl2 =>
    cases hmsl2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hf => rcases eval_con_inv hf with ⟨_, _, hcon⟩; simp at hcon
    | conMiss _ _ _ _ _ _ _ _ hmsl3 => cases hmsl3

/-- **Concrete `nat-step` soundness (discharging Finding 1's `nat_step_defeq`!)**:
    Every successful `nat-step s e ⇓ Some r` on `SafeVal` inputs implies `DeclDefEq E Δ Γ e r`
    using ONLY `DeclTT` (`r_natlit_succ`, `r_nat_zero_fold`, `r_natop`) and `O_LIT_1_2`. -/
theorem decl_nat_step_defeq {m : Nat} {E Δ : Val} {Γ : CtxData} {e r : Val}
    (hs : SafeVal (mkScope E Δ Γ)) (he : SafeVal e)
    (hwhnf : ∀ {m' : Nat} {E' Δ' : Val} {Γ' : CtxData} {x y : Val}, m' < m →
      SafeVal (mkScope E' Δ' Γ') → SafeVal x →
      EvalN prog m' [("s", mkScope E' Δ' Γ'), ("e", x)] fn_whnf.body (Result.val y) →
      DeclDefEq E' Δ' Γ' x y)
    (h : EvalN prog m [("s", mkScope E Δ Γ), ("e", e)] fn_nat_step.body
      (Result.val (Val.con "Some" [r]))) :
    DeclDefEq E Δ Γ e r := by
  unfold fn_nat_step at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vhd, hvhd, hmhd⟩
  rcases evalN_global_inv hvhd with ⟨_, _, hvs, hd, hhvs, hhl, _, hhb⟩
  have h0ah : lookupProg prog "app-head" = some fn_app_head := rfl
  rw [h0ah] at hhl; injection hhl with hhd; subst hhd
  rcases evalListN_1_inv hhvs with ⟨_, _, h1, rfl, hh1⟩; cases evalN_var_eq hh1 rfl
  cases hmhd with
  | conHit m2 _ _ _ _ _ _ cvargs _ cheq chlen hif =>
    rcases vargs_2 chlen with ⟨c, ls, rfl⟩; subst cheq
    have hbase2 : m2 < m := Nat.lt_trans (Nat.lt_succ_self m2) hm1
    rcases evalN_matchE_inv hif with ⟨m3, hm3, veq, hveq, hmif⟩
    cases hmif with
    | conHit m4 _ _ _ _ _ _ _ _ heqt _ hsucc =>
      -- Case 1: Nat.succ folding (C-NATLIT inverse)
      rcases evalN_prim_inv hveq with ⟨_, _, pvs, hpvs, hp⟩
      rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
      cases evalN_var_eq hp1 rfl
      have hp2_eq : p2 = declNameNatSucc :=
        eval_nm2_val (a := [78, 97, 116]) (b := [115, 117, 99, 99]) (evalN_to_eval hp2)
      subst hp2_eq
      simp [evalPrim] at hp
      have hc_eq : c = declNameNatSucc := by
        cases hv : valEq c declNameNatSucc with
        | none => simp [hv, typeError] at hp
        | some eq =>
          simp [hv] at hp; subst hp
          cases eq with
          | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
          | false => simp [boolVal] at heqt
      subst hc_eq
      rcases evalN_global_inv hsucc with ⟨m5, hm5, svs, sd, hsvs, hsl, _, hsb⟩
      have h0ss : lookupProg prog "succ-step" = some fn_succ_step := rfl
      rw [h0ss] at hsl; injection hsl with hsd; subst hsd
      rcases evalListN_3_inv hsvs with ⟨_, _, _, _, _, _, s1, s2, args, rfl, hs1, hs2, hargs⟩
      cases evalN_var_eq hs1 rfl; cases evalN_var_eq hs2 rfl
      rcases evalN_global_inv hargs with ⟨_, _, avs, ad, havs, hal, _, hab⟩
      have h0aa : lookupProg prog "app-args" = some fn_app_args := rfl
      rw [h0aa] at hal; injection hal with had; subst had
      rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
      rcases eval_app_head_args_decomp (evalN_to_eval hhb) (evalN_to_eval hab) with ⟨argsL, rfl, he_eq⟩
      unfold fn_succ_step at hsb; dsimp only at hsb
      rcases evalN_matchE_inv hsb with ⟨m6, hm6, va, hva, hma⟩
      cases evalN_var_eq hva rfl
      cases hma with
      | conHit m7 _ _ _ _ _ _ avargs _ aheq ahlen hifs =>
        rcases vargs_2 ahlen with ⟨a, rest, rfl⟩
        cases argsL with
        | nil => simp [encodeValList] at aheq
        | cons a0 restL =>
          simp only [encodeValList] at aheq
          injection aheq with _ haargs; injection haargs with ha0 hrest0; injection hrest0 with hrest1
          subst ha0; subst hrest1
          rcases evalN_matchE_inv hifs with ⟨m8, hm8, vcond, hvcond, hmcond⟩
          cases hmcond with
          | conHit m9 _ _ _ _ _ _ cvargs' _ hcond_t hcond_len hwnv =>
            rw [vargs_0 hcond_len] at hcond_t; subst hcond_t
            -- Unpack (and (equal ls (Nil)) (and (equal rest (Nil)) (nat-shape? (scope-env s)))) = True
            rcases evalN_bool_match_inv hvcond with ⟨_, _, _, _, ⟨hls_e, hand2⟩ | ⟨_, hcf⟩⟩
            · rcases evalN_prim_inv hls_e with ⟨_, _, lvs, hlvs, hlp⟩
              rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
              cases evalN_var_eq hl1 rfl
              rcases evalN_con_inv hl2 with ⟨_, _, nvs, hnvs, hnr⟩; rw [evalListN_0_inv hnvs] at hnr; subst hnr
              simp [evalPrim] at hlp
              have hls_nil : ls = Val.con "Nil" [] := by
                cases hv : valEq ls (Val.con "Nil" []) with
                | none => simp [hv, typeError] at hlp
                | some eq =>
                  simp [hv] at hlp
                  cases eq with
                  | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
                  | false => simp [boolVal] at hlp
              subst hls_nil
              rcases evalN_bool_match_inv hand2 with ⟨_, _, _, _, ⟨hrest_e, hns_e⟩ | ⟨_, hcf⟩⟩
              · rcases evalN_prim_inv hrest_e with ⟨_, _, rvs, hrvs, hrp⟩
                rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
                cases evalN_var_eq hr1 rfl
                rcases evalN_con_inv hr2 with ⟨_, _, nvs, hnvs, hnr⟩; rw [evalListN_0_inv hnvs] at hnr; subst hnr
                simp [evalPrim] at hrp
                have hrest_nil : encodeValList restL = Val.con "Nil" [] := by
                  cases hv : valEq (encodeValList restL) (Val.con "Nil" []) with
                  | none => simp [hv, typeError] at hrp
                  | some eq =>
                    simp [hv] at hrp
                    cases eq with
                    | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
                    | false => simp [boolVal] at hrp
                cases restL with
                | cons _ _ => simp [encodeValList] at hrest_nil
                | nil =>
                  simp only [applyArgs] at he_eq; subst he_eq
                  have hsa : SafeVal a0 := safeVal_con_mem he (List.Mem.tail _ (List.Mem.head _))
                  rcases evalN_global_inv hns_e with ⟨_, _, nsvs, nsd, hnsvs, hnsl, _, hnsb⟩
                  have h0ns : lookupProg prog "nat-shape?" = some fn_nat_shape_p := rfl
                  rw [h0ns] at hnsl; injection hnsl with hnsd; subst hnsd
                  rcases evalListN_1_inv hnsvs with ⟨_, _, se1, rfl, hse1⟩
                  rcases evalN_global_inv hse1 with ⟨_, _, sevs, sed, hsevs, hsel, _, hseb⟩
                  have h0se : lookupProg prog "scope-env" = some fn_scope_env := rfl
                  rw [h0se] at hsel; injection hsel with hsed; subst hsed
                  rcases evalListN_1_inv hsevs with ⟨_, _, s1', rfl, hs1'⟩; cases evalN_var_eq hs1' rfl
                  have hse_eq : se1 = E := by
                    unfold fn_scope_env at hseb; dsimp only at hseb
                    rcases evalN_matchE_inv hseb with ⟨_, _, sv, hsv, hms⟩; cases evalN_var_eq hsv rfl
                    cases hms with
                    | conHit _ _ _ _ _ _ _ svargs _ sheq shlen hret =>
                      rcases vargs_3 shlen with ⟨e0, d0, c0, rfl⟩
                      injection sheq with _ shargs; injection shargs with he0 _; subst he0
                      cases evalN_var_eq hret rfl; rfl
                    | conMiss _ _ _ _ _ _ _ _ hmiss _ =>
                      exact absurd rfl (hmiss [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]] rfl)
                  rcases hse_eq.symm with rfl
                  have hNatD : DeclNatShapeOk E :=
                    natShapeOk_to_decl (O_LIT_1_2.O_LIT_1_nat_shape_sound O_END_TO_END.litProg_KCModel E (evalN_to_eval hnsb))
                  rcases evalN_matchE_inv hwnv with ⟨m10, hm10, vw, hvw, hmw⟩
                  rcases evalN_global_inv hvw with ⟨m11, hm11, wvs, wd, hwvs, hwl, _, hwb⟩
                  have h0wnv : lookupProg prog "whnf-nat-value" = some fn_whnf_nat_value := rfl
                  rw [h0wnv] at hwl; injection hwl with hwd; subst hwd
                  rcases evalListN_2_inv hwvs with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
                  cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
                  cases hmw with
                  | conHit _ _ _ _ _ _ _ wvargs _ wheq whlen hsome =>
                    rcases vargs_1 whlen with ⟨nv, rfl⟩; subst wheq
                    have hlt11 : m11 < m := Nat.lt_trans hm11 (Nat.lt_trans hm10 (Nat.lt_trans (Nat.lt_succ_self m9)
                      (Nat.lt_trans hm8 (Nat.lt_trans (Nat.lt_succ_self m7) (Nat.lt_trans hm6
                        (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4) (Nat.lt_trans hm3 hbase2))))))))
                    rcases eval_whnf_nat_value_defeq hNatD hs hsa (fun hlt' => hwhnf (Nat.lt_trans hlt' hlt11)) hwb with ⟨k, rfl, hde_a⟩
                    rcases evalN_con_inv hsome with ⟨_, _, svs', hsvs', hr⟩
                    rcases evalListN_1_inv hsvs' with ⟨_, _, nl, rfl, hnl⟩
                    rcases evalN_con_inv hnl with ⟨_, _, nlvs, hnlvs, hnlr⟩
                    rcases evalListN_1_inv hnlvs with ⟨_, _, addv, rfl, haddv⟩
                    rcases evalN_prim_inv haddv with ⟨_, _, pvs', hpvs', hp'⟩
                    rcases evalListN_2_inv hpvs' with ⟨_, _, _, _, p1', p2', rfl, hp1', hp2'⟩
                    cases evalN_var_eq hp1' rfl; cases evalN_int_eq hp2'
                    simp [evalPrim] at hp'; subst hp'; subst hnlr
                    injection hr with _ hrargs; injection hrargs with hr'; subst hr'
                    have hadd_eq : (↑k : Int) + 1 = ↑(k + 1) := by omega
                    rw [hadd_eq]
                    exact DeclDefEq.c_trans
                      (DeclDefEq.c_app DeclDefEq.c_refl hde_a)
                      (DeclDefEq.c_symm (DeclDefEq.c_red (DeclReduces.r_natlit_succ (n := k) hNatD)))
                  | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
                    cases hmw2 with
                    | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                    | conMiss _ _ _ _ _ _ _ _ _ hmw3 => cases hmw3
              · simp at hcf
            · simp at hcf
          | conMiss _ _ _ _ _ _ _ _ _ hmcond2 =>
            cases hmcond2 with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
            | conMiss _ _ _ _ _ _ _ _ _ hmcond3 => cases hmcond3
      | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
        cases hma2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
        | conMiss _ _ _ _ _ _ _ _ _ hma3 => cases hma3
    | conMiss _ _ _ _ _ _ _ _ _ hmif2 =>
      cases hmif2 with
      | conHit m4 _ _ _ _ _ _ _ _ _ _ hmode =>
        -- Case 2: R-NATOP via natop-step
        rcases evalN_matchE_inv hmode with ⟨m5, hm5, _, _, hmmode⟩
        cases hmmode with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
        | conMiss _ _ _ _ _ _ _ _ _ hmmode2 =>
          cases hmmode2 with
          | default m6 _ _ _ _ _ hnatof =>
            rcases evalN_matchE_inv hnatof with ⟨m7, hm7, vop, hvop, hmop⟩
            rcases evalN_global_inv hvop with ⟨_, _, ovs, od, hovs, hol, _, hob⟩
            have h0no : lookupProg prog "natop-of" = some fn_natop_of := rfl
            rw [h0no] at hol; injection hol with hod; subst hod
            rcases evalListN_1_inv hovs with ⟨_, _, o1, rfl, ho1⟩; cases evalN_var_eq ho1 rfl
            cases hmop with
            | conHit m8 _ _ _ _ _ _ ovargs _ oheq ohlen hns =>
              rcases vargs_1 ohlen with ⟨opv, rfl⟩; subst oheq
              rcases eval_natop_of_to_decl (evalN_to_eval hob) with ⟨op, rfl, rfl⟩
              rcases evalN_global_inv hns with ⟨m9, hm9, nsvs, nsd, hnsvs, hnsl, _, hnsb⟩
              have h0nst : lookupProg prog "natop-step" = some fn_natop_step := rfl
              rw [h0nst] at hnsl; injection hnsl with hnsd; subst hnsd
              rcases evalListN_5_inv hnsvs with ⟨_, _, _, _, _, _, _, _, _, _, s1, op1, c1, ls1, args, rfl, hs1, hop1, hc1, hls1, hargs⟩
              cases evalN_var_eq hs1 rfl; cases evalN_var_eq hop1 rfl
              cases evalN_var_eq hc1 rfl; cases evalN_var_eq hls1 rfl
              rcases evalN_global_inv hargs with ⟨_, _, avs, ad, havs, hal, _, hab⟩
              have h0aa : lookupProg prog "app-args" = some fn_app_args := rfl
              rw [h0aa] at hal; injection hal with had; subst had
              rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
              rcases eval_app_head_args_decomp (evalN_to_eval hhb) (evalN_to_eval hab) with ⟨argsL, rfl, he_eq⟩
              have hlt9 : m9 < m := Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self m8)
                (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self m6) (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4) (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans hm3 hbase2))))))))
              -- Unpack fn_natop_step directly to get info, e0, e1, a, b, and all side conditions
              unfold fn_natop_step at hnsb; dsimp only at hnsb
              rcases evalN_letE_inv hnsb with ⟨m10, hm10, env0, henv0, hmel0⟩
              have henv_eq : env0 = E := by
                rcases evalN_global_inv henv0 with ⟨_, _, sevs, sed, hsevs, hsel, _, hseb⟩
                have h0se : lookupProg prog "scope-env" = some fn_scope_env := rfl
                rw [h0se] at hsel; injection hsel with hsed; subst hsed
                rcases evalListN_1_inv hsevs with ⟨_, _, s1', rfl, hs1'⟩; cases evalN_var_eq hs1' rfl
                unfold fn_scope_env at hseb; dsimp only at hseb
                rcases evalN_matchE_inv hseb with ⟨_, _, sv, hsv, hms⟩; cases evalN_var_eq hsv rfl
                cases hms with
                | conHit _ _ _ _ _ _ _ svargs _ sheq shlen hret =>
                  rcases vargs_3 shlen with ⟨e0, d0, c0, rfl⟩
                  injection sheq with _ shargs; injection shargs with he0 _; subst he0
                  cases evalN_var_eq hret rfl; rfl
                | conMiss _ _ _ _ _ _ _ _ hmiss _ =>
                  exact absurd rfl (hmiss [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]] rfl)
              rcases henv_eq.symm with rfl
              rcases evalN_matchE_inv hmel0 with ⟨m11, hm11, vel, hvel, hmel⟩
              rcases evalN_global_inv hvel with ⟨_, _, elvs, eld, helvs, hell, _, helb⟩
              have h0el : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
              rw [h0el] at hell; injection hell with held; subst held
              rcases evalListN_2_inv helvs with ⟨_, _, _, _, el1, el2, rfl, hel1, hel2⟩
              cases evalN_var_eq hel1 rfl; cases evalN_var_eq hel2 rfl
              cases hmel with
              | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
              | conMiss _ _ _ _ _ _ _ _ _ hmel2 =>
                cases hmel2 with
                | conHit m12 _ _ _ _ _ _ ivargs _ iheq ihlen hlet1 =>
                  rcases vargs_1 ihlen with ⟨info, rfl⟩; subst iheq
                  rcases evalN_letE_inv hlet1 with ⟨m13, hm13, vval, hvval, hlet2⟩
                  rcases evalN_letE_inv hlet2 with ⟨m14, hm14, vall, hvall, hifn⟩
                  rcases evalN_matchE_inv hifn with ⟨m15, hm15, vcond, hvcond, hmifn⟩
                  cases hmifn with
                  | conHit m16 _ _ _ _ _ _ tvargs _ theq thlen hwa =>
                    rw [vargs_0 thlen] at theq; subst theq; rw [vargs_0 thlen] at hwa
                    -- Unpack condition: len = 2, ls = Nil, (val ∨ allowed), typed-constant?, nat-shape?, (not bool ∨ bool-shape?)
                    have hargs2 : ∃ e0 e1, argsL = [e0, e1] := by
                      rcases evalN_bool_match_inv hvcond with ⟨_, _, _, _, ⟨hlen_e, _⟩ | ⟨_, hcf⟩⟩
                      · rcases evalN_prim_inv hlen_e with ⟨_, _, pvs, hpvs, hp⟩
                        rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                        cases evalN_int_eq hp2
                        rcases evalN_global_inv hp1 with ⟨_, _, lvs, ld, hlvs, hll, _, hlb⟩
                        have h0len : lookupProg prog "length" = some fn_length := rfl
                        rw [h0len] at hll; injection hll with hld; subst hld
                        rcases evalListN_1_inv hlvs with ⟨_, _, l1, rfl, hl1⟩; cases evalN_var_eq hl1 rfl
                        rcases eval_length_to_decl (evalN_to_eval hlb) with ⟨al', hal', rfl⟩
                        have hal_eq : al' = argsL := by
                          have hev : ∀ xs ys : List Val, encodeValList xs = encodeValList ys → xs = ys := by
                            intro xs
                            induction xs with
                            | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => simp [encodeValList] at h
                            | cons x xs ih =>
                              intro ys h; cases ys with
                              | nil => simp [encodeValList] at h
                              | cons y ys =>
                                simp only [encodeValList] at h
                                injection h with _ ha; injection ha with hxy htl; injection htl with htl' _
                                rw [hxy, ih ys htl']
                          exact hev al' argsL hal'.symm
                        rcases hal_eq with rfl
                        simp [evalPrim] at hp
                        have hlen2 : al'.length = 2 := by
                          unfold boolVal at hp; split at hp
                          · rename_i hbeq; have := eq_of_beq hbeq; omega
                          · simp at hp
                        match al', hlen2 with | [e0, e1], _ => exact ⟨e0, e1, rfl⟩
                      · simp at hcf
                    rcases hargs2 with ⟨e0, e1, rfl⟩
                    -- Unpack the remaining conjuncts of hvcond
                    rcases evalN_and_true_inv hvcond with ⟨_, _, _, _, _, hc2⟩
                    rcases evalN_and_true_inv hc2 with ⟨_, _, _, _, hls_e, hc3⟩
                    have hls_nil : ls = Val.con "Nil" [] := by
                      rcases evalN_prim_inv hls_e with ⟨_, _, pvs, hpvs, hp⟩
                      rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                      cases evalN_var_eq hp1 rfl
                      rcases evalN_con_inv hp2 with ⟨_, _, nvs, hnvs, hnr⟩; rw [evalListN_0_inv hnvs] at hnr; subst hnr
                      simp [evalPrim] at hp
                      cases hv : valEq ls (Val.con "Nil" []) with
                      | none => simp [hv, typeError] at hp
                      | some eq =>
                        simp [hv] at hp
                        cases eq with
                        | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
                        | false => simp [boolVal] at hp
                    subst hls_nil
                    simp only [applyArgs] at he_eq; subst he_eq
                    have hse0 : SafeVal e0 := safeVal_con_mem (safeVal_con_mem he (List.Mem.head _)) (List.Mem.tail _ (List.Mem.head _))
                    have hse1 : SafeVal e1 := safeVal_con_mem he (List.Mem.tail _ (List.Mem.head _))
                    rcases evalN_and_true_inv hc3 with ⟨_, _, _, _, _, hc4⟩
                    rcases evalN_and_true_inv hc4 with ⟨_, _, _, _, htc_e, hc5⟩
                    rcases evalN_and_true_inv hc5 with ⟨_, _, _, _, hns_e, hbs_e⟩
                    have hNatD : DeclNatShapeOk E := by
                      rcases evalN_global_inv hns_e with ⟨_, _, nsvs', nsd', hnsvs', hnsl', _, hnsb'⟩
                      have h0ns : lookupProg prog "nat-shape?" = some fn_nat_shape_p := rfl
                      rw [h0ns] at hnsl'; injection hnsl' with hnsd'; subst hnsd'
                      rcases evalListN_1_inv hnsvs' with ⟨_, _, e1', rfl, he1'⟩; cases evalN_var_eq he1' rfl
                      exact natShapeOk_to_decl (O_LIT_1_2.O_LIT_1_nat_shape_sound O_END_TO_END.litProg_KCModel E (evalN_to_eval hnsb'))
                    have hBoolD : declNatopIsBool (mnatOpToDecl op) = true → DeclBoolShapeOk E := by
                      intro hisb
                      rcases evalN_matchE_inv hbs_e with ⟨_, _, vnb, hvnb, hmnb⟩
                      rcases evalN_global_inv hvnb with ⟨_, _, nvs, nd, hnvs, hnl, _, hnb⟩
                      have h0not : lookupProg prog "not" = some fn_not := rfl
                      rw [h0not] at hnl; injection hnl with hnd; subst hnd
                      rcases evalListN_1_inv hnvs with ⟨_, _, vb, rfl, hvb⟩
                      rcases evalN_global_inv hvb with ⟨_, _, bvs, bd, hbvs, hbl, _, hbb⟩
                      have h0nb : lookupProg prog "natop-bool?" = some fn_natop_bool_p := rfl
                      rw [h0nb] at hbl; injection hbl with hbd; subst hbd
                      rcases evalListN_1_inv hbvs with ⟨_, _, b1, rfl, hb1⟩; cases evalN_var_eq hb1 rfl
                      have hvb_t : vb = Val.con "True" [] := by
                        cases op <;> simp [mnatOpToDecl, declNatopIsBool] at hisb
                        all_goals (
                          unfold fn_natop_bool_p at hbb; dsimp only at hbb
                          rcases evalN_matchE_inv hbb with ⟨_, _, vo, hvo, hmo⟩; cases evalN_var_eq hvo rfl
                          first
                          | (cases hmo with
                             | conHit _ _ _ _ _ _ _ _ _ _ _ ht => rcases evalN_con_inv ht with ⟨_, _, nvs', hnvs', hr'⟩; rw [evalListN_0_inv hnvs'] at hr'; exact hr'
                             | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl))
                          | (cases hmo with
                             | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp [O_LIT_1_2.encodeNatOp] at heqf
                             | conMiss _ _ _ _ _ _ _ _ _ hmo2 => cases hmo2 with
                               | conHit _ _ _ _ _ _ _ _ _ _ _ ht => rcases evalN_con_inv ht with ⟨_, _, nvs', hnvs', hr'⟩; rw [evalListN_0_inv hnvs'] at hr'; exact hr'
                               | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)))
                      subst hvb_t
                      have hvnb_f : vnb = Val.con "False" [] := by
                        unfold fn_not at hnb; dsimp only at hnb
                        rcases evalN_matchE_inv hnb with ⟨_, _, v1, hv1, hm1'⟩; cases evalN_var_eq hv1 rfl
                        cases hm1' with
                        | conHit _ _ _ _ _ _ _ _ _ _ _ hf => rcases evalN_con_inv hf with ⟨_, _, nvs', hnvs', hr'⟩; rw [evalListN_0_inv hnvs'] at hr'; exact hr'
                        | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
                      subst hvnb_f
                      cases hmnb with
                      | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
                      | conMiss _ _ _ _ _ _ _ _ _ hmnb2 =>
                        cases hmnb2 with
                        | conHit _ _ _ _ _ _ _ _ _ _ _ hbs' =>
                          rcases evalN_global_inv hbs' with ⟨_, _, bsvs, bsd, hbsvs, hbsl, _, hbsb⟩
                          have h0bs : lookupProg prog "bool-shape?" = some fn_bool_shape_p := rfl
                          rw [h0bs] at hbsl; injection hbsl with hbsd; subst hbsd
                          rcases evalListN_1_inv hbsvs with ⟨_, _, bs1, rfl, hbs1⟩; cases evalN_var_eq hbs1 rfl
                          exact boolShapeOk_to_decl (O_LIT_1_2.O_LIT_1_bool_shape_sound O_END_TO_END.litProg_KCModel E (evalN_to_eval hbsb))
                        | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
                    have hTypedD : DeclTypedConstIn E (declNatopName (mnatOpToDecl op)) (declNatopTypeVal (mnatOpToDecl op)) true := by
                      rcases evalN_global_inv htc_e with ⟨_, _, tvs, td, htvs, htl, _, htb⟩
                      have h0tc : lookupProg prog "typed-constant?" = some fn_typed_constant_p := rfl
                      rw [h0tc] at htl; injection htl with htd; subst htd
                      rcases evalListN_4_inv htvs with ⟨_, _, _, _, _, _, _, _, t1, t2, t3, t4, rfl, ht1, ht2, ht3, ht4⟩
                      cases evalN_var_eq ht1 rfl; cases evalN_var_eq ht2 rfl
                      rcases evalN_con_inv ht4 with ⟨_, _, nvs', hnvs', hr'⟩; rw [evalListN_0_inv hnvs'] at hr'; subst hr'
                      have ht3_eq : t3 = declNatopTypeVal (mnatOpToDecl op) := by
                        rcases evalN_global_inv ht3 with ⟨_, _, ntvs, ntd, hntvs, hntl, _, hntb⟩
                        have h0nt : lookupProg prog "natop-type" = some fn_natop_type := rfl
                        rw [h0nt] at hntl; injection hntl with hntd; subst hntd
                        rcases evalListN_1_inv hntvs with ⟨_, _, nt1, rfl, hnt1⟩; cases evalN_var_eq hnt1 rfl
                        rw [← declNatopTypeVal_eq op]
                        exact O_LIT_1_2.eval_natop_type_inv O_END_TO_END.litProg_KCModel (evalN_to_eval hntb)
                      subst ht3_eq
                      exact typedConstIn_to_decl (O_LIT_1_2.eval_typed_constant_true_inv O_END_TO_END.litProg_KCModel (evalN_to_eval htb))
                    -- Now unpack hwa (whnf-nat-value on nth args 0 and nth args 1)
                    have hbase16 : m16 < m := Nat.lt_trans (Nat.lt_succ_self m16) (Nat.lt_trans hm15
                      (Nat.lt_trans hm14 (Nat.lt_trans hm13 (Nat.lt_trans (Nat.lt_succ_self m12)
                        (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm11 (Nat.lt_trans hm10 hlt9)))))))
                    rcases evalN_matchE_inv hwa with ⟨m17, hm17, va, hva, hma⟩
                    rcases evalN_global_inv hva with ⟨m18, hm18, wvs1, wd1, hwvs1, hwl1, _, hwb1⟩
                    have h0wnv : lookupProg prog "whnf-nat-value" = some fn_whnf_nat_value := rfl
                    rw [h0wnv] at hwl1; injection hwl1 with hwd1; subst hwd1
                    rcases evalListN_2_inv hwvs1 with ⟨_, _, _, _, w1, ae0, rfl, hw1, hae0⟩
                    cases evalN_var_eq hw1 rfl
                    have hae0_eq : ae0 = e0 := by
                      rcases evalN_global_inv hae0 with ⟨_, _, nvs1, nd1, hnvs1, hnl1, _, hnb1⟩
                      have h0nth : lookupProg prog "nth" = some fn_nth := rfl
                      rw [h0nth] at hnl1; injection hnl1 with hnd1; subst hnd1
                      rcases evalListN_2_inv hnvs1 with ⟨_, _, _, _, n1, n2, rfl, hn1, hn2⟩
                      cases evalN_var_eq hn1 rfl; cases evalN_int_eq hn2
                      unfold fn_nth at hnb1; dsimp only at hnb1
                      rcases evalN_matchE_inv hnb1 with ⟨_, _, vn, hvn, hmn⟩; cases evalN_var_eq hvn rfl
                      cases hmn with
                      | conHit _ _ _ _ _ _ _ nvargs _ nheq nhlen hif0 =>
                        rcases vargs_2 nhlen with ⟨x0, r0, rfl⟩
                        injection nheq with _ nargs; injection nargs with hx0 _; subst hx0
                        rcases evalN_matchE_inv hif0 with ⟨_, _, vp, hvp, hmp⟩
                        rcases evalN_prim_inv hvp with ⟨_, _, pvs, hpvs, hp⟩
                        rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                        cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2
                        simp [evalPrim, boolVal] at hp; subst hp
                        cases hmp with
                        | conHit _ _ _ _ _ _ _ _ _ _ _ hret => cases evalN_var_eq hret rfl; rfl
                        | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
                      | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [e0, encodeValList [e1]] rfl)
                    subst hae0_eq
                    cases hma with
                    | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                    | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
                      cases hma2 with
                      | conHit m19 _ _ _ _ _ _ avargs _ aheq ahlen hwb_m =>
                        rcases vargs_1 ahlen with ⟨av, rfl⟩; subst aheq
                        have hlt18 : m18 < m := Nat.lt_trans hm18 (Nat.lt_trans hm17 hbase16)
                        rcases eval_whnf_nat_value_defeq hNatD hs hse0 (fun hlt' => hwhnf (Nat.lt_trans hlt' hlt18)) hwb1 with ⟨ka, hav_eq, hde_e0⟩
                        subst hav_eq
                        have hbase19 : m19 < m := Nat.lt_trans (Nat.lt_succ_self m19) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm17 hbase16))
                        rcases evalN_matchE_inv hwb_m with ⟨m20, hm20, vb, hvb, hmb⟩
                        rcases evalN_global_inv hvb with ⟨m21, hm21, wvs2, wd2, hwvs2, hwl2, _, hwb2⟩
                        rw [h0wnv] at hwl2; injection hwl2 with hwd2; subst hwd2
                        rcases evalListN_2_inv hwvs2 with ⟨_, _, _, _, w2, ae1, rfl, hw2, hae1⟩
                        cases evalN_var_eq hw2 rfl
                        have hae1_eq : ae1 = e1 := by
                          rcases evalN_global_inv hae1 with ⟨_, _, nvs2, nd2, hnvs2, hnl2, _, hnb2⟩
                          have h0nth : lookupProg prog "nth" = some fn_nth := rfl
                          rw [h0nth] at hnl2; injection hnl2 with hnd2; subst hnd2
                          rcases evalListN_2_inv hnvs2 with ⟨_, _, _, _, n1, n2, rfl, hn1, hn2⟩
                          cases evalN_var_eq hn1 rfl; cases evalN_int_eq hn2
                          unfold fn_nth at hnb2; dsimp only at hnb2
                          rcases evalN_matchE_inv hnb2 with ⟨_, _, vn, hvn, hmn⟩; cases evalN_var_eq hvn rfl
                          cases hmn with
                          | conHit _ _ _ _ _ _ _ nvargs _ nheq nhlen hif0 =>
                            rcases vargs_2 nhlen with ⟨x0, r0, rfl⟩
                            injection nheq with _ nargs; injection nargs with _ hr0; injection hr0 with hr1; subst hr1
                            rcases evalN_matchE_inv hif0 with ⟨_, _, vp, hvp, hmp⟩
                            rcases evalN_prim_inv hvp with ⟨_, _, pvs, hpvs, hp⟩
                            rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                            cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2
                            simp [evalPrim, boolVal] at hp; subst hp
                            cases hmp with
                            | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
                            | conMiss _ _ _ _ _ _ _ _ _ hmp2 =>
                              cases hmp2 with
                              | conHit _ _ _ _ _ _ _ _ _ _ _ hrec =>
                                rcases evalN_global_inv hrec with ⟨_, _, rvs, rd, hrvs, hrl, _, hrb⟩
                                rw [h0nth] at hrl; injection hrl with hrd; subst hrd
                                rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1', hr2'⟩
                                cases evalN_var_eq hr1' rfl
                                rcases evalN_prim_inv hr2' with ⟨_, _, svs, hsvs, hsp⟩
                                rcases evalListN_2_inv hsvs with ⟨_, _, _, _, s1', s2', rfl, hs1', hs2'⟩
                                cases evalN_var_eq hs1' rfl; cases evalN_int_eq hs2'
                                simp [evalPrim] at hsp; subst hsp
                                unfold fn_nth at hrb; dsimp only at hrb
                                rcases evalN_matchE_inv hrb with ⟨_, _, vn2, hvn2, hmn2⟩; cases evalN_var_eq hvn2 rfl
                                cases hmn2 with
                                | conHit _ _ _ _ _ _ _ nvargs2 _ nheq2 nhlen2 hif02 =>
                                  rcases vargs_2 nhlen2 with ⟨x1, r1', rfl⟩
                                  injection nheq2 with _ nargs2; injection nargs2 with hx1 _; subst hx1
                                  rcases evalN_matchE_inv hif02 with ⟨_, _, vp2, hvp2, hmp'⟩
                                  rcases evalN_prim_inv hvp2 with ⟨_, _, pvs2, hpvs2, hp2'⟩
                                  rcases evalListN_2_inv hpvs2 with ⟨_, _, _, _, p1', p2', rfl, hp1', hp2''⟩
                                  cases evalN_var_eq hp1' rfl; cases evalN_int_eq hp2''
                                  simp [evalPrim, boolVal] at hp2'; subst hp2'
                                  cases hmp' with
                                  | conHit _ _ _ _ _ _ _ _ _ _ _ hret => cases evalN_var_eq hret rfl; rfl
                                  | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
                                | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [e1, Val.con "Nil" []] rfl)
                              | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
                          | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [ae0, encodeValList [e1]] rfl)
                        subst hae1_eq
                        cases hmb with
                        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                        | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
                          cases hmb2 with
                          | conHit _ _ _ _ _ _ _ bvargs _ bheq bhlen hguard =>
                            rcases vargs_1 bhlen with ⟨bv, rfl⟩; subst bheq
                            have hlt21 : m21 < m := Nat.lt_trans hm21 (Nat.lt_trans hm20 hbase19)
                            rcases eval_whnf_nat_value_defeq hNatD hs hse1 (fun hlt' => hwhnf (Nat.lt_trans hlt' hlt21)) hwb2 with ⟨kb, rfl, hde_e1⟩
                            rcases evalN_matchE_inv hguard with ⟨_, _, _, _, hmg⟩
                            cases hmg with
                            | conHit _ _ _ _ _ _ _ _ _ _ _ hab => cases hab
                            | conMiss _ _ _ _ _ _ _ _ _ hmg2 =>
                              cases hmg2 with
                              | conHit _ _ _ _ _ _ _ gvargs _ _ ghlen hchk =>
                                rw [vargs_0 ghlen] at hchk
                                rcases evalN_matchE_inv hchk with ⟨_, _, vne, hvne, hmc⟩
                                cases hmc with
                                | conHit _ _ _ _ _ _ _ _ _ _ _ hab => cases hab
                                | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
                                  cases hmc2 with
                                  | conHit _ _ _ _ _ _ _ cvargs _ chf chlen hsome =>
                                    rw [vargs_0 chlen] at chf; subst chf; rw [vargs_0 chlen] at hsome
                                    rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs', hr⟩
                                    rcases evalListN_1_inv hsvs' with ⟨_, _, rc, rfl, hrc⟩
                                    rcases evalN_global_inv hrc with ⟨_, _, cvs, cd, hcvs, hcl, _, hcb⟩
                                    have h0nc : lookupProg prog "natop-compute" = some fn_natop_compute := rfl
                                    rw [h0nc] at hcl; injection hcl with hcd; subst hcd
                                    rcases evalListN_3_inv hcvs with ⟨_, _, _, _, _, _, c1', c2', c3', rfl, hc1', hc2', hc3'⟩
                                    cases evalN_var_eq hc1' rfl; cases evalN_var_eq hc2' rfl; cases evalN_var_eq hc3' rfl
                                    injection hr with _ hrargs; injection hrargs with hr'; subst hr'
                                    have hrc_eq : r = declNatopExpected (mnatOpToDecl op) ka kb := by
                                      rw [← declNatopExpected_eq]
                                      exact O_LIT_1_2.O_LIT_2_natop_compute_sound O_END_TO_END.litProg_KCModel op ka kb r (evalN_to_eval hcb)
                                    subst hrc_eq
                                    -- Validated or NatAssume with Ext c ∈ xs (from hvne = False)
                                    have hval_or_ext : DeclConstValidated info ∨
                                        ∃ xs, DeclEnvMode E (Val.con "NatAssume" [xs]) ∧
                                          DeclMember (Val.con "Ext" [declNatopName (mnatOpToDecl op)]) xs := by
                                      rcases evalN_matchE_inv hvne with ⟨_, _, vnv, hvnv, hmnv⟩
                                      rcases evalN_global_inv hvnv with ⟨_, _, nvs, nd, hnvs, hnl, _, hnb⟩
                                      have h0not : lookupProg prog "not" = some fn_not := rfl
                                      rw [h0not] at hnl; injection hnl with hnd; subst hnd
                                      rcases evalListN_1_inv hnvs with ⟨_, _, v1, rfl, hv1⟩; cases evalN_var_eq hv1 rfl
                                      rcases evalN_global_inv hvval with ⟨_, _, vvvs, vvd, hvvvs, hvvl, _, hvvb⟩
                                      have h0cv : lookupProg prog "constant-validated?" = some fn_constant_validated_p := rfl
                                      rw [h0cv] at hvvl; injection hvvl with hvvd; subst hvvd
                                      rcases evalListN_1_inv hvvvs with ⟨_, _, vv1, rfl, hvv1⟩; cases evalN_var_eq hvv1 rfl
                                      unfold fn_not at hnb; dsimp only at hnb
                                      rcases evalN_matchE_inv hnb with ⟨_, _, vn1, hvn1, hmn1⟩; cases evalN_var_eq hvn1 rfl
                                      cases hmn1 with
                                      | conHit _ _ _ _ _ _ _ tv _ tq tl _ =>
                                        rw [vargs_0 tl] at tq; subst tq
                                        exact Or.inl (eval_const_validated_to_decl (evalN_to_eval hvvb))
                                      | conMiss _ _ _ _ _ _ _ _ _ hmn1' =>
                                        cases hmn1' with
                                        | conHit _ _ _ _ _ _ _ _ _ _ _ ht =>
                                          rcases evalN_con_inv ht with ⟨_, _, nvs', hnvs', htr⟩
                                          rw [evalListN_0_inv hnvs'] at htr; subst htr
                                          cases hmnv with
                                          | conHit _ _ _ _ _ _ _ _ _ _ _ hma' =>
                                            rcases evalN_matchE_inv hma' with ⟨_, _, va', hva', hmaa⟩; cases evalN_var_eq hva' rfl
                                            cases hmaa with
                                            | conHit _ _ _ _ _ _ _ xsv _ xsq xsl hnotm =>
                                              rcases vargs_1 xsl with ⟨xs, rfl⟩; subst xsq
                                              -- Unpack hvall = Some xs -> env-mode E = NatAssume xs
                                              have hmode_eq : DeclEnvMode E (Val.con "NatAssume" [xs]) := by
                                                rcases evalN_matchE_inv hvall with ⟨_, _, vm, hvm, hmm⟩
                                                rcases evalN_global_inv hvm with ⟨_, _, mvs, md, hmvs, hml, _, hmb⟩
                                                have h0em : lookupProg prog "env-mode" = some fn_env_mode := rfl
                                                rw [h0em] at hml; injection hml with hmd; subst hmd
                                                rcases evalListN_1_inv hmvs with ⟨_, _, m1', rfl, hm1'⟩; cases evalN_var_eq hm1' rfl
                                                cases hmm with
                                                | conHit _ _ _ _ _ _ _ xv _ xq xl hsm =>
                                                  rcases vargs_1 xl with ⟨xs', rfl⟩; subst xq
                                                  rcases evalN_con_inv hsm with ⟨_, _, svs', hsvs'', hsr'⟩
                                                  rcases evalListN_1_inv hsvs'' with ⟨_, _, s1'', rfl, hs1''⟩
                                                  cases evalN_var_eq hs1'' rfl
                                                  injection hsr' with _ sargs; injection sargs with hxs; subst hxs
                                                  exact eval_env_mode_to_decl (evalN_to_eval hmb)
                                                | conMiss _ _ _ _ _ _ _ _ _ hmm2 =>
                                                  cases hmm2 with
                                                  | default _ _ _ _ _ _ hnn => rcases evalN_con_inv hnn with ⟨_, _, _, _, hcon⟩; simp at hcon
                                              -- Unpack hnotm : not (member? (Ext c) xs) = False -> member? = True
                                              rcases evalN_global_inv hnotm with ⟨_, _, nmvs, nmd, hnmvs, hnml, _, hnmb⟩
                                              rw [h0not] at hnml; injection hnml with hnmd; subst hnmd
                                              rcases evalListN_1_inv hnmvs with ⟨_, _, vm', rfl, hvm'⟩
                                              have hvm'_t : vm' = Val.con "True" [] := by
                                                unfold fn_not at hnmb; dsimp only at hnmb
                                                rcases evalN_matchE_inv hnmb with ⟨_, _, vm1, hvm1, hmm1⟩; cases evalN_var_eq hvm1 rfl
                                                cases hmm1 with
                                                | conHit _ _ _ _ _ _ _ tv _ tq tl _ => rw [vargs_0 tl] at tq; exact tq
                                                | conMiss _ _ _ _ _ _ _ _ _ hmm1' =>
                                                  cases hmm1' with
                                                  | conHit _ _ _ _ _ _ _ _ _ _ _ ht' => rcases evalN_con_inv ht' with ⟨_, _, _, _, hcon⟩; simp at hcon
                                                  | conMiss _ _ _ _ _ _ _ _ _ hmm1'' => cases hmm1''
                                              subst hvm'_t
                                              rcases evalN_global_inv hvm' with ⟨_, _, mbvs, mbd, hmbvs, hmbl, _, hmbb⟩
                                              have h0mb : lookupProg prog "member?" = some fn_member_p := rfl
                                              rw [h0mb] at hmbl; injection hmbl with hmbd; subst hmbd
                                              rcases evalListN_2_inv hmbvs with ⟨_, _, _, _, mb1, mb2, rfl, hmb1, hmb2⟩
                                              cases evalN_var_eq hmb2 rfl
                                              rcases evalN_con_inv hmb1 with ⟨_, _, exvs, hexvs, hexr⟩
                                              rcases evalListN_1_inv hexvs with ⟨_, _, ex1, rfl, hex1⟩
                                              cases evalN_var_eq hex1 rfl; subst hexr
                                              exact Or.inr ⟨xs, hmode_eq, eval_member_to_decl (evalN_to_eval hmbb)⟩
                                            | conMiss _ _ _ _ _ _ _ _ _ hmaa2 =>
                                              cases hmaa2 with
                                              | conHit _ _ _ _ _ _ _ _ _ _ _ ht' => rcases evalN_con_inv ht' with ⟨_, _, _, _, hcon⟩; simp at hcon
                                              | conMiss _ _ _ _ _ _ _ _ _ hmaa3 => cases hmaa3
                                          | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
                                        | conMiss _ _ _ _ _ _ _ _ _ hmn1'' => cases hmn1''
                                    exact DeclDefEq.c_trans
                                      (DeclDefEq.c_app (DeclDefEq.c_app DeclDefEq.c_refl hde_e0) hde_e1)
                                      (DeclDefEq.c_red (DeclReduces.r_natop
                                        (eval_env_lookup_some_to_decl (evalN_to_eval helb))
                                        hNatD hBoolD hTypedD hval_or_ext))
                                  | conMiss _ _ _ _ _ _ _ _ _ hmc3 => cases hmc3
                              | conMiss _ _ _ _ _ _ _ _ _ hmg3 => cases hmg3
                          | conMiss _ _ _ _ _ _ _ _ _ hmb3 => cases hmb3
                      | conMiss _ _ _ _ _ _ _ _ _ hma3 => cases hma3
                  | conMiss _ _ _ _ _ _ _ _ _ hmifn2 =>
                    cases hmifn2 with
                    | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                    | conMiss _ _ _ _ _ _ _ _ _ hmifn3 => cases hmifn3
                | conMiss _ _ _ _ _ _ _ _ _ hmel3 => cases hmel3
            | conMiss _ _ _ _ _ _ _ _ _ hmop2 =>
              cases hmop2 with
              | conHit m8 _ _ _ _ _ _ _ _ _ _ hba =>
                -- Case 3: ByteArray.size / ByteArray.getAsNat! via byte-array-op-step
                rcases evalN_global_inv hba with ⟨m9, hm9, bvs, bd, hbvs, hbl, _, hbb⟩
                have h0ba : lookupProg prog "byte-array-op-step" = some fn_byte_array_op_step := rfl
                rw [h0ba] at hbl; injection hbl with hbd; subst hbd
                rcases evalListN_4_inv hbvs with ⟨_, _, _, _, _, _, _, _, s1, c1, ls1, args, rfl, hs1, hc1, hls1, hargs⟩
                cases evalN_var_eq hs1 rfl; cases evalN_var_eq hc1 rfl; cases evalN_var_eq hls1 rfl
                rcases evalN_global_inv hargs with ⟨_, _, avs, ad, havs, hal, _, hab⟩
                have h0aa : lookupProg prog "app-args" = some fn_app_args := rfl
                rw [h0aa] at hal; injection hal with had; subst had
                rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
                rcases eval_app_head_args_decomp (evalN_to_eval hhb) (evalN_to_eval hab) with ⟨argsL, rfl, he_eq⟩
                have hlt9 : m9 < m := Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self m8)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self m6)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4)
                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hbase2)))))))))
                unfold fn_byte_array_op_step at hbb; dsimp only at hbb
                rcases evalN_letE_inv hbb with ⟨m10, hm10, env0, henv0, hcond1⟩
                have henv_eq : env0 = E := by
                  rcases evalN_global_inv henv0 with ⟨_, _, sevs, sed, hsevs, hsel, _, hseb⟩
                  have h0se : lookupProg prog "scope-env" = some fn_scope_env := rfl
                  rw [h0se] at hsel; injection hsel with hsed; subst hsed
                  rcases evalListN_1_inv hsevs with ⟨_, _, s1', rfl, hs1'⟩; cases evalN_var_eq hs1' rfl
                  unfold fn_scope_env at hseb; dsimp only at hseb
                  rcases evalN_matchE_inv hseb with ⟨_, _, sv, hsv, hms⟩; cases evalN_var_eq hsv rfl
                  cases hms with
                  | conHit _ _ _ _ _ _ _ svargs _ sheq shlen hret =>
                    rcases vargs_3 shlen with ⟨e0, d0, c0, rfl⟩
                    injection sheq with _ shargs; injection shargs with he0 _; subst he0
                    cases evalN_var_eq hret rfl; rfl
                  | conMiss _ _ _ _ _ _ _ _ hmiss _ =>
                    exact absurd rfl (hmiss [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]] rfl)
                rcases henv_eq.symm with rfl
                rcases evalN_matchE_inv hcond1 with ⟨m11, hm11, vc1, hvc1, hmcond1⟩
                cases hmcond1 with
                | conHit m12 _ _ _ _ _ _ tvargs _ theq thlen hel1 =>
                  -- ByteArray.size
                  rw [vargs_0 thlen] at theq; subst theq; rw [vargs_0 thlen] at hel1
                  rcases evalN_and_true_inv hvc1 with ⟨_, _, _, _, hc_e, hvc1b⟩
                  rcases evalN_and_true_inv hvc1b with ⟨_, _, _, _, hls_e, hvc1c⟩
                  rcases evalN_and_true_inv hvc1c with ⟨_, _, _, _, hlen_e, hba_e⟩
                  have hc_eq : c = declNameByteArraySize := by
                    rcases eval_equal_true_inv (evalN_to_eval hc_e) with ⟨u1, u2, hu1, hu2, hueq⟩
                    cases eval_var_eq hu1 rfl
                    rw [eval_nm2_val (a := [66, 121, 116, 101, 65, 114, 114, 97, 121]) (b := [115, 105, 122, 101]) hu2] at hueq
                    exact hueq
                  subst hc_eq
                  have hls_eq : ls = Val.con "Nil" [] := by
                    rcases eval_equal_true_inv (evalN_to_eval hls_e) with ⟨u1, u2, hu1, hu2, hueq⟩
                    cases eval_var_eq hu1 rfl
                    rcases eval_con_inv hu2 with ⟨nvs, hnvs, hnr⟩; rw [evalList_0_inv hnvs] at hnr; subst hnr; exact hueq
                  subst hls_eq
                  have hargs1 : ∃ e0, argsL = [e0] := by
                    rcases eval_int_eq_true_inv (evalN_to_eval hlen_e) with ⟨nv, hnv1, hnv2⟩
                    have h1 := eval_int_eq hnv2; injection h1 with h1'; subst h1'
                    rcases eval_global_inv hnv1 with ⟨lvs, ld, hlvs, hll, _, hlb⟩
                    have h0len : lookupProg prog "length" = some fn_length := rfl
                    rw [h0len] at hll; injection hll with hld; subst hld
                    rcases evalList_1_inv hlvs with ⟨l1, rfl, hl1⟩; cases eval_var_eq hl1 rfl
                    rcases eval_length_to_decl hlb with ⟨al', hal', hlen'⟩
                    have hEq := encodeValList_inj hal'.symm; subst hEq
                    injection hlen' with hlen''
                    have hl1' : al'.length = 1 := (Int.ofNat.inj hlen'').symm
                    match al', hl1' with | [e0], _ => exact ⟨e0, rfl⟩
                  rcases hargs1 with ⟨e0, rfl⟩
                  simp only [applyArgs] at he_eq; subst he_eq
                  have hse0 : SafeVal e0 := safeVal_con_mem he (List.Mem.tail _ (List.Mem.head _))
                  have hBaD : DeclByteArrayShapeOk E := by
                    rcases evalN_global_inv hba_e with ⟨_, _, bvs', bd', hbvs', hbl', _, hbb'⟩
                    have h0bs : lookupProg prog "byte-array-shape?" = some fn_byte_array_shape_p := rfl
                    rw [h0bs] at hbl'; injection hbl' with hbd'; subst hbd'
                    rcases evalListN_1_inv hbvs' with ⟨_, _, b1', rfl, hb1'⟩; cases evalN_var_eq hb1' rfl
                    exact eval_byte_array_shape_to_decl (evalN_to_eval hbb')
                  rcases evalN_matchE_inv hel1 with ⟨m13, hm13, vel, hvel, hmel⟩
                  rcases evalN_global_inv hvel with ⟨_, _, elvs, eld, helvs, hell, _, helb⟩
                  have h0el : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
                  rw [h0el] at hell; injection hell with held; subst held
                  rcases evalListN_2_inv helvs with ⟨_, _, _, _, el1, el2, rfl, hel1', hel2'⟩
                  cases evalN_var_eq hel1' rfl; cases evalN_var_eq hel2' rfl
                  cases hmel with
                  | conHit m14 _ _ _ _ _ _ ivargs _ iheq ihlen hif1 =>
                    rcases vargs_1 ihlen with ⟨info, rfl⟩; subst iheq
                    rcases evalN_matchE_inv hif1 with ⟨m15, hm15, vif1, hvif1, hmif1⟩
                    cases hmif1 with
                    | conHit m16 _ _ _ _ _ _ tvargs1 _ theq1 thlen1 hw1 =>
                      rw [vargs_0 thlen1] at theq1; subst theq1; rw [vargs_0 thlen1] at hw1
                      rcases evalN_and_true_inv hvif1 with ⟨_, _, _, _, hcv_e, htc_e⟩
                      have hValD : DeclConstValidated info := by
                        rcases evalN_global_inv hcv_e with ⟨_, _, cvvs, cvd, hcvvs, hcvl, _, hcvb⟩
                        have h0cv : lookupProg prog "constant-validated?" = some fn_constant_validated_p := rfl
                        rw [h0cv] at hcvl; injection hcvl with hcvd; subst hcvd
                        rcases evalListN_1_inv hcvvs with ⟨_, _, cv1, rfl, hcv1⟩; cases evalN_var_eq hcv1 rfl
                        exact eval_const_validated_to_decl (evalN_to_eval hcvb)
                      have hTypedD : DeclTypedConstIn E declNameByteArraySize
                          (Val.con "Pi" [declByteArrayTypeVal, declNatTypeVal]) true := by
                        rcases evalN_global_inv htc_e with ⟨_, _, tvs, td, htvs, htl, _, htb⟩
                        have h0tc : lookupProg prog "typed-constant?" = some fn_typed_constant_p := rfl
                        rw [h0tc] at htl; injection htl with htd; subst htd
                        rcases evalListN_4_inv htvs with ⟨_, _, _, _, _, _, _, _, t1, t2, t3, t4, rfl, ht1, ht2, ht3, ht4⟩
                        cases evalN_var_eq ht1 rfl; cases evalN_var_eq ht2 rfl
                        rcases evalN_con_inv ht4 with ⟨_, _, nvs', hnvs', hr'⟩; rw [evalListN_0_inv hnvs'] at hr'; subst hr'
                        rcases evalN_con_inv ht3 with ⟨_, _, pvs, hpvs, hpr⟩
                        rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                        rcases evalN_global_inv hp1 with ⟨_, _, btvs, btd, hbtvs, hbtl, _, hbtb⟩
                        have h0bt : lookupProg prog "byte-array-type" = some fn_byte_array_type := rfl
                        rw [h0bt] at hbtl; injection hbtl with hbtd; subst hbtd
                        rw [evalListN_0_inv hbtvs] at hbtb; rw [eval_byte_array_type_val (evalN_to_eval hbtb)] at hpr
                        rcases evalN_global_inv hp2 with ⟨_, _, ntvs, ntd, hntvs, hntl, _, hntb⟩
                        have h0nt : lookupProg prog "nat-type" = some fn_nat_type := rfl
                        rw [h0nt] at hntl; injection hntl with hntd; subst hntd
                        rw [evalListN_0_inv hntvs] at hntb; rw [eval_nat_type_val (evalN_to_eval hntb)] at hpr; subst hpr
                        exact typedConstIn_to_decl (O_LIT_1_2.eval_typed_constant_true_inv O_END_TO_END.litProg_KCModel (evalN_to_eval htb))
                      rcases evalN_matchE_inv hw1 with ⟨m17, hm17, vw0, hvw0, hmw1⟩
                      rcases evalN_global_inv hvw0 with ⟨m18, hm18, wvs0, wd0, hwvs0, hwl0, _, hwb0⟩
                      have h0w : lookupProg prog "whnf" = some fn_whnf := rfl
                      rw [h0w] at hwl0; injection hwl0 with hwd0; subst hwd0
                      rcases evalListN_2_inv hwvs0 with ⟨_, _, _, _, w0a, ae0, rfl, hw0a, hae0⟩
                      cases evalN_var_eq hw0a rfl
                      have hae0_eq : ae0 = e0 := by
                        rcases evalN_global_inv hae0 with ⟨_, _, nvs1, nd1, hnvs1, hnl1, _, hnb1⟩
                        have h0nth : lookupProg prog "nth" = some fn_nth := rfl
                        rw [h0nth] at hnl1; injection hnl1 with hnd1; subst hnd1
                        rcases evalListN_2_inv hnvs1 with ⟨_, _, _, _, n1, n2, rfl, hn1, hn2⟩
                        cases evalN_var_eq hn1 rfl; cases evalN_int_eq hn2
                        unfold fn_nth at hnb1; dsimp only at hnb1
                        rcases evalN_matchE_inv hnb1 with ⟨_, _, vn, hvn, hmn⟩; cases evalN_var_eq hvn rfl
                        cases hmn with
                        | conHit _ _ _ _ _ _ _ nvargs _ nheq nhlen hif0 =>
                          rcases vargs_2 nhlen with ⟨x0, r0, rfl⟩
                          injection nheq with _ nargs; injection nargs with hx0 _; subst hx0
                          rcases evalN_matchE_inv hif0 with ⟨_, _, vp, hvp, hmp⟩
                          rcases evalN_prim_inv hvp with ⟨_, _, pvs, hpvs, hp⟩
                          rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                          cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2
                          simp [evalPrim, boolVal] at hp; subst hp
                          cases hmp with
                          | conHit _ _ _ _ _ _ _ _ _ _ _ hret => cases evalN_var_eq hret rfl; rfl
                          | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
                        | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [e0, Val.con "Nil" []] rfl)
                      subst hae0_eq
                      cases hmw1 with
                      | conHit _ _ _ _ _ _ _ bvargs _ bheq bhlen hsome =>
                        rcases vargs_1 bhlen with ⟨bs, rfl⟩; subst bheq
                        have hlt18 : m18 < m := Nat.lt_trans hm18 (Nat.lt_trans hm17 (Nat.lt_trans (Nat.lt_succ_self m16)
                          (Nat.lt_trans hm15 (Nat.lt_trans (Nat.lt_succ_self m14) (Nat.lt_trans hm13
                            (Nat.lt_trans (Nat.lt_succ_self m12) (Nat.lt_trans hm11 (Nat.lt_trans hm10 hlt9))))))))
                        have hde_e0 := hwhnf hlt18 hs hse0 hwb0
                        rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs', hr⟩
                        rcases evalListN_1_inv hsvs' with ⟨_, _, nl, rfl, hnl⟩
                        rcases evalN_con_inv hnl with ⟨_, _, nlvs, hnlvs, hnlr⟩
                        rcases evalListN_1_inv hnlvs with ⟨_, _, lv, rfl, hlv⟩
                        rcases evalN_global_inv hlv with ⟨_, _, lvs, ld, hlvs, hll, _, hlb⟩
                        have h0len : lookupProg prog "length" = some fn_length := rfl
                        rw [h0len] at hll; injection hll with hld; subst hld
                        rcases evalListN_1_inv hlvs with ⟨_, _, l1, rfl, hl1⟩; cases evalN_var_eq hl1 rfl
                        rcases eval_length_to_decl (evalN_to_eval hlb) with ⟨bsL, rfl, rfl⟩
                        subst hnlr; injection hr with _ hrargs; injection hrargs with hr'; subst hr'
                        exact DeclDefEq.c_trans
                          (DeclDefEq.c_app DeclDefEq.c_refl hde_e0)
                          (DeclDefEq.c_red (DeclReduces.r_bytearray_size
                            (eval_env_lookup_some_to_decl (evalN_to_eval helb)) hBaD hTypedD hValD))
                      | conMiss _ _ _ _ _ _ _ _ _ hmw1' =>
                        cases hmw1' with | default _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                    | conMiss _ _ _ _ _ _ _ _ _ hmif1' =>
                      cases hmif1' with
                      | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                      | conMiss _ _ _ _ _ _ _ _ _ hmif1'' => cases hmif1''
                  | conMiss _ _ _ _ _ _ _ _ _ hmel' =>
                    cases hmel' with
                    | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                    | conMiss _ _ _ _ _ _ _ _ _ hmel'' => cases hmel''
                | conMiss _ _ _ _ _ _ _ _ _ hmcond1' =>
                  cases hmcond1' with
                  | conHit m12 _ _ _ _ _ _ _ _ _ _ hcond2 =>
                    rcases evalN_matchE_inv hcond2 with ⟨m13, hm13, vc2, hvc2, hmcond2⟩
                    cases hmcond2 with
                    | conHit m14 _ _ _ _ _ _ tvargs _ theq thlen hel2 =>
                      -- ByteArray.getAsNat!
                      rw [vargs_0 thlen] at theq; subst theq; rw [vargs_0 thlen] at hel2
                      rcases evalN_and_true_inv hvc2 with ⟨_, _, _, _, hc_e, hvc2b⟩
                      rcases evalN_and_true_inv hvc2b with ⟨_, _, _, _, hls_e, hvc2c⟩
                      rcases evalN_and_true_inv hvc2c with ⟨_, _, _, _, hlen_e, hba_e⟩
                      have hc_eq : c = declNameByteArrayGetAsNat := by
                        rcases eval_equal_true_inv (evalN_to_eval hc_e) with ⟨u1, u2, hu1, hu2, hueq⟩
                        cases eval_var_eq hu1 rfl
                        rw [eval_nm2_val (a := [66, 121, 116, 101, 65, 114, 114, 97, 121])
                          (b := [103, 101, 116, 65, 115, 78, 97, 116, 33]) hu2] at hueq
                        exact hueq
                      subst hc_eq
                      have hls_eq : ls = Val.con "Nil" [] := by
                        rcases eval_equal_true_inv (evalN_to_eval hls_e) with ⟨u1, u2, hu1, hu2, hueq⟩
                        cases eval_var_eq hu1 rfl
                        rcases eval_con_inv hu2 with ⟨nvs, hnvs, hnr⟩; rw [evalList_0_inv hnvs] at hnr; subst hnr; exact hueq
                      subst hls_eq
                      have hargs2 : ∃ e0 e1, argsL = [e0, e1] := by
                        rcases eval_int_eq_true_inv (evalN_to_eval hlen_e) with ⟨nv, hnv1, hnv2⟩
                        have h2 := eval_int_eq hnv2; injection h2 with h2'; subst h2'
                        rcases eval_global_inv hnv1 with ⟨lvs, ld, hlvs, hll, _, hlb⟩
                        have h0len : lookupProg prog "length" = some fn_length := rfl
                        rw [h0len] at hll; injection hll with hld; subst hld
                        rcases evalList_1_inv hlvs with ⟨l1, rfl, hl1⟩; cases eval_var_eq hl1 rfl
                        rcases eval_length_to_decl hlb with ⟨al', hal', hlen'⟩
                        have hEq := encodeValList_inj hal'.symm; subst hEq
                        injection hlen' with hlen''
                        have hl2' : al'.length = 2 := (Int.ofNat.inj hlen'').symm
                        match al', hl2' with | [e0, e1], _ => exact ⟨e0, e1, rfl⟩
                      rcases hargs2 with ⟨e0, e1, rfl⟩
                      simp only [applyArgs] at he_eq; subst he_eq
                      have hse0 : SafeVal e0 := safeVal_con_mem (safeVal_con_mem he (List.Mem.head _)) (List.Mem.tail _ (List.Mem.head _))
                      have hse1 : SafeVal e1 := safeVal_con_mem he (List.Mem.tail _ (List.Mem.head _))
                      have hBaD : DeclByteArrayShapeOk E := by
                        rcases evalN_global_inv hba_e with ⟨_, _, bvs', bd', hbvs', hbl', _, hbb'⟩
                        have h0bs : lookupProg prog "byte-array-shape?" = some fn_byte_array_shape_p := rfl
                        rw [h0bs] at hbl'; injection hbl' with hbd'; subst hbd'
                        rcases evalListN_1_inv hbvs' with ⟨_, _, b1', rfl, hb1'⟩; cases evalN_var_eq hb1' rfl
                        exact eval_byte_array_shape_to_decl (evalN_to_eval hbb')
                      rcases evalN_matchE_inv hel2 with ⟨m15, hm15, vel, hvel, hmel⟩
                      rcases evalN_global_inv hvel with ⟨_, _, elvs, eld, helvs, hell, _, helb⟩
                      have h0el : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
                      rw [h0el] at hell; injection hell with held; subst held
                      rcases evalListN_2_inv helvs with ⟨_, _, _, _, el1, el2, rfl, hel1', hel2'⟩
                      cases evalN_var_eq hel1' rfl; cases evalN_var_eq hel2' rfl
                      cases hmel with
                      | conHit m16 _ _ _ _ _ _ ivargs _ iheq ihlen helu =>
                        rcases vargs_1 ihlen with ⟨info, rfl⟩; subst iheq
                        rcases evalN_matchE_inv helu with ⟨m17, hm17, velu, hvelu, hmelu⟩
                        rcases evalN_global_inv hvelu with ⟨_, _, ulvs, uld, hulvs, hull, _, hulb⟩
                        rw [h0el] at hull; injection hull with huld; subst huld
                        rcases evalListN_2_inv hulvs with ⟨_, _, _, _, ul1, ul2, rfl, hul1', hul2'⟩
                        cases evalN_var_eq hul1' rfl
                        have hul2_eq : ul2 = declNameUInt8OfNat :=
                          eval_nm2_val (a := [85, 73, 110, 116, 56]) (b := [111, 102, 78, 97, 116]) (evalN_to_eval hul2')
                        subst hul2_eq
                        cases hmelu with
                        | conHit m18 _ _ _ _ _ _ uvargs _ uheq uhlen hif2 =>
                          rcases vargs_1 uhlen with ⟨uinfo, rfl⟩; subst uheq
                          rcases evalN_matchE_inv hif2 with ⟨m19, hm19, vif2, hvif2, hmif2⟩
                          cases hmif2 with
                          | conHit m20 _ _ _ _ _ _ tvargs2 _ theq2 thlen2 hw2 =>
                            rw [vargs_0 thlen2] at theq2; subst theq2; rw [vargs_0 thlen2] at hw2
                            rcases evalN_and_true_inv hvif2 with ⟨_, _, _, _, hcv_e, hvif2b⟩
                            rcases evalN_and_true_inv hvif2b with ⟨_, _, _, _, hucv_e, htc_e⟩
                            have hValD : DeclConstValidated info := by
                              rcases evalN_global_inv hcv_e with ⟨_, _, cvvs, cvd, hcvvs, hcvl, _, hcvb⟩
                              have h0cv : lookupProg prog "constant-validated?" = some fn_constant_validated_p := rfl
                              rw [h0cv] at hcvl; injection hcvl with hcvd; subst hcvd
                              rcases evalListN_1_inv hcvvs with ⟨_, _, cv1, rfl, hcv1⟩; cases evalN_var_eq hcv1 rfl
                              exact eval_const_validated_to_decl (evalN_to_eval hcvb)
                            have hUValD : DeclConstValidated uinfo := by
                              rcases evalN_global_inv hucv_e with ⟨_, _, cvvs, cvd, hcvvs, hcvl, _, hcvb⟩
                              have h0cv : lookupProg prog "constant-validated?" = some fn_constant_validated_p := rfl
                              rw [h0cv] at hcvl; injection hcvl with hcvd; subst hcvd
                              rcases evalListN_1_inv hcvvs with ⟨_, _, cv1, rfl, hcv1⟩; cases evalN_var_eq hcv1 rfl
                              exact eval_const_validated_to_decl (evalN_to_eval hcvb)
                            have hTypedD : DeclTypedConstIn E declNameByteArrayGetAsNat
                                (Val.con "Pi" [declByteArrayTypeVal, Val.con "Pi" [declNatTypeVal, declNatTypeVal]]) true := by
                              rcases evalN_global_inv htc_e with ⟨_, _, tvs, td, htvs, htl, _, htb⟩
                              have h0tc : lookupProg prog "typed-constant?" = some fn_typed_constant_p := rfl
                              rw [h0tc] at htl; injection htl with htd; subst htd
                              rcases evalListN_4_inv htvs with ⟨_, _, _, _, _, _, _, _, t1, t2, t3, t4, rfl, ht1, ht2, ht3, ht4⟩
                              cases evalN_var_eq ht1 rfl; cases evalN_var_eq ht2 rfl
                              rcases evalN_con_inv ht4 with ⟨_, _, nvs', hnvs', hr'⟩; rw [evalListN_0_inv hnvs'] at hr'; subst hr'
                              rcases evalN_con_inv ht3 with ⟨_, _, pvs, hpvs, hpr⟩
                              rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                              rcases evalN_global_inv hp1 with ⟨_, _, btvs, btd, hbtvs, hbtl, _, hbtb⟩
                              have h0bt : lookupProg prog "byte-array-type" = some fn_byte_array_type := rfl
                              rw [h0bt] at hbtl; injection hbtl with hbtd; subst hbtd
                              rw [evalListN_0_inv hbtvs] at hbtb; rw [eval_byte_array_type_val (evalN_to_eval hbtb)] at hpr
                              rcases evalN_con_inv hp2 with ⟨_, _, p2vs, hp2vs, hp2r⟩
                              rcases evalListN_2_inv hp2vs with ⟨_, _, _, _, p2a, p2b, rfl, hp2a, hp2b⟩
                              have h0nt : lookupProg prog "nat-type" = some fn_nat_type := rfl
                              rcases evalN_global_inv hp2a with ⟨_, _, ntvs1, ntd1, hntvs1, hntl1, _, hntb1⟩
                              rw [h0nt] at hntl1; injection hntl1 with hntd1; subst hntd1
                              rw [evalListN_0_inv hntvs1] at hntb1; rw [eval_nat_type_val (evalN_to_eval hntb1)] at hp2r
                              rcases evalN_global_inv hp2b with ⟨_, _, ntvs2, ntd2, hntvs2, hntl2, _, hntb2⟩
                              rw [h0nt] at hntl2; injection hntl2 with hntd2; subst hntd2
                              rw [evalListN_0_inv hntvs2] at hntb2; rw [eval_nat_type_val (evalN_to_eval hntb2)] at hp2r
                              subst hp2r; subst hpr
                              exact typedConstIn_to_decl (O_LIT_1_2.eval_typed_constant_true_inv O_END_TO_END.litProg_KCModel (evalN_to_eval htb))
                            have hbase20 : m20 < m := Nat.lt_trans (Nat.lt_succ_self m20) (Nat.lt_trans hm19
                              (Nat.lt_trans (Nat.lt_succ_self m18) (Nat.lt_trans hm17 (Nat.lt_trans (Nat.lt_succ_self m16)
                                (Nat.lt_trans hm15 (Nat.lt_trans (Nat.lt_succ_self m14) (Nat.lt_trans hm13
                                  (Nat.lt_trans (Nat.lt_succ_self m12) (Nat.lt_trans (Nat.lt_succ_self _)
                                    (Nat.lt_trans hm11 (Nat.lt_trans hm10 hlt9)))))))))))
                            rcases evalN_matchE_inv hw2 with ⟨m21, hm21, vw0, hvw0, hmw2⟩
                            rcases evalN_global_inv hvw0 with ⟨m22, hm22, wvs0, wd0, hwvs0, hwl0, _, hwb0⟩
                            have h0w : lookupProg prog "whnf" = some fn_whnf := rfl
                            rw [h0w] at hwl0; injection hwl0 with hwd0; subst hwd0
                            rcases evalListN_2_inv hwvs0 with ⟨_, _, _, _, w0a, ae0, rfl, hw0a, hae0⟩
                            cases evalN_var_eq hw0a rfl
                            have hae0_eq : ae0 = e0 := by
                              rcases evalN_global_inv hae0 with ⟨_, _, nvs1, nd1, hnvs1, hnl1, _, hnb1⟩
                              have h0nth : lookupProg prog "nth" = some fn_nth := rfl
                              rw [h0nth] at hnl1; injection hnl1 with hnd1; subst hnd1
                              rcases evalListN_2_inv hnvs1 with ⟨_, _, _, _, n1, n2, rfl, hn1, hn2⟩
                              cases evalN_var_eq hn1 rfl; cases evalN_int_eq hn2
                              unfold fn_nth at hnb1; dsimp only at hnb1
                              rcases evalN_matchE_inv hnb1 with ⟨_, _, vn, hvn, hmn⟩; cases evalN_var_eq hvn rfl
                              cases hmn with
                              | conHit _ _ _ _ _ _ _ nvargs _ nheq nhlen hif0 =>
                                rcases vargs_2 nhlen with ⟨x0, r0, rfl⟩
                                injection nheq with _ nargs; injection nargs with hx0 _; subst hx0
                                rcases evalN_matchE_inv hif0 with ⟨_, _, vp, hvp, hmp⟩
                                rcases evalN_prim_inv hvp with ⟨_, _, pvs, hpvs, hp⟩
                                rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                                cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2
                                simp [evalPrim, boolVal] at hp; subst hp
                                cases hmp with
                                | conHit _ _ _ _ _ _ _ _ _ _ _ hret => cases evalN_var_eq hret rfl; rfl
                                | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
                              | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [e0, encodeValList [e1]] rfl)
                            subst hae0_eq
                            cases hmw2 with
                            | conHit m23 _ _ _ _ _ _ bvargs _ bheq bhlen hwnv2 =>
                              rcases vargs_1 bhlen with ⟨bs, rfl⟩; subst bheq
                              have hlt22 : m22 < m := Nat.lt_trans hm22 (Nat.lt_trans hm21 hbase20)
                              have hde_e0 := hwhnf hlt22 hs hse0 hwb0
                              have hsw0 : SafeVal (Val.con "ByteArrayLit" [bs]) :=
                                evalN_safe_global h0w rfl rfl (fun u hu => by
                                  cases hu with | head => exact hs | tail _ hu' => cases hu' with | head => exact hse0 | tail _ h0 => cases h0) hwb0
                              rcases nonNegIntList_to_list (safeVal_byteArrayLit_inv hsw0) with ⟨ks, rfl⟩
                              have hbase23 : m23 < m := Nat.lt_trans (Nat.lt_succ_self m23) (Nat.lt_trans hm21 hbase20)
                              rcases evalN_matchE_inv hwnv2 with ⟨m24, hm24, vi, hvi, hmi⟩
                              rcases evalN_global_inv hvi with ⟨m25, hm25, wvs1, wd1, hwvs1, hwl1, _, hwb1⟩
                              have h0wnv : lookupProg prog "whnf-nat-value" = some fn_whnf_nat_value := rfl
                              rw [h0wnv] at hwl1; injection hwl1 with hwd1; subst hwd1
                              rcases evalListN_2_inv hwvs1 with ⟨_, _, _, _, w1a, ae1, rfl, hw1a, hae1⟩
                              cases evalN_var_eq hw1a rfl
                              have hae1_eq : ae1 = e1 := by
                                rcases evalN_global_inv hae1 with ⟨_, _, nvs2, nd2, hnvs2, hnl2, _, hnb2⟩
                                have h0nth : lookupProg prog "nth" = some fn_nth := rfl
                                rw [h0nth] at hnl2; injection hnl2 with hnd2; subst hnd2
                                rcases evalListN_2_inv hnvs2 with ⟨_, _, _, _, n1, n2, rfl, hn1, hn2⟩
                                cases evalN_var_eq hn1 rfl; cases evalN_int_eq hn2
                                unfold fn_nth at hnb2; dsimp only at hnb2
                                rcases evalN_matchE_inv hnb2 with ⟨_, _, vn, hvn, hmn⟩; cases evalN_var_eq hvn rfl
                                cases hmn with
                                | conHit _ _ _ _ _ _ _ nvargs _ nheq nhlen hif0 =>
                                  rcases vargs_2 nhlen with ⟨x0, r0, rfl⟩
                                  injection nheq with _ nargs; injection nargs with _ hr0; injection hr0 with hr1; subst hr1
                                  rcases evalN_matchE_inv hif0 with ⟨_, _, vp, hvp, hmp⟩
                                  rcases evalN_prim_inv hvp with ⟨_, _, pvs, hpvs, hp⟩
                                  rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                                  cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2
                                  simp [evalPrim, boolVal] at hp; subst hp
                                  cases hmp with
                                  | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp at heqf
                                  | conMiss _ _ _ _ _ _ _ _ _ hmp2 =>
                                    cases hmp2 with
                                    | conHit _ _ _ _ _ _ _ _ _ _ _ hrec =>
                                      rcases evalN_global_inv hrec with ⟨_, _, rvs, rd, hrvs, hrl, _, hrb⟩
                                      rw [h0nth] at hrl; injection hrl with hrd; subst hrd
                                      rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1', hr2'⟩
                                      cases evalN_var_eq hr1' rfl
                                      rcases evalN_prim_inv hr2' with ⟨_, _, svs, hsvs, hsp⟩
                                      rcases evalListN_2_inv hsvs with ⟨_, _, _, _, s1', s2', rfl, hs1', hs2'⟩
                                      cases evalN_var_eq hs1' rfl; cases evalN_int_eq hs2'
                                      simp [evalPrim] at hsp; subst hsp
                                      unfold fn_nth at hrb; dsimp only at hrb
                                      rcases evalN_matchE_inv hrb with ⟨_, _, vn2, hvn2, hmn2⟩; cases evalN_var_eq hvn2 rfl
                                      cases hmn2 with
                                      | conHit _ _ _ _ _ _ _ nvargs2 _ nheq2 nhlen2 hif02 =>
                                        rcases vargs_2 nhlen2 with ⟨x1, r1', rfl⟩
                                        injection nheq2 with _ nargs2; injection nargs2 with hx1 _; subst hx1
                                        rcases evalN_matchE_inv hif02 with ⟨_, _, vp2, hvp2, hmp'⟩
                                        rcases evalN_prim_inv hvp2 with ⟨_, _, pvs2, hpvs2, hp2'⟩
                                        rcases evalListN_2_inv hpvs2 with ⟨_, _, _, _, p1', p2', rfl, hp1', hp2''⟩
                                        cases evalN_var_eq hp1' rfl; cases evalN_int_eq hp2''
                                        simp [evalPrim, boolVal] at hp2'; subst hp2'
                                        cases hmp' with
                                        | conHit _ _ _ _ _ _ _ _ _ _ _ hret => cases evalN_var_eq hret rfl; rfl
                                        | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
                                      | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [e1, Val.con "Nil" []] rfl)
                                    | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
                                | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [ae0, encodeValList [e1]] rfl)
                              subst hae1_eq
                              cases hmi with
                              | conHit _ _ _ _ _ _ _ ivargs' _ iheq' ihlen' hsome =>
                                rcases vargs_1 ihlen' with ⟨idxv, rfl⟩; subst iheq'
                                have hlt25 : m25 < m := Nat.lt_trans hm25 (Nat.lt_trans hm24 hbase23)
                                rcases eval_whnf_nat_value_defeq hBaD.1 hs hse1 (fun hlt' => hwhnf (Nat.lt_trans hlt' hlt25)) hwb1 with ⟨idx, rfl, hde_e1⟩
                                rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs', hr⟩
                                rcases evalListN_1_inv hsvs' with ⟨_, _, nl, rfl, hnl⟩
                                rcases evalN_con_inv hnl with ⟨_, _, nlvs, hnlvs, hnlr⟩
                                rcases evalListN_1_inv hnlvs with ⟨_, _, nbv, rfl, hnbv⟩
                                rcases evalN_global_inv hnbv with ⟨_, _, nbvs, nbd, hnbvs, hnbl, _, hnbb⟩
                                have h0nb : lookupProg prog "nth-byte" = some fn_nth_byte := rfl
                                rw [h0nb] at hnbl; injection hnbl with hnbd; subst hnbd
                                rcases evalListN_2_inv hnbvs with ⟨_, _, _, _, nb1, nb2, rfl, hnb1', hnb2'⟩
                                cases evalN_var_eq hnb1' rfl; cases evalN_var_eq hnb2' rfl
                                have hnb_eq := eval_nth_byte_eq (evalN_to_eval hnbb)
                                subst hnb_eq; subst hnlr
                                injection hr with _ hrargs; injection hrargs with hr'; subst hr'
                                exact DeclDefEq.c_trans
                                  (DeclDefEq.c_app (DeclDefEq.c_app DeclDefEq.c_refl hde_e0) hde_e1)
                                  (DeclDefEq.c_red (DeclReduces.r_bytearray_get
                                    (eval_env_lookup_some_to_decl (evalN_to_eval helb))
                                    (eval_env_lookup_some_to_decl (evalN_to_eval hulb))
                                    hBaD hTypedD hValD hUValD))
                              | conMiss _ _ _ _ _ _ _ _ _ hmi' =>
                                cases hmi' with
                                | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                                | conMiss _ _ _ _ _ _ _ _ _ hmi'' => cases hmi''
                            | conMiss _ _ _ _ _ _ _ _ _ hmw2' =>
                              cases hmw2' with | default _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                          | conMiss _ _ _ _ _ _ _ _ _ hmif2' =>
                            cases hmif2' with
                            | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                            | conMiss _ _ _ _ _ _ _ _ _ hmif2'' => cases hmif2''
                        | conMiss _ _ _ _ _ _ _ _ _ hmelu' =>
                          cases hmelu' with
                          | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                          | conMiss _ _ _ _ _ _ _ _ _ hmelu'' => cases hmelu''
                      | conMiss _ _ _ _ _ _ _ _ _ hmel' =>
                        cases hmel' with
                        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                        | conMiss _ _ _ _ _ _ _ _ _ hmel'' => cases hmel''
                    | conMiss _ _ _ _ _ _ _ _ _ hmcond2' =>
                      cases hmcond2' with
                      | conHit _ _ _ _ _ _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon
                      | conMiss _ _ _ _ _ _ _ _ _ hmcond2'' => cases hmcond2''
                  | conMiss _ _ _ _ _ _ _ _ _ hmcond1'' => cases hmcond1''
              | conMiss _ _ _ _ _ _ _ _ _ hmop3 => cases hmop3
      | conMiss _ _ _ _ _ _ _ _ _ hmif3 => cases hmif3
  | conMiss _ _ _ _ _ _ _ _ _ hmhd2 =>
    cases hmhd2 with
    | default _ _ _ _ _ _ hnone => rcases evalN_con_inv hnone with ⟨_, _, _, _, hcon⟩; simp at hcon

private theorem decl_str_vs_sound {m : Nat} {E Δ : Val} {Γ : CtxData} {cs other : Val} {first : Bool}
    (hs : SafeVal (mkScope E Δ Γ)) (hcs : NonNegIntList cs) (ho : SafeVal other)
    (hdefeq : ∀ {m' : Nat} {E' Δ' : Val} {Γ' : CtxData} {x y : Val}, m' < m →
      SafeVal (mkScope E' Δ' Γ') → SafeVal x → SafeVal y →
      EvalN prog m' [("s", mkScope E' Δ' Γ'), ("a", x), ("b", y)] fn_defeq.body
        (Result.val (Val.con "True" [])) →
      DeclDefEq E' Δ' Γ' x y)
    (h : EvalN prog m [("s", mkScope E Δ Γ), ("cs", cs), ("other", other), ("first", boolVal first)]
      fn_str_vs.body (Result.val (Val.con "True" []))) :
    DeclDefEq E Δ Γ (Val.con "StrLit" [cs]) other := by
  unfold fn_str_vs at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, ve, hve, hme⟩
  rcases evalN_global_inv hve with ⟨_, _, svs, sd, hsvs, hsl, _, hsb⟩
  have h0se : lookupProg prog "str-lit-expand" = some fn_str_lit_expand := rfl
  rw [h0se] at hsl; injection hsl with hsd; subst hsd
  rcases evalListN_2_inv hsvs with ⟨_, _, _, _, se1, se2, rfl, hse1, hse2⟩
  cases evalN_var_eq hse2 rfl
  have hse1_eq : se1 = E := by
    rcases evalN_global_inv hse1 with ⟨_, _, evs, ed, hevs, hel, _, heb⟩
    have h0e : lookupProg prog "scope-env" = some fn_scope_env := rfl
    rw [h0e] at hel; injection hel with hed; subst hed
    rcases evalListN_1_inv hevs with ⟨_, _, s1, rfl, hs1⟩; cases evalN_var_eq hs1 rfl
    unfold fn_scope_env at heb; dsimp only at heb
    rcases evalN_matchE_inv heb with ⟨_, _, sv, hsv, hms⟩; cases evalN_var_eq hsv rfl
    cases hms with
    | conHit _ _ _ _ _ _ _ svargs _ sheq shlen hret =>
      rcases vargs_3 shlen with ⟨e0, d0, c0, rfl⟩
      injection sheq with _ shargs; injection shargs with he0 _; subst he0
      cases evalN_var_eq hret rfl; rfl
    | conMiss _ _ _ _ _ _ _ _ hmiss _ =>
      exact absurd rfl (hmiss [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]] rfl)
  rcases hse1_eq.symm with rfl
  cases hme with
  | conHit m2 _ _ _ _ _ _ evargs _ eheq ehlen hif =>
    rcases vargs_1 ehlen with ⟨x, rfl⟩; subst eheq
    have hde_exp : DeclDefEq E Δ Γ (Val.con "StrLit" [cs]) x :=
      decl_str_lit_expand_defeq (evalN_to_eval hsb)
    have hsx : SafeVal x :=
      safeVal_con_mem (safeVal_str_lit_expand hcs (evalN_to_eval hsb)) (List.Mem.head _)
    rcases evalN_matchE_inv hif with ⟨m3, hm3, vf, hvf, hmf⟩
    cases evalN_var_eq hvf rfl
    have h0d : lookupProg prog "defeq" = some fn_defeq := rfl
    cases first with
    | true =>
      cases hmf with
      | conHit m4 _ _ _ _ _ _ _ _ _ _ hd1 =>
        rcases evalN_global_inv hd1 with ⟨m5, hm5, dvs, dd, hdvs, hdl, _, hdb⟩
        rw [h0d] at hdl; injection hdl with hdd; subst hdd
        rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1', hd2', hd3'⟩
        cases evalN_var_eq hd1' rfl; cases evalN_var_eq hd2' rfl; cases evalN_var_eq hd3' rfl
        have hlt5 : m5 < m := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4)
          (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self m2) hm1)))
        exact DeclDefEq.c_trans hde_exp (hdefeq hlt5 hs hsx ho hdb)
      | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
    | false =>
      cases hmf with
      | conHit _ _ _ _ _ _ _ _ _ heqf _ _ => simp [boolVal] at heqf
      | conMiss _ _ _ _ _ _ _ _ _ hmf2 =>
        cases hmf2 with
        | conHit m4 _ _ _ _ _ _ _ _ _ _ hd2 =>
          rcases evalN_global_inv hd2 with ⟨m5, hm5, dvs, dd, hdvs, hdl, _, hdb⟩
          rw [h0d] at hdl; injection hdl with hdd; subst hdd
          rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1', hd2', hd3'⟩
          cases evalN_var_eq hd1' rfl; cases evalN_var_eq hd2' rfl; cases evalN_var_eq hd3' rfl
          have hlt5 : m5 < m := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4)
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self m2) hm1))))
          exact DeclDefEq.c_trans hde_exp (DeclDefEq.c_symm (hdefeq hlt5 hs ho hsx hdb))
        | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
  | conMiss _ _ _ _ _ _ _ _ _ hme2 =>
    cases hme2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hf => rcases evalN_con_inv hf with ⟨_, _, _, _, hcon⟩; simp at hcon
    | conMiss _ _ _ _ _ _ _ _ _ hme3 => cases hme3

private theorem decl_nat_lit_vs_sound {m : Nat} {E Δ : Val} {Γ : CtxData} {k : Nat} {other : Val}
    (hs : SafeVal (mkScope E Δ Γ)) (ho : SafeVal other)
    (hdefeq : ∀ {m' : Nat} {E' Δ' : Val} {Γ' : CtxData} {x y : Val}, m' < m →
      SafeVal (mkScope E' Δ' Γ') → SafeVal x → SafeVal y →
      EvalN prog m' [("s", mkScope E' Δ' Γ'), ("a", x), ("b", y)] fn_defeq.body
        (Result.val (Val.con "True" [])) →
      DeclDefEq E' Δ' Γ' x y)
    (h : EvalN prog m [("s", mkScope E Δ Γ), ("n", Val.int ↑k), ("other", other)]
      fn_nat_lit_vs.body (Result.val (Val.con "True" []))) :
    DeclDefEq E Δ Γ (Val.con "NatLit" [Val.int ↑k]) other := by
  unfold fn_nat_lit_vs at h; dsimp only at h
  rcases evalN_and_true_inv h with ⟨_, mb, _, hmb, hns_e, hm_head⟩
  have hNatD : DeclNatShapeOk E := by
    rcases evalN_global_inv hns_e with ⟨_, _, nsvs, nsd, hnsvs, hnsl, _, hnsb⟩
    have h0ns : lookupProg prog "nat-shape?" = some fn_nat_shape_p := rfl
    rw [h0ns] at hnsl; injection hnsl with hnsd; subst hnsd
    rcases evalListN_1_inv hnsvs with ⟨_, _, se1, rfl, hse1⟩
    rcases evalN_global_inv hse1 with ⟨_, _, evs, ed, hevs, hel, _, heb⟩
    have h0e : lookupProg prog "scope-env" = some fn_scope_env := rfl
    rw [h0e] at hel; injection hel with hed; subst hed
    rcases evalListN_1_inv hevs with ⟨_, _, s1, rfl, hs1⟩; cases evalN_var_eq hs1 rfl
    have hse_eq : se1 = E := by
      unfold fn_scope_env at heb; dsimp only at heb
      rcases evalN_matchE_inv heb with ⟨_, _, sv, hsv, hms⟩; cases evalN_var_eq hsv rfl
      cases hms with
      | conHit _ _ _ _ _ _ _ svargs _ sheq shlen hret =>
        rcases vargs_3 shlen with ⟨e0, d0, c0, rfl⟩
        injection sheq with _ shargs; injection shargs with he0 _; subst he0
        cases evalN_var_eq hret rfl; rfl
      | conMiss _ _ _ _ _ _ _ _ hmiss _ =>
        exact absurd rfl (hmiss [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]] rfl)
    rcases hse_eq.symm with rfl
    exact natShapeOk_to_decl (O_LIT_1_2.O_LIT_1_nat_shape_sound O_END_TO_END.litProg_KCModel E (evalN_to_eval hnsb))
  rcases evalN_matchE_inv hm_head with ⟨m1, hm1, vhd, hvhd, hmh⟩
  rcases evalN_global_inv hvhd with ⟨_, _, hvs, hd, hhvs, hhl, _, hhb⟩
  have h0ah : lookupProg prog "app-head" = some fn_app_head := rfl
  rw [h0ah] at hhl; injection hhl with hhd; subst hhd
  rcases evalListN_1_inv hhvs with ⟨_, _, h1, rfl, hh1⟩; cases evalN_var_eq hh1 rfl
  cases hmh with
  | conHit m2 _ _ _ _ _ _ cvargs _ cheq chlen hand1 =>
    rcases vargs_2 chlen with ⟨c, ls, rfl⟩; subst cheq
    rcases evalN_and_true_inv hand1 with ⟨_, mb2, _, hmb2, hls_e, hlet⟩
    have hls_nil : ls = Val.con "Nil" [] := by
      rcases evalN_prim_inv hls_e with ⟨_, _, pvs, hpvs, hp⟩
      rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
      cases evalN_var_eq hp1 rfl
      rcases evalN_con_inv hp2 with ⟨_, _, nvs, hnvs, hnr⟩; rw [evalListN_0_inv hnvs] at hnr; subst hnr
      simp [evalPrim] at hp
      cases hv : valEq ls (Val.con "Nil" []) with
      | none => simp [hv, typeError] at hp
      | some eq =>
        simp [hv] at hp
        cases eq with
        | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
        | false => simp [boolVal] at hp
    subst hls_nil
    rcases evalN_letE_inv hlet with ⟨m3, hm3, vargs', hvargs', hif0⟩
    rcases evalN_global_inv hvargs' with ⟨_, _, avs, ad, havs, hal, _, hab⟩
    have h0aa : lookupProg prog "app-args" = some fn_app_args := rfl
    rw [h0aa] at hal; injection hal with had; subst had
    rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
    rcases eval_app_head_args_decomp (evalN_to_eval hhb) (evalN_to_eval hab) with ⟨argsL, rfl, ho_eq⟩
    rcases evalN_matchE_inv hif0 with ⟨m4, hm4, veq0, hveq0, hmeq0⟩
    rcases evalN_prim_inv hveq0 with ⟨_, _, pvs, hpvs, hp⟩
    rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
    cases evalN_var_eq hp1 rfl; cases evalN_int_eq hp2
    simp [evalPrim] at hp; subst hp
    cases k with
    | zero =>
      simp [boolVal] at hmeq0
      cases hmeq0 with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hand0 =>
        rcases evalN_and_true_inv hand0 with ⟨_, _, _, _, hc_e, ha_e⟩
        have hc_eq : c = declNameNatZero := by
          rcases evalN_prim_inv hc_e with ⟨_, _, pvs', hpvs', hp'⟩
          rcases evalListN_2_inv hpvs' with ⟨_, _, _, _, p1', p2', rfl, hp1', hp2'⟩
          cases evalN_var_eq hp1' rfl
          have hp2_eq := eval_nm2_val (a := [78, 97, 116]) (b := [122, 101, 114, 111]) (evalN_to_eval hp2')
          subst hp2_eq; simp [evalPrim] at hp'
          change (match valEq c declNameNatZero with | some eq => Result.val (boolVal eq) | none => typeError c) = _ at hp'
          cases hv : valEq c declNameNatZero with
          | none => simp [hv, typeError] at hp'
          | some eq =>
            simp [hv] at hp'
            cases eq with
            | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
            | false => simp [boolVal] at hp'
        subst hc_eq
        have hargs_nil : encodeValList argsL = Val.con "Nil" [] := by
          rcases evalN_prim_inv ha_e with ⟨_, _, pvs', hpvs', hp'⟩
          rcases evalListN_2_inv hpvs' with ⟨_, _, _, _, p1', p2', rfl, hp1', hp2'⟩
          cases evalN_var_eq hp1' rfl
          rcases evalN_con_inv hp2' with ⟨_, _, nvs, hnvs, hnr⟩; rw [evalListN_0_inv hnvs] at hnr; subst hnr
          simp [evalPrim] at hp'
          cases hv : valEq (encodeValList argsL) (Val.con "Nil" []) with
          | none => simp [hv, typeError] at hp'
          | some eq =>
            simp [hv] at hp'
            cases eq with
            | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
            | false => simp [boolVal] at hp'
        cases argsL with
        | cons _ _ => simp [encodeValList] at hargs_nil
        | nil =>
          simp only [applyArgs] at ho_eq; subst ho_eq
          exact DeclDefEq.c_red (DeclReduces.r_natlit_zero hNatD)
      | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
    | succ k' =>
      simp [boolVal] at hmeq0
      cases hmeq0 with
      | conHit _ _ _ _ _ _ _ _ _ heqf _ _ =>
        split at heqf
        · omega
        · simp at heqf
      | conMiss _ _ _ _ _ _ _ _ _ hmeq0' =>
        cases hmeq0' with
        | conHit m5 _ _ _ _ _ _ _ _ _ _ hands =>
          rcases evalN_and_true_inv hands with ⟨_, mb3, _, hmb3, hc_e, hmargs⟩
          have hc_eq : c = declNameNatSucc := by
            rcases evalN_prim_inv hc_e with ⟨_, _, pvs', hpvs', hp'⟩
            rcases evalListN_2_inv hpvs' with ⟨_, _, _, _, p1', p2', rfl, hp1', hp2'⟩
            cases evalN_var_eq hp1' rfl
            have hp2_eq := eval_nm2_val (a := [78, 97, 116]) (b := [115, 117, 99, 99]) (evalN_to_eval hp2')
            subst hp2_eq; simp [evalPrim] at hp'
            change (match valEq c declNameNatSucc with | some eq => Result.val (boolVal eq) | none => typeError c) = _ at hp'
            cases hv : valEq c declNameNatSucc with
            | none => simp [hv, typeError] at hp'
            | some eq =>
              simp [hv] at hp'
              cases eq with
              | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
              | false => simp [boolVal] at hp'
          subst hc_eq
          rcases evalN_matchE_inv hmargs with ⟨m6, hm6, va, hva, hma⟩
          cases evalN_var_eq hva rfl
          cases hma with
          | conHit m7 _ _ _ _ _ _ avargs _ aheq ahlen handr =>
            rcases vargs_2 ahlen with ⟨x0, rest0, rfl⟩
            cases argsL with
            | nil => simp [encodeValList] at aheq
            | cons x1 restL =>
              simp only [encodeValList] at aheq
              injection aheq with _ haargs; injection haargs with hx0 hrest0; injection hrest0 with hrest1
              subst hx0; subst hrest1
              rcases evalN_and_true_inv handr with ⟨_, mb4, _, hmb4, hrest_e, hdef⟩
              have hrest_nil : encodeValList restL = Val.con "Nil" [] := by
                rcases evalN_prim_inv hrest_e with ⟨_, _, pvs', hpvs', hp'⟩
                rcases evalListN_2_inv hpvs' with ⟨_, _, _, _, p1', p2', rfl, hp1', hp2'⟩
                cases evalN_var_eq hp1' rfl
                rcases evalN_con_inv hp2' with ⟨_, _, nvs, hnvs, hnr⟩; rw [evalListN_0_inv hnvs] at hnr; subst hnr
                simp [evalPrim] at hp'
                cases hv : valEq (encodeValList restL) (Val.con "Nil" []) with
                | none => simp [hv, typeError] at hp'
                | some eq =>
                  simp [hv] at hp'
                  cases eq with
                  | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
                  | false => simp [boolVal] at hp'
              cases restL with
              | cons _ _ => simp [encodeValList] at hrest_nil
              | nil =>
                simp only [applyArgs] at ho_eq; subst ho_eq
                have hsx1 : SafeVal x1 := safeVal_con_mem ho (List.Mem.tail _ (List.Mem.head _))
                rcases evalN_global_inv hdef with ⟨m8, hm8, dvs, dd, hdvs, hdl, _, hdb⟩
                have h0d : lookupProg prog "defeq" = some fn_defeq := rfl
                rw [h0d] at hdl; injection hdl with hdd; subst hdd
                rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1, hd2, hd3⟩
                cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd3 rfl
                rcases evalN_con_inv hd2 with ⟨_, _, nvs, hnvs, hnr⟩
                rcases evalListN_1_inv hnvs with ⟨_, _, n1, rfl, hn1⟩
                rcases evalN_prim_inv hn1 with ⟨_, _, svs', hsvs', hsp⟩
                rcases evalListN_2_inv hsvs' with ⟨_, _, _, _, s1, s2, rfl, hs1, hs2⟩
                cases evalN_var_eq hs1 rfl; cases evalN_int_eq hs2
                simp [evalPrim] at hsp; subst hsp; subst hnr
                have hlt8 : m8 < m := Nat.lt_trans hm8 (Nat.lt_trans hmb4
                  (Nat.lt_trans (Nat.lt_succ_self m7) (Nat.lt_trans hm6 (Nat.lt_trans hmb3
                    (Nat.lt_trans (Nat.lt_succ_self m5) (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans hmb2
                        (Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans hm1 hmb)))))))))))
                have hde_x := hdefeq hlt8 hs (SafeVal.natLit k') hsx1 hdb
                exact DeclDefEq.c_trans
                  (DeclDefEq.c_red (DeclReduces.r_natlit_succ (n := k') hNatD))
                  (DeclDefEq.c_app DeclDefEq.c_refl hde_x)
          | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
            cases hma2 with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hf => rcases evalN_con_inv hf with ⟨_, _, _, _, hcon⟩; simp at hcon
            | conMiss _ _ _ _ _ _ _ _ _ hma3 => cases hma3
        | conMiss _ _ _ _ _ _ _ _ hm' _ => exact absurd rfl (hm' [] rfl)
  | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
    cases hmh2 with
    | default _ _ _ _ _ _ hf => rcases evalN_con_inv hf with ⟨_, _, _, _, hcon⟩; simp at hcon

/-- **Concrete `literal-defeq` soundness**: every successful `literal-defeq s a b ⇓ True`
    on `SafeVal` inputs implies `DeclDefEq E Δ Γ a b` directly in `DeclTT`. -/
theorem decl_literal_defeq_sound {m : Nat} {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hs : SafeVal (mkScope E Δ Γ)) (ha : SafeVal a) (hb : SafeVal b)
    (hdefeq : ∀ {m' : Nat} {E' Δ' : Val} {Γ' : CtxData} {x y : Val}, m' < m →
      SafeVal (mkScope E' Δ' Γ') → SafeVal x → SafeVal y →
      EvalN prog m' [("s", mkScope E' Δ' Γ'), ("a", x), ("b", y)] fn_defeq.body
        (Result.val (Val.con "True" [])) →
      DeclDefEq E' Δ' Γ' x y)
    (h : EvalN prog m [("s", mkScope E Δ Γ), ("a", a), ("b", b)] fn_literal_defeq.body
      (Result.val (Val.con "True" []))) :
    DeclDefEq E Δ Γ a b := by
  unfold fn_literal_defeq at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, va, hva, hma⟩
  cases evalN_var_eq hva rfl
  have h0nlv : lookupProg prog "nat-lit-vs" = some fn_nat_lit_vs := rfl
  have h0sv : lookupProg prog "str-vs" = some fn_str_vs := rfl
  cases hma with
  | conHit m2 _ _ _ _ _ _ avargs _ aheq ahlen hmb_e =>
    rcases vargs_1 ahlen with ⟨ma, rfl⟩; subst aheq
    rcases safeVal_natLit_inv ha with ⟨ka, rfl⟩
    rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
    cases evalN_var_eq hvb rfl
    cases hmb with
    | conHit _ _ _ _ _ _ _ bvargs _ bheq bhlen heq_e =>
      rcases vargs_1 bhlen with ⟨nb, rfl⟩; subst bheq
      rcases safeVal_natLit_inv hb with ⟨kb, rfl⟩
      rcases evalN_prim_inv heq_e with ⟨_, _, pvs, hpvs, hp⟩
      rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
      cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
      simp [evalPrim] at hp
      have hkab : ka = kb := by
        unfold boolVal at hp; split at hp
        · rename_i hbeq; have := eq_of_beq hbeq; omega
        · simp at hp
      subst hkab; exact DeclDefEq.c_refl
    | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
      cases hmb2 with
      | default m4 _ _ _ _ _ hnlv =>
        rcases evalN_global_inv hnlv with ⟨m5, hm5, nvs, nd, hnvs, hnl, _, hnb⟩
        rw [h0nlv] at hnl; injection hnl with hnd; subst hnd
        rcases evalListN_3_inv hnvs with ⟨_, _, _, _, _, _, n1, n2, n3, rfl, hn1, hn2, hn3⟩
        cases evalN_var_eq hn1 rfl; cases evalN_var_eq hn2 rfl; cases evalN_var_eq hn3 rfl
        have hlt5 : m5 < m := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4)
          (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self m2) hm1))))
        exact decl_nat_lit_vs_sound hs hb (fun hlt' => hdefeq (Nat.lt_trans hlt' hlt5)) hnb
  | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
    cases hma2 with
    | conHit m2 _ _ _ _ _ _ avargs _ aheq ahlen hmb_e =>
      rcases vargs_1 ahlen with ⟨cs, rfl⟩; subst aheq
      have hcs := safeVal_strLit_inv ha
      have hbase2 : m2 < m := Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
      rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
      cases evalN_var_eq hvb rfl
      cases hmb with
      | conHit _ _ _ _ _ _ _ bvargs _ bheq bhlen heq_e =>
        rcases vargs_1 bhlen with ⟨ds, rfl⟩; subst bheq
        rcases evalN_prim_inv heq_e with ⟨_, _, pvs, hpvs, hp⟩
        rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
        cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
        simp [evalPrim] at hp
        have hcd : cs = ds := by
          cases hv : valEq cs ds with
          | none => simp [hv, typeError] at hp
          | some eq =>
            simp [hv] at hp
            cases eq with
            | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
            | false => simp [boolVal] at hp
        subst hcd; exact DeclDefEq.c_refl
      | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
        cases hmb2 with
        | conHit m4 _ _ _ _ _ _ bvargs _ bheq bhlen hnlv =>
          rcases vargs_1 bhlen with ⟨nb, rfl⟩; subst bheq
          rcases safeVal_natLit_inv hb with ⟨kb, rfl⟩
          rcases evalN_global_inv hnlv with ⟨m5, hm5, nvs, nd, hnvs, hnl, _, hnb⟩
          rw [h0nlv] at hnl; injection hnl with hnd; subst hnd
          rcases evalListN_3_inv hnvs with ⟨_, _, _, _, _, _, n1, n2, n3, rfl, hn1, hn2, hn3⟩
          cases evalN_var_eq hn1 rfl; cases evalN_var_eq hn2 rfl; cases evalN_var_eq hn3 rfl
          have hlt5 : m5 < m := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4)
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hbase2)))
          exact DeclDefEq.c_symm (decl_nat_lit_vs_sound hs ha (fun hlt' => hdefeq (Nat.lt_trans hlt' hlt5)) hnb)
        | conMiss _ _ _ _ _ _ _ _ _ hmb3 =>
          cases hmb3 with
          | default m4 _ _ _ _ _ hv32 =>
            rcases evalN_matchE_inv hv32 with ⟨m4a, hm4a, _, _, hmv32⟩
            cases hmv32 with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hf => rcases evalN_con_inv hf with ⟨_, _, _, _, hcon⟩; simp at hcon
            | conMiss _ _ _ _ _ _ _ _ _ hmv32' =>
              cases hmv32' with
              | conHit m4b _ _ _ _ _ _ _ _ _ _ hsv =>
                rcases evalN_global_inv hsv with ⟨m5, hm5, svs, sd, hsvs, hsl, _, hsb⟩
                rw [h0sv] at hsl; injection hsl with hsd; subst hsd
                rcases evalListN_4_inv hsvs with ⟨_, _, _, _, _, _, _, _, s1, s2, s3, s4, rfl, hs1, hs2, hs3, hs4⟩
                cases evalN_var_eq hs1 rfl; cases evalN_var_eq hs2 rfl; cases evalN_var_eq hs3 rfl
                rcases evalN_con_inv hs4 with ⟨_, _, nvs, hnvs, hnr⟩; rw [evalListN_0_inv hnvs] at hnr; subst hnr
                have hlt5 : m5 < m := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4b)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4a (Nat.lt_trans (Nat.lt_succ_self m4)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hbase2)))))))
                exact decl_str_vs_sound (first := true) hs hcs hb (fun hlt' => hdefeq (Nat.lt_trans hlt' hlt5)) hsb
              | conMiss _ _ _ _ _ _ _ _ _ hmv32'' => cases hmv32''
    | conMiss _ _ _ _ _ _ _ _ _ hma3 =>
      cases hma3 with
      | conHit _ _ _ _ _ _ _ avargs _ aheq ahlen hmb_e =>
        rcases vargs_1 ahlen with ⟨bs, rfl⟩; subst aheq
        rcases evalN_matchE_inv hmb_e with ⟨_, _, vb, hvb, hmb⟩; cases evalN_var_eq hvb rfl
        cases hmb with
        | conHit _ _ _ _ _ _ _ bvargs _ bheq bhlen heq_e =>
          rcases vargs_1 bhlen with ⟨ds, rfl⟩; subst bheq
          rcases evalN_prim_inv heq_e with ⟨_, _, pvs, hpvs, hp⟩
          rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
          cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
          simp [evalPrim] at hp
          have hbd : bs = ds := by
            cases hv : valEq bs ds with
            | none => simp [hv, typeError] at hp
            | some eq =>
              simp [hv] at hp
              cases eq with
              | true => exact O_LVL_1.valEq_eq_some_true _ _ hv
              | false => simp [boolVal] at hp
          subst hbd; exact DeclDefEq.c_refl
        | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
          cases hmb2 with
          | default _ _ _ _ _ _ hf => rcases evalN_con_inv hf with ⟨_, _, _, _, hcon⟩; simp at hcon
      | conMiss _ _ _ _ _ _ _ _ _ hma4 =>
        cases hma4 with
        | default m2 _ _ _ _ _ hmb_e =>
          have hbase2 : m2 < m := Nat.lt_trans (Nat.lt_succ_self m2)
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1)))
          rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
          cases evalN_var_eq hvb rfl
          cases hmb with
          | conHit m4 _ _ _ _ _ _ bvargs _ bheq bhlen hnlv =>
            rcases vargs_1 bhlen with ⟨nb, rfl⟩; subst bheq
            rcases safeVal_natLit_inv hb with ⟨kb, rfl⟩
            rcases evalN_global_inv hnlv with ⟨m5, hm5, nvs, nd, hnvs, hnl, _, hnb⟩
            rw [h0nlv] at hnl; injection hnl with hnd; subst hnd
            rcases evalListN_3_inv hnvs with ⟨_, _, _, _, _, _, n1, n2, n3, rfl, hn1, hn2, hn3⟩
            cases evalN_var_eq hn1 rfl; cases evalN_var_eq hn2 rfl; cases evalN_var_eq hn3 rfl
            have hlt5 : m5 < m := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4) (Nat.lt_trans hm3 hbase2))
            exact DeclDefEq.c_symm (decl_nat_lit_vs_sound hs ha (fun hlt' => hdefeq (Nat.lt_trans hlt' hlt5)) hnb)
          | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
            cases hmb2 with
            | conHit m4 _ _ _ _ _ _ bvargs _ bheq bhlen hv32 =>
              rcases vargs_1 bhlen with ⟨cs, rfl⟩; subst bheq
              have hcs := safeVal_strLit_inv hb
              rcases evalN_matchE_inv hv32 with ⟨m4a, hm4a, _, _, hmv32⟩
              cases hmv32 with
              | conHit _ _ _ _ _ _ _ _ _ _ _ hf => rcases evalN_con_inv hf with ⟨_, _, _, _, hcon⟩; simp at hcon
              | conMiss _ _ _ _ _ _ _ _ _ hmv32' =>
                cases hmv32' with
                | conHit m4b _ _ _ _ _ _ _ _ _ _ hsv =>
                  rcases evalN_global_inv hsv with ⟨m5, hm5, svs, sd, hsvs, hsl, _, hsb⟩
                  rw [h0sv] at hsl; injection hsl with hsd; subst hsd
                  rcases evalListN_4_inv hsvs with ⟨_, _, _, _, _, _, _, _, s1, s2, s3, s4, rfl, hs1, hs2, hs3, hs4⟩
                  cases evalN_var_eq hs1 rfl; cases evalN_var_eq hs2 rfl; cases evalN_var_eq hs3 rfl
                  rcases evalN_con_inv hs4 with ⟨_, _, nvs, hnvs, hnr⟩; rw [evalListN_0_inv hnvs] at hnr; subst hnr
                  have hlt5 : m5 < m := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self m4b)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4a (Nat.lt_trans (Nat.lt_succ_self m4)
                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hbase2))))))
                  exact DeclDefEq.c_symm (decl_str_vs_sound (first := false) hs hcs ha (fun hlt' => hdefeq (Nat.lt_trans hlt' hlt5)) hsb)
                | conMiss _ _ _ _ _ _ _ _ _ hmv32'' => cases hmv32''
            | conMiss _ _ _ _ _ _ _ _ _ hmb3 =>
              cases hmb3 with
              | conHit _ _ _ _ _ _ _ _ _ _ _ hf => rcases evalN_con_inv hf with ⟨_, _, _, _, hcon⟩; simp at hcon
              | conMiss _ _ _ _ _ _ _ _ _ hmb4 => cases hmb4

/-! ### 6. Concrete `CoreProg` and Unparameterized End-to-End Soundness Theorem -/

private theorem eval_nat_type_eq_bridge {v : Val}
    (h : Eval prog [] fn_nat_type.body (Result.val v)) :
    v = Val.con "Const" [declNameNat, Val.con "Nil" []] := by
  unfold fn_nat_type at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, rfl⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_con_inv hv2 with ⟨nvs, hnvs, rfl⟩; rw [evalList_0_inv hnvs]
  rcases eval_global_inv hv1 with ⟨gvs, gd, hgvs, hgl, _, hgb⟩
  have h0 : lookupProg prog "nat-name" = some fn_nat_name := rfl
  rw [h0] at hgl; injection hgl with hgd; subst hgd
  rw [evalList_0_inv hgvs] at hgb
  unfold fn_nat_name at hgb; dsimp only at hgb
  rcases eval_con_inv hgb with ⟨svs, hsvs, rfl⟩
  rcases evalList_2_inv hsvs with ⟨a, b, rfl, ha, hb⟩
  rcases eval_con_inv ha with ⟨avs, havs, rfl⟩; rw [evalList_0_inv havs]
  rcases eval_con_inv hb with ⟨c1vs, hc1vs, rfl⟩
  rcases evalList_2_inv hc1vs with ⟨x1, y1, rfl, hx1, hy1⟩; cases eval_int_eq hx1
  rcases eval_con_inv hy1 with ⟨c2vs, hc2vs, rfl⟩
  rcases evalList_2_inv hc2vs with ⟨x2, y2, rfl, hx2, hy2⟩; cases eval_int_eq hx2
  rcases eval_con_inv hy2 with ⟨c3vs, hc3vs, rfl⟩
  rcases evalList_2_inv hc3vs with ⟨x3, y3, rfl, hx3, hy3⟩; cases eval_int_eq hx3
  rcases eval_con_inv hy3 with ⟨c4vs, hc4vs, rfl⟩; rw [evalList_0_inv hc4vs]
  rfl

/-- **Concrete `O_CORE.CoreProg` on `Lean4Lisp.Kernel.prog`**:
    instantiates `O_CORE` directly against the `Eval`-free declarative type theory
    `declTypeTheory` with `WFVal := SafeVal`, with ZERO abstract `TypeTheory` or
    `LiteralTheory` parameters. -/
theorem coreProg_concrete : O_CORE.CoreProg prog declTypeTheory SafeVal where
  l_not                 := rfl
  l_int_max             := rfl
  l_length              := rfl
  l_nth                 := rfl
  l_drop                := rfl
  l_take                := rfl
  l_zip_pairs           := rfl
  l_all_p               := rfl
  l_member_p            := rfl
  l_seq                 := rfl
  l_scope_env           := rfl
  l_scope_uparams       := rfl
  l_scope_depth         := rfl
  l_scope_push          := rfl
  l_scope_truncate      := rfl
  l_scope_local         := rfl
  l_local_type          := rfl
  l_app_head            := rfl
  l_app_args            := rfl
  l_app_args_onto       := rfl
  l_apply_args          := rfl
  l_fvar_bound          := rfl
  l_bvars_below_p       := rfl
  l_has_fvar_p          := rfl
  l_literal_p           := rfl
  l_instantiate         := rfl
  l_instantiate_many    := rfl
  l_open_body           := rfl
  l_abstract            := rfl
  l_instantiate_levels  := rfl
  l_level_equiv         := rfl
  l_env_lookup          := rfl
  l_lookup_kind         := rfl
  l_constant_name       := rfl
  l_constant_kind       := rfl
  l_constant_uparams    := rfl
  l_constant_type       := rfl
  l_constant_value      := rfl
  l_unfolds_p           := rfl
  l_projectable_p       := rfl
  l_structure_like_p    := rfl
  l_ctor_num_fields     := rfl
  l_inductive_prop_p    := rfl
  l_inductive_v32_p     := rfl
  l_head_step           := rfl
  l_beta_step           := rfl
  l_whnf_core           := rfl
  l_whnf_core_in        := rfl
  l_reduce_core         := rfl
  l_proj_step           := rfl
  l_const_step          := rfl
  l_iota_step           := rfl
  l_ctor_num_params     := rfl
  l_rec_level_subst     := rfl
  l_find_rule           := rfl
  l_constructor_app_p   := rfl
  l_k_major             := rfl
  l_eta_prop_major      := rfl
  l_eta_major           := rfl
  l_struct_prop_p       := rfl
  l_eta_expand          := rfl
  l_proj_list           := rfl
  l_quot_step           := rfl
  l_delta_info          := rfl
  l_unfold              := rfl
  l_whnf                := rfl
  l_whnf_in             := rfl
  l_whnf_expanded       := rfl
  l_defeq               := rfl
  l_defeq_in            := rfl
  l_defeq_reduce        := rfl
  l_beta_zeta           := rfl
  l_proj_congr_p        := rfl
  l_proj_struct_eq_p    := rfl
  l_binder_defeq        := rfl
  l_levels_equiv_p      := rfl
  l_args_defeq_p        := rfl
  l_app_congruence_p    := rfl
  l_proposition_p       := rfl
  l_proof_irrel_p       := rfl
  l_same_head_const_p   := rfl
  l_head_levels         := rfl
  l_lazy_delta          := rfl
  l_nat_step_now        := rfl
  l_delta_step          := rfl
  l_delta_class         := rfl
  l_delta_order         := rfl
  l_same_const_equiv_p  := rfl
  l_structural          := rfl
  l_structural_rest     := rfl
  l_eta_p               := rfl
  l_eta_rec_p           := rfl
  l_eta_rec_expand_p    := rfl
  l_eta_struct_p        := rfl
  l_eta_struct_partial_p := rfl
  l_projs_defeq_p       := rfl
  l_unit_like_p         := rfl
  l_unit_like_type_p    := rfl
  l_unit_like_fields_p  := rfl
  l_infer               := rfl
  l_infer_in            := rfl
  l_ensure_sort         := rfl
  l_ensure_pi           := rfl
  l_ensure_defeq        := rfl
  l_well_scoped_p       := rfl
  l_check_expr          := rfl
  l_infer_sort          := rfl
  l_infer_const         := rfl
  l_infer_pi            := rfl
  l_infer_lam           := rfl
  l_infer_app           := rfl
  l_infer_let           := rfl
  l_infer_proj          := rfl
  l_proj_pi             := rfl
  l_proj_args           := rfl
  l_proj_fields         := rfl
  wf_int                := SafeVal.int
  wf_con                := SafeVal.con
  wf_con_mem            := fun h hm => safeVal_con_mem h hm
  wf_eval := by
    intro n g d args r hl hg hargs hb
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
    exact evalN_safe_global hl rfl rfl hargs hb
  wf_nat_lit_expand := by
    intro n d E nv e hl _ _ hn h
    have h0 : lookupProg prog "nat-lit-expand" = some fn_nat_lit_expand := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    rcases safeVal_natLit_inv hn with ⟨k, rfl⟩
    exact safeVal_con_mem (safeVal_nat_lit_expand (evalN_to_eval h)) (List.Mem.head _)
  wf_str_lit_expand := by
    intro n d E cs e hl _ _ hcs h
    have h0 : lookupProg prog "str-lit-expand" = some fn_str_lit_expand := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact safeVal_con_mem (safeVal_str_lit_expand (safeVal_strLit_inv hcs) (evalN_to_eval h)) (List.Mem.head _)
  natStepSound := by
    intro m E Δ Γ e r d hl _ hs he hwhnf h
    have h0 : lookupProg prog "nat-step" = some fn_nat_step := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact decl_nat_step_defeq hs he hwhnf h
  natLitExpandSound := by
    intro E Δ Γ n e d hl _ hn h
    have h0 : lookupProg prog "nat-lit-expand" = some fn_nat_lit_expand := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact decl_nat_lit_expand_defeq hn h
  strLitExpandSound := by
    intro E Δ Γ cs e d hl _ h
    have h0 : lookupProg prog "str-lit-expand" = some fn_str_lit_expand := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact decl_str_lit_expand_defeq h
  literalDefeqSound := by
    intro m E Δ Γ a b d hl _ hs ha hb hdefeq h
    have h0 : lookupProg prog "literal-defeq" = some fn_literal_defeq := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact decl_literal_defeq_sound hs ha hb hdefeq h
  natShapeSound := by
    intro E Δ Γ n nt d1 d2 hl1 _ h1 hl2 _ h2
    have h01 : lookupProg prog "nat-shape?" = some fn_nat_shape_p := rfl
    have h02 : lookupProg prog "nat-type" = some fn_nat_type := rfl
    rw [h01] at hl1; injection hl1 with hd1; subst hd1
    rw [h02] at hl2; injection hl2 with hd2; subst hd2
    have hnt := eval_nat_type_eq_bridge h2; subst hnt
    exact DeclHasType.t_natlit (natShapeOk_to_decl (O_LIT_1_2.O_LIT_1_nat_shape_sound O_END_TO_END.litProg_KCModel E h1))
  strShapeSound := by
    intro E Δ Γ cs d1 hl1 _ h1
    have h01 : lookupProg prog "str-any-shape?" = some fn_str_any_shape_p := rfl
    rw [h01] at hl1; injection hl1 with hd1; subst hd1
    unfold fn_str_any_shape_p at h1; dsimp only at h1
    rcases eval_matchE_inv h1 with ⟨_, _, hm⟩
    cases hm with
    | conHit _ _ _ _ _ _ _ _ _ _ h32 =>
      rcases eval_global_inv h32 with ⟨vs, d, hvs, hl, _, hb⟩
      have h0 : lookupProg prog "str-shape-32?" = some fn_str_shape_32_p := rfl
      rw [h0] at hl; injection hl with hd; subst hd
      rcases evalList_1_inv hvs with ⟨e1, rfl, he1⟩; cases eval_var_eq he1 rfl
      exact DeclHasType.t_strlit32 (eval_str_shape_32_to_decl hb)
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ _ _ _ _ h31 =>
        rcases eval_global_inv h31 with ⟨vs, d, hvs, hl, _, hb⟩
        have h0 : lookupProg prog "str-shape?" = some fn_str_shape_p := rfl
        rw [h0] at hl; injection hl with hd; subst hd
        rcases evalList_1_inv hvs with ⟨e1, rfl, he1⟩; cases eval_var_eq he1 rfl
        exact DeclHasType.t_strlit (strShapeOk_to_decl (O_LIT_1_2.O_LIT_1_str_shape_sound O_END_TO_END.litProg_KCModel E hb))
      | conMiss _ _ _ _ _ _ _ _ hm3 => cases hm3
  byteArrayShapeSound := by
    intro E Δ Γ bs bt d1 d2 hl1 _ h1 hl2 _ h2
    have h01 : lookupProg prog "byte-array-shape?" = some fn_byte_array_shape_p := rfl
    have h02 : lookupProg prog "byte-array-type" = some fn_byte_array_type := rfl
    rw [h01] at hl1; injection hl1 with hd1; subst hd1
    rw [h02] at hl2; injection hl2 with hd2; subst hd2
    have hbt := eval_byte_array_type_val h2; subst hbt
    exact DeclHasType.t_bytearraylit (eval_byte_array_shape_to_decl h1)
  byteArrayProjSound := by
    intro E Δ Γ bs r d1 d2 hl1 _ h1 hl2 _ h2
    have h01 : lookupProg prog "byte-array-shape?" = some fn_byte_array_shape_p := rfl
    have h02 : lookupProg prog "byte-array-data-expand" = some fn_byte_array_data_expand := rfl
    rw [h01] at hl1; injection hl1 with hd1; subst hd1
    rw [h02] at hl2; injection hl2 with hd2; subst hd2
    rcases eval_byte_array_data_expand_eq h2 with ⟨bsL, rfl, rfl⟩
    exact DeclDefEq.c_red (DeclReduces.r_proj_bytearray (eval_byte_array_shape_to_decl h1))
  str32ProjSound := by
    intro E Δ Γ cs bs d1 d2 hl1 _ h1 hl2 _ h2
    have h01 : lookupProg prog "str-shape-32?" = some fn_str_shape_32_p := rfl
    have h02 : lookupProg prog "utf8-encode" = some fn_utf8_encode := rfl
    rw [h01] at hl1; injection hl1 with hd1; subst hd1
    rw [h02] at hl2; injection hl2 with hd2; subst hd2
    rcases eval_utf8_encode_eq h2 with ⟨csL, rfl, rfl⟩
    exact DeclDefEq.c_red (DeclReduces.r_proj_str32 (eval_str_shape_32_to_decl h1))

private theorem ensure_sort_infer_concrete {E Δ : Val} {Γ : CtxData} {ty u : Val}
    (hs : SafeVal (mkScope E Δ Γ)) (hty : SafeVal ty)
    (h : Eval prog [("s", mkScope E Δ Γ), ("type", ty)]
      (Expr.global "ensure-sort" [Expr.var "s", Expr.global "infer" [Expr.var "s", Expr.var "type"]])
      (Result.val u)) :
    DeclHasType E Δ Γ ty (Val.con "Sort" [u]) := by
  cases h with
  | global _ _ _ esvs esd _ hesvs heslook _ hesbody =>
    have hl1 : lookupProg prog "ensure-sort" = some fn_ensure_sort := rfl
    rw [hl1] at heslook; injection heslook with hesd; subst hesd
    cases hesvs with
    | cons _ _ _ s' _ hs' hrest =>
      cases eval_var_eq hs' rfl
      cases hrest with
      | cons _ _ _ ty' _ hty' hnil =>
        cases hnil
        cases hty' with
        | global _ _ _ ivs id0 _ hivs hilook _ hibody =>
          have hl2 : lookupProg prog "infer" = some fn_infer := rfl
          rw [hl2] at hilook; injection hilook with hid0; subst hid0
          cases hivs with
          | cons _ _ _ s'' _ hs'' hirest =>
            cases eval_var_eq hs'' rfl
            cases hirest with
            | cons _ _ _ t'' _ ht'' hinil =>
              cases hinil
              cases eval_var_eq ht'' rfl
              have hinf := O_CORE.O_INF_1_infer_sound_wf coreProg_concrete hs hty hibody
              have hty'_safe : SafeVal ty' := eval_safe_global hl2 rfl rfl
                (fun v hv => by cases hv with | head => exact hs | tail _ h1 => cases h1 with | head => exact hty | tail _ h0 => cases h0) hibody
              have hsort := O_CORE.O_CONV_1_ensure_sort_sound_wf coreProg_concrete hs hty'_safe hesbody
              exact DeclHasType.t_conv hinf hsort

private theorem check_expr_call_concrete {E Δ : Val} {Γ : CtxData} {v ty r : Val}
    (hs : SafeVal (mkScope E Δ Γ)) (hv : SafeVal v) (hty : SafeVal ty)
    (h : Eval prog [("s", mkScope E Δ Γ), ("type", ty), ("v", v)]
      (Expr.global "check-expr" [Expr.var "s", Expr.var "v", Expr.var "type"]) (Result.val r)) :
    DeclHasType E Δ Γ v ty := by
  cases h with
  | global _ _ _ cvs cd _ hcvs hclook _ hcbody =>
    have hl : lookupProg prog "check-expr" = some fn_check_expr := rfl
    rw [hl] at hclook; injection hclook with hcd; subst hcd
    cases hcvs with
    | cons _ _ _ a1 _ ha1 hr1 =>
      cases eval_var_eq ha1 rfl
      cases hr1 with
      | cons _ _ _ a2 _ ha2 hr2 =>
        cases eval_var_eq ha2 rfl
        cases hr2 with
        | cons _ _ _ a3 _ ha3 hnil =>
          cases hnil
          cases eval_var_eq ha3 rfl
          exact (O_CORE.O_INF_1_check_expr_sound_wf coreProg_concrete hs hv hty hcbody).2

/-- **Unparameterized End-to-End Soundness Theorem for the Lean4Lisp KC Kernel (`O_END_TO_END_concrete_kernel_sound`):**

    Unlike `O_END_TO_END.O_END_TO_END_kernel_sound`, this theorem has **ZERO**
    abstract `(TT : TypeTheory)` or `(LT : LiteralTheory)` parameters. Every typing
    and definitional-equality conclusion is proved directly in the independently
    specified, `KC.Eval`-free declarative Lean 4 type theory `DeclTT`
    (`meta/proofs/DeclTT.lean`), under only the standard `ENC-1` non-negative literal
    precondition `NonNegVal` (discharged on parsed inputs by `O-READ-1`):

    1. **Reader soundness (`O-READ-1` + `DenotesExport`):** every accepted export file
       has a valid header, well-formed declarations, and exact denotational
       correspondence to the input stream.
    2. **Core typechecker soundness (`O-RED-1`, `O-CONV-1`, `O-INF-1`):** `whnf`,
       `defeq`, and `infer` on `NonNegVal` inputs derive `DeclDefEq` and `DeclHasType`
       directly in `DeclTT` (including full accelerated Nat/String literal arithmetic
       and expansion).
    3. **Declaration & environment-extension soundness (`O-DECL-1`, `O-QUOT-1`,
       `O-IND-1..6`, `O-NEST-1`):** every declaration accepted by `check-declaration`
       into a valid AVL environment satisfies all freshness, closedness, universe,
       `DeclHasType` typing, quotient, and inductive/nested-inductive obligations,
       and produces a valid AVL environment extension. -/
theorem O_END_TO_END_concrete_kernel_sound :
    -- (1) Reader soundness (O-READ-1 + DenotesExport + empty-input abort)
    ((∀ (lines : List Val) (res : Val),
        Eval prog [("lines", O_READ_1.encodeList lines)] fn_read_export.body (Result.val res) →
        ∃ first rest items,
          lines = first :: rest ∧
          first ≠ Val.con "JBad" [] ∧ O_READ_1.JsonKeysOk first ∧
          O_READ_1.ValidHeader prog first ∧
          (∀ v ∈ rest, v ≠ Val.con "JBad" [] ∧ O_READ_1.JsonKeysOk v) ∧
          res = Val.con "Items" [O_READ_1.encodeList items] ∧
          (∀ it ∈ items, O_READ_1.WFInputItem it) ∧
          O_READ_1.DenotesExport lines items) ∧
     (∀ r, Eval prog [("lines", O_READ_1.encodeList [])] fn_read_export.body r →
        ∃ pv, r = Result.abort (Val.con "Malformed" []) pv)) ∧
    -- (2) Concrete core typechecker soundness directly in DeclTT (O-RED-1, O-CONV-1, O-INF-1)
    ((∀ {E Δ : Val} {Γ : CtxData} {e e' : Val},
        NonNegVal (mkScope E Δ Γ) → NonNegVal e →
        Eval prog [("s", mkScope E Δ Γ), ("e", e)] fn_whnf.body (Result.val e') →
        DeclDefEq E Δ Γ e e') ∧
     (∀ {E Δ : Val} {Γ : CtxData} {a b : Val},
        NonNegVal (mkScope E Δ Γ) → NonNegVal a → NonNegVal b →
        Eval prog [("s", mkScope E Δ Γ), ("a", a), ("b", b)] fn_defeq.body
          (Result.val (Val.con "True" [])) →
        DeclDefEq E Δ Γ a b) ∧
     (∀ {E Δ : Val} {Γ : CtxData} {e T : Val},
        NonNegVal (mkScope E Δ Γ) → NonNegVal e →
        Eval prog [("s", mkScope E Δ Γ), ("e", e)] fn_infer.body (Result.val T) →
        DeclHasType E Δ Γ e T)) ∧
    -- (3) Declaration checking and AVL environment extension (O-DECL-1 + O-QUOT-1 + O-IND + O-NEST-1)
    (∀ (t : O_ENV_1.MTree) (m env' : Val),
      t.AVL →
      -- (3a) Plain declarations (axiom / def / opaque / thm) directly in DeclTT
      (∀ (k : O_DECL_1.MPlainKind) (name : O_ENV_1.MName) (us hint : Val)
         (ty : O_SUB_1_2.MExpr) (val : Option O_SUB_1_2.MExpr),
        let valV := match val with
          | none => Val.con "None" []
          | some v => Val.con "Some" [O_SUB_1_2.encodeExpr v]
        NonNegVal (O_ENV_1.encodeEnv t m) → NonNegVal us →
        NonNegVal (O_SUB_1_2.encodeExpr ty) → NonNegVal valV →
        Eval prog [("env", O_ENV_1.encodeEnv t m),
                   ("decl", Val.con "Declaration"
                     [O_DECL_1.encodePlainKind k, O_ENV_1.encodeName name, us,
                      O_SUB_1_2.encodeExpr ty, valV, hint])]
          fn_check_declaration.body (Result.val (Val.con "Ok" [env'])) →
        t.lookup name = none ∧
        O_DECL_1.UParamsOk us ∧
        O_DECL_1.ExprClosed ty ∧
        (∀ v, val = some v → O_DECL_1.ExprClosed v) ∧
        O_DECL_1.ValidHint (O_DECL_1.encodePlainKind k) hint ∧
        (∃ ectx : Val,
          O_DECL_1.CheckKindPremises prog (Val.con "Scope" [O_ENV_1.encodeEnv t m, us, ectx])
            (O_SUB_1_2.encodeExpr ty) valV k ∧
          (∀ Γ : CtxData,
            ectx = Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries] →
            NonNegVal ectx →
            match k with
            | .axiomK => ∃ u, DeclHasType (O_ENV_1.encodeEnv t m) us Γ (O_SUB_1_2.encodeExpr ty) (Val.con "Sort" [u])
            | .defK | .opaqueK =>
                (∃ u, DeclHasType (O_ENV_1.encodeEnv t m) us Γ (O_SUB_1_2.encodeExpr ty) (Val.con "Sort" [u])) ∧
                (∃ v, valV = Val.con "Some" [v] ∧ DeclHasType (O_ENV_1.encodeEnv t m) us Γ v (O_SUB_1_2.encodeExpr ty))
            | .thmK =>
                (∃ u, DeclHasType (O_ENV_1.encodeEnv t m) us Γ (O_SUB_1_2.encodeExpr ty) (Val.con "Sort" [u]) ∧
                      (∀ ul : O_LVL_2.MLevel, u = O_LVL_2.encodeLevel ul → ∀ V, ul.eval V = 0)) ∧
                (∃ v, valV = Val.con "Some" [v] ∧ DeclHasType (O_ENV_1.encodeEnv t m) us Γ v (O_SUB_1_2.encodeExpr ty)))) ∧
        (∃ (t' : O_ENV_1.MTree) (hval axval okval : Val),
          let c := Val.con "Constant"
            [O_ENV_1.encodeName name, O_DECL_1.encodePlainKind k, us,
             O_SUB_1_2.encodeExpr ty, valV, hval, hint, axval, okval]
          env' = O_ENV_1.encodeEnv t' m ∧ t'.AVL ∧ t'.lookup name = some c ∧
          (∀ other, other ≠ name → t'.lookup other = t.lookup other))) ∧
      -- (3b) Quotient declarations (O-QUOT-1)
      (∀ (name : O_ENV_1.MName) (us ty : Val) (q : O_QUOT_1.MQuotKind),
        Eval prog [("env", O_ENV_1.encodeEnv t m),
                   ("decl", Val.con "QuotDecl"
                     [O_ENV_1.encodeName name, us, ty, O_QUOT_1.encodeQuotKind q])]
          fn_check_declaration.body (Result.val (Val.con "Ok" [env'])) →
        t.lookup name = none ∧
        name = O_QUOT_1.quotName q ∧
        O_QUOT_1.QuotUParamsOk us q ∧
        O_QUOT_1.EqShapeOk t ∧
        O_QUOT_1.QuotPrereqsOk t q ∧
        O_QUOT_1.HasCanonicalQuotType q us ty ∧
        (∃ (t' : O_ENV_1.MTree) (ax : Val),
          env' = O_ENV_1.encodeEnv t' m ∧ t'.AVL ∧
          t'.lookup name = some (Val.con "Constant"
            [O_ENV_1.encodeName name, Val.con "QuotK" [O_QUOT_1.encodeQuotKind q], us, ty,
             Val.con "None" [], Val.int 0, Val.con "NoHint" [], ax, Val.con "False" []]) ∧
          (∀ other, other ≠ name → t'.lookup other = t.lookup other))) ∧
      -- (3c) Inductive declarations, both non-nested and nested (O-IND-1..6 + O-NEST-1)
      (∀ (us npv : Val) (tsL : List Val) (claims : Val),
        O_IND.BlockNamesOk (O_END_TO_END.indSemModelWF coreProg_concrete) tsL →
        Eval prog [("env", O_ENV_1.encodeEnv t m),
                   ("decl", Val.con "InductiveDecl" [us, npv, O_IND.encodeList tsL, claims])]
          fn_check_declaration.body (Result.val (Val.con "Ok" [env'])) →
        ∃ (np : Int) (allNames : List Val),
          npv = Val.int np ∧ 0 ≤ np ∧ tsL ≠ [] ∧
          (∀ n ∈ allNames, O_END_TO_END.EnvLookupModel (O_ENV_1.encodeEnv t m) n none) ∧
          allNames.Nodup ∧
          O_DECL_1.UParamsOk us ∧
          (∀ tyItem ∈ tsL, ∃ tn tty csL,
            tyItem = Val.con "IndType" [tn, tty, O_IND.encodeList csL] ∧
            (∀ me : O_SUB_1_2.MExpr, tty = O_SUB_1_2.encodeExpr me → O_DECL_1.ExprClosed me) ∧
            ∀ c ∈ csL, ∃ cn cty, c = Val.con "IndCtor" [cn, cty] ∧
              (∀ me : O_SUB_1_2.MExpr, cty = O_SUB_1_2.encodeExpr me → O_DECL_1.ExprClosed me)) ∧
          (((O_END_TO_END.indSemModelWF coreProg_concrete).NestedTranslate (O_ENV_1.encodeEnv t m) us (Val.int np) (O_IND.encodeList tsL) none ∧
            O_IND.CheckBlockOk prog (O_END_TO_END.indSemModelWF coreProg_concrete) (O_ENV_1.encodeEnv t m) us np
              (O_IND.encodeList tsL) claims (Val.con "None" []) env') ∨
           (∃ tr sp origs auxes ttypes bodies,
            tr = Val.con "Translation" [sp, origs, auxes, ttypes, bodies] ∧
            (O_END_TO_END.indSemModelWF coreProg_concrete).NestedTranslate (O_ENV_1.encodeEnv t m) us (Val.int np) (O_IND.encodeList tsL) (some tr) ∧
            (O_END_TO_END.indSemModelWF coreProg_concrete).NestedFresh (O_ENV_1.encodeEnv t m) tr (O_IND.encodeList allNames) 1 ∧
            O_IND.CheckBlockOk prog (O_END_TO_END.indSemModelWF coreProg_concrete) (O_ENV_1.encodeEnv t m) us np
              ttypes claims (Val.con "Some" [tr]) env')))) := by
  refine ⟨O_READ_1.O_READ_1_read_export_sound O_END_TO_END.readProg_KCModel,
          ⟨fun hs he h => O_CORE.O_RED_1_whnf_sound_wf coreProg_concrete (nonNegVal_to_safeVal hs) (nonNegVal_to_safeVal he) h,
           fun hs ha hb h => O_CORE.O_CONV_1_defeq_sound_wf coreProg_concrete (nonNegVal_to_safeVal hs) (nonNegVal_to_safeVal ha) (nonNegVal_to_safeVal hb) h,
           fun hs he h => O_CORE.O_INF_1_infer_sound_wf coreProg_concrete (nonNegVal_to_safeVal hs) (nonNegVal_to_safeVal he) h⟩,
          ?_⟩
  intro t m env' havl
  have hdecl := O_DECL_1.O_DECL_1_check_declaration_sound O_END_TO_END.declProg_KCModel t m env' havl
  refine ⟨?_, ?_, ?_⟩
  · -- (3a) Plain declarations directly in DeclTT
    intro k name us hint ty val valV hE hus hty hvalV h
    rcases hdecl.2.2 k name us hint ty val h with
      ⟨hfresh, hup, htyc, hvalc, hhint, ⟨ectx, hprem⟩, ⟨t', hval, axval, okval, he', ht'avl, ht'l, ht'o, _, _, _⟩⟩
    refine ⟨hfresh, hup, htyc, hvalc, hhint, ⟨ectx, hprem, ?_⟩, ⟨t', hval, axval, okval, he', ht'avl, ht'l, ht'o⟩⟩
    intro Γ hctx hect; subst hctx
    have hscope : SafeVal (mkScope (O_ENV_1.encodeEnv t m) us Γ) :=
      SafeVal.con "Scope" _ (by decide) (by decide) (by decide) (fun v hv => by
        cases hv with
        | head => exact nonNegVal_to_safeVal hE
        | tail _ h1 => cases h1 with
          | head => exact nonNegVal_to_safeVal hus
          | tail _ h2 => cases h2 with
            | head => exact nonNegVal_to_safeVal hect
            | tail _ h0 => cases h0)
    have hty_s : SafeVal (O_SUB_1_2.encodeExpr ty) := nonNegVal_to_safeVal hty
    have hvalV_s : SafeVal valV := nonNegVal_to_safeVal hvalV
    cases k with
    | axiomK =>
      rcases hprem with ⟨u, hu⟩
      exact ⟨u, ensure_sort_infer_concrete hscope hty_s hu⟩
    | defK =>
      rcases hprem with ⟨⟨u, hu⟩, ⟨v, rv, hv, hce⟩⟩
      have hv_s : SafeVal v := safeVal_con_mem (by rw [← hv]; exact hvalV_s) (List.Mem.head _)
      exact ⟨⟨u, ensure_sort_infer_concrete hscope hty_s hu⟩, ⟨v, hv, check_expr_call_concrete hscope hv_s hty_s hce⟩⟩
    | opaqueK =>
      rcases hprem with ⟨⟨u, hu⟩, ⟨v, rv, hv, hce⟩⟩
      have hv_s : SafeVal v := safeVal_con_mem (by rw [← hv]; exact hvalV_s) (List.Mem.head _)
      exact ⟨⟨u, ensure_sort_infer_concrete hscope hty_s hu⟩, ⟨v, hv, check_expr_call_concrete hscope hv_s hty_s hce⟩⟩
    | thmK =>
      rcases hprem with ⟨⟨u, hu, _, hzero⟩, ⟨v, rv, hv, hce⟩⟩
      have hv_s : SafeVal v := safeVal_con_mem (by rw [← hv]; exact hvalV_s) (List.Mem.head _)
      exact ⟨⟨u, ensure_sort_infer_concrete hscope hty_s hu, hzero⟩, ⟨v, hv, check_expr_call_concrete hscope hv_s hty_s hce⟩⟩
  · -- (3b) Quotient declarations
    intro name us ty q h
    have hqcall := hdecl.2.1 (O_ENV_1.encodeName name) us ty (O_QUOT_1.encodeQuotKind q) h
    cases hqcall with
    | global _ _ _ qvs qd _ hqargs hqlook _ hqbody =>
      have hl : lookupProg prog "check-quot" = some fn_check_quot := rfl
      rw [hl] at hqlook; injection hqlook with hqd; subst hqd
      cases hqargs with
      | cons _ _ _ a1 _ ha1 hr1 =>
        cases eval_var_eq ha1 rfl
        cases hr1 with
        | cons _ _ _ a2 _ ha2 hr2 =>
          cases eval_var_eq ha2 rfl
          cases hr2 with
          | cons _ _ _ a3 _ ha3 hr3 =>
            cases eval_var_eq ha3 rfl
            cases hr3 with
            | cons _ _ _ a4 _ ha4 hr4 =>
              cases eval_var_eq ha4 rfl
              cases hr4 with
              | cons _ _ _ a5 _ ha5 hnil =>
                cases hnil
                cases eval_var_eq ha5 rfl
                rcases O_QUOT_1.O_QUOT_1_check_quot_sound O_END_TO_END.quotProg_KCModel rfl O_END_TO_END.env_insert_sound_model
                  t m us ty env' name q havl hqbody with
                  ⟨h1, h2, h3, h4, h5, h6, _, h8⟩
                exact ⟨h1, h2, h3, h4, h5, h6, h8⟩
  · -- (3c) Inductive declarations (non-nested + nested) instantiated on coreProg_concrete
    intro us npv tsL claims hnames h
    have hicall := hdecl.1 us npv (O_IND.encodeList tsL) claims h
    cases hicall with
    | global _ _ _ ivs id0 _ hiargs hilook _ hibody =>
      have hl : lookupProg prog "check-inductive" = some fn_check_inductive := rfl
      rw [hl] at hilook; injection hilook with hid0; subst hid0
      cases hiargs with
      | cons _ _ _ a1 _ ha1 hr1 =>
        cases eval_var_eq ha1 rfl
        cases hr1 with
        | cons _ _ _ a2 _ ha2 hr2 =>
          cases eval_var_eq ha2 rfl
          cases hr2 with
          | cons _ _ _ a3 _ ha3 hr3 =>
            cases eval_var_eq ha3 rfl
            cases hr3 with
            | cons _ _ _ a4 _ ha4 hr4 =>
              cases eval_var_eq ha4 rfl
              cases hr4 with
              | cons _ _ _ a5 _ ha5 hnil =>
                cases hnil
                cases eval_var_eq ha5 rfl
                exact O_IND.O_IND_5_check_inductive_sound (O_END_TO_END.indProg_KCModel_wf coreProg_concrete)
                  ⟨t, m, rfl, havl⟩ hnames hibody

end Lean4Lisp.Proofs.DeclTTBridge
