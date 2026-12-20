-- meta/proofs/O_DECL_1.lean -- Mechanised Lean 4 proof of obligation O-DECL-1
-- directly over the auto-exported KC AST of kernel/decl.kc, kernel/name.kc,
-- kernel/expr.kc, and kernel/env.kc (KCSlice).
--
-- Proves (sorry-free, checked against Lean4Lisp.Kernel.prog and any kernel
-- program `p : Prog` extending KCSlice via `DeclProg p`):
--   1. declProg_KCSlice:
--        Lean4Lisp.Kernel.prog satisfies the `DeclProg` interface (O-ENV-1 + O-LVL-1).
--   2. O_DECL_1_check_fresh_sound (kernel/decl.kc, D-FRESH):
--        check-fresh returns a value only when `t.lookup name = none`.
--   3. O_DECL_1_check_uparams_sound (kernel/decl.kc, kernel/name.kc, D-UPARAMS):
--        check-uparams returns a value only when `us` is a list of ENC-1 names
--        with no duplicates (`List.Nodup`).
--   4. O_DECL_1_check_closed_sound (kernel/decl.kc, kernel/expr.kc, D-CLOSED):
--        check-closed returns a value on `encodeExpr e` only when `e` has no loose
--        bound variables (`e.bvarsBelow 0 = true`) and no free variables (`e.hasFVar = false`).
--   5. O_DECL_1_check_hint_sound (kernel/decl.kc, SPEC §7.3):
--        check-hint returns a value only when `hint` is `(NoHint)`, or `kind = DefK`
--        and `hint` is `(HintOpaque)`, `(HintAbbrev)`, or `(HintRegular n)` with `0 ≤ n`.
--   6. O_DECL_1_name_insert_union_sound (kernel/name.kc, ENC-7 / SPEC §9.5):
--        name-insert and name-union preserve strict `nameCmp` ordering (`StrictlySorted`)
--        and compute exact set insertion and union.
--   7. O_DECL_1_axioms_of_names_sound (kernel/decl.kc, ENC-7 / SPEC §9.5):
--        axioms-of-names preserves `StrictlySorted`, requires every name to exist in `env`,
--        and computes the exact transitive union of `constant-axioms`.
--   8. O_DECL_1_decl_height_sound (kernel/decl.kc, SPEC §7.3):
--        decl-height returns 0 for AxiomK/ThmK/OpaqueK, and `1 + maxHeight t cs 0`
--        over the DefK constants occurring in `v` for DefK with `(Some v)`.
--   9. O_DECL_1_check_kind_sound (kernel/decl.kc, D-AXIOM / D-DEF / D-THM / D-OPAQUE):
--        check-kind enforces `ensure-sort (infer s type)` for all kinds,
--        `∀ V, u.eval V = 0` (`Prop`) for ThmK (via O-LVL-1), and `value = Some v`
--        with `check-expr s v type` for DefK, ThmK, and OpaqueK; and `unfolds?` is
--        `(False)` for AxiomK and OpaqueK.
--  10. O_DECL_1_make_constant_sound (kernel/decl.kc, SPEC §7.3, §9.5, NATOP-VALID):
--        make-constant builds `(Constant name kind us type value h hint ax ok)` with
--        exact `decl-height`, exact strictly-sorted `decl-axioms` (containing `name`
--        for AxiomK), and `ok = (False)` for non-DefK or `(NatOff)` mode, else
--        `ok = natop-valid? env plain`.
--  11. O_DECL_1_check_declaration_sound (kernel/decl.kc, SPEC §7.1–§7.7, §9.5):
--        top-level soundness of `check-declaration` across `InductiveDecl`,
--        `QuotDecl`, and `Declaration` (AxiomK, DefK, ThmK, OpaqueK), preserving
--        ENC-5 (`t'.AVL`) and exact constant provenance.

import KCSlice
import O_LVL_1
import O_ENV_1
import O_SUB_1_2
import O_QUOT_1

namespace Lean4Lisp.Proofs.O_DECL_1

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.Slice Lean4Lisp.Proofs.O_LVL_2 Lean4Lisp.Proofs.O_LVL_1
open Lean4Lisp.Proofs.O_ENV_1 Lean4Lisp.Proofs.O_SUB_1_2 Lean4Lisp.Proofs.O_QUOT_1

/-! ### 1. Program lookup lemmas (by reflection on `Lean4Lisp.Kernel.prog`) -/

section Lookups
set_option maxRecDepth 4096

theorem lookup_name_insert : lookupProg prog "name-insert" = some fn_name_insert := rfl
theorem lookup_name_union : lookupProg prog "name-union" = some fn_name_union := rfl
theorem lookup_bvars_below_p : lookupProg prog "bvars-below?" = some fn_bvars_below_p := rfl
theorem lookup_has_fvar_p : lookupProg prog "has-fvar?" = some fn_has_fvar_p := rfl
theorem lookup_constants_of : lookupProg prog "constants-of" = some fn_constants_of := rfl
theorem lookup_expr_constants : lookupProg prog "expr-constants" = some fn_expr_constants := rfl
theorem lookup_constant_height : lookupProg prog "constant-height" = some fn_constant_height := rfl
theorem lookup_constant_axioms : lookupProg prog "constant-axioms" = some fn_constant_axioms := rfl
theorem lookup_definition_p : lookupProg prog "definition?" = some fn_definition_p := rfl
theorem lookup_unfolds_p : lookupProg prog "unfolds?" = some fn_unfolds_p := rfl
theorem lookup_check_uparams : lookupProg prog "check-uparams" = some fn_check_uparams := rfl
theorem lookup_check_closed : lookupProg prog "check-closed" = some fn_check_closed := rfl
theorem lookup_valid_hint_p : lookupProg prog "valid-hint?" = some fn_valid_hint_p := rfl
theorem lookup_check_hint : lookupProg prog "check-hint" = some fn_check_hint := rfl
theorem lookup_check_value : lookupProg prog "check-value" = some fn_check_value := rfl
theorem lookup_check_typed_value : lookupProg prog "check-typed-value" = some fn_check_typed_value := rfl
theorem lookup_check_kind : lookupProg prog "check-kind" = some fn_check_kind := rfl
theorem lookup_max_height : lookupProg prog "max-height" = some fn_max_height := rfl
theorem lookup_decl_height : lookupProg prog "decl-height" = some fn_decl_height := rfl
theorem lookup_axioms_of_names : lookupProg prog "axioms-of-names" = some fn_axioms_of_names := rfl
theorem lookup_decl_axioms : lookupProg prog "decl-axioms" = some fn_decl_axioms := rfl
theorem lookup_make_constant : lookupProg prog "make-constant" = some fn_make_constant := rfl
theorem lookup_check_declaration : lookupProg prog "check-declaration" = some fn_check_declaration := rfl

end Lookups

/-! ### 2. Big-step `Eval` & `MatchClause` inversion helpers -/

private theorem eval_var_inv {p : Prog} {env : Env} {x : String} {r : Result}
    (h : Eval p env (Expr.var x) r) :
    ∃ v, lookupEnv env x = some v ∧ r = Result.val v := by
  cases h with
  | var _ _ v hv => exact ⟨v, hv, rfl⟩

private theorem eval_var_eq {p : Prog} {env : Env} {x : String} {v w : Val}
    (h : Eval p env (Expr.var x) (Result.val w))
    (hl : lookupEnv env x = some v) : w = v := by
  rcases eval_var_inv h with ⟨v', hl', he⟩
  rw [hl] at hl'; injection hl' with hv; injection he with he'; rw [he', hv]

private theorem eval_int_inv {p : Prog} {env : Env} {n : Int} {r : Result}
    (h : Eval p env (Expr.int n) r) :
    r = Result.val (Val.int n) := by
  cases h; rfl

private theorem eval_con_inv {p : Prog} {env : Env} {tag : String} {args : List Expr} {r : Result}
    (h : Eval p env (Expr.con tag args) r) :
    ∃ vs, EvalList p env args vs ∧ r = Result.val (Val.con tag vs) := by
  cases h with
  | con _ _ _ vs hvs => exact ⟨vs, hvs, rfl⟩

private theorem eval_prim_inv {p : Prog} {env : Env} {op : String} {args : List Expr} {r : Result}
    (h : Eval p env (Expr.prim op args) r) :
    ∃ vs, EvalList p env args vs ∧ evalPrim op vs = r := by
  cases h with
  | prim _ _ _ vs _ hvs hp => exact ⟨vs, hvs, hp⟩

private theorem eval_global_inv {p : Prog} {env : Env} {g : String} {args : List Expr} {r : Result}
    (h : Eval p env (Expr.global g args) r) :
    ∃ vs d, EvalList p env args vs ∧ lookupProg p g = some d ∧
      d.params.length = vs.length ∧ Eval p (List.zip d.params vs) d.body r := by
  cases h with
  | global _ _ _ vs d _ hvs hlook hlen hbody => exact ⟨vs, d, hvs, hlook, hlen, hbody⟩

private theorem eval_letE_inv {p : Prog} {env : Env} {x : String} {e1 e2 : Expr} {r : Result}
    (h : Eval p env (Expr.letE x e1 e2) r) :
    ∃ v, Eval p env e1 (Result.val v) ∧ Eval p ((x, v) :: env) e2 r := by
  cases h with
  | letE _ _ _ _ v _ h1 h2 => exact ⟨v, h1, h2⟩

private theorem eval_matchE_inv {p : Prog} {env : Env} {scrut : Expr} {clauses : List Clause} {r : Result}
    (h : Eval p env (Expr.matchE scrut clauses) r) :
    ∃ v, Eval p env scrut (Result.val v) ∧ MatchClause p env v clauses r := by
  cases h with
  | matchE _ _ _ v _ hs hm => exact ⟨v, hs, hm⟩

private theorem eval_abort_val_false {p : Prog} {env : Env} {te pe : Expr} {v : Val}
    (h : Eval p env (Expr.abort te pe) (Result.val v)) : False := by
  cases h

private theorem evalList_nil_inv {p : Prog} {env : Env} {vs : List Val}
    (h : EvalList p env [] vs) : vs = [] := by
  cases h; rfl

private theorem evalList_cons_inv {p : Prog} {env : Env} {e : Expr} {es : List Expr} {vs : List Val}
    (h : EvalList p env (e :: es) vs) :
    ∃ v vs', vs = v :: vs' ∧ Eval p env e (Result.val v) ∧ EvalList p env es vs' := by
  cases h with
  | cons _ _ _ v vs' he hes => exact ⟨v, vs', rfl, he, hes⟩

private theorem evalList_1_inv {p : Prog} {env : Env} {e1 : Expr} {vs : List Val}
    (h : EvalList p env [e1] vs) :
    ∃ v1, vs = [v1] ∧ Eval p env e1 (Result.val v1) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rw [evalList_nil_inv hrest]
  exact ⟨v1, rfl, h1⟩

private theorem evalList_2_inv {p : Prog} {env : Env} {e1 e2 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2] vs) :
    ∃ v1 v2, vs = [v1, v2] ∧ Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rcases evalList_1_inv hrest with ⟨v2, rfl, h2⟩
  exact ⟨v1, v2, rfl, h1, h2⟩

private theorem evalList_3_inv {p : Prog} {env : Env} {e1 e2 e3 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3] vs) :
    ∃ v1 v2 v3, vs = [v1, v2, v3] ∧
      Eval p env e1 (Result.val v1) ∧
      Eval p env e2 (Result.val v2) ∧
      Eval p env e3 (Result.val v3) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rcases evalList_2_inv hrest with ⟨v2, v3, rfl, h2, h3⟩
  exact ⟨v1, v2, v3, rfl, h1, h2, h3⟩

private theorem evalList_4_inv {p : Prog} {env : Env} {e1 e2 e3 e4 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4] vs) :
    ∃ v1 v2 v3 v4, vs = [v1, v2, v3, v4] ∧
      Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧
      Eval p env e3 (Result.val v3) ∧ Eval p env e4 (Result.val v4) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rcases evalList_3_inv hrest with ⟨v2, v3, v4, rfl, h2, h3, h4⟩
  exact ⟨v1, v2, v3, v4, rfl, h1, h2, h3, h4⟩

private theorem evalList_5_inv {p : Prog} {env : Env} {e1 e2 e3 e4 e5 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4, e5] vs) :
    ∃ v1 v2 v3 v4 v5, vs = [v1, v2, v3, v4, v5] ∧
      Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧
      Eval p env e3 (Result.val v3) ∧ Eval p env e4 (Result.val v4) ∧
      Eval p env e5 (Result.val v5) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rcases evalList_4_inv hrest with ⟨v2, v3, v4, v5, rfl, h2, h3, h4, h5⟩
  exact ⟨v1, v2, v3, v4, v5, rfl, h1, h2, h3, h4, h5⟩

private theorem evalList_9_inv {p : Prog} {env : Env}
    {e1 e2 e3 e4 e5 e6 e7 e8 e9 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4, e5, e6, e7, e8, e9] vs) :
    ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, vs = [v1, v2, v3, v4, v5, v6, v7, v8, v9] ∧
      Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧
      Eval p env e3 (Result.val v3) ∧ Eval p env e4 (Result.val v4) ∧
      Eval p env e5 (Result.val v5) ∧ Eval p env e6 (Result.val v6) ∧
      Eval p env e7 (Result.val v7) ∧ Eval p env e8 (Result.val v8) ∧
      Eval p env e9 (Result.val v9) := by
  rcases evalList_cons_inv h with ⟨v1, r1, rfl, h1, hr1⟩
  rcases evalList_cons_inv hr1 with ⟨v2, r2, rfl, h2, hr2⟩
  rcases evalList_cons_inv hr2 with ⟨v3, r3, rfl, h3, hr3⟩
  rcases evalList_cons_inv hr3 with ⟨v4, r4, rfl, h4, hr4⟩
  rcases evalList_5_inv hr4 with ⟨v5, v6, v7, v8, v9, rfl, h5, h6, h7, h8, h9⟩
  exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem matchClause_con_hit {p : Prog} {env : Env} {tag : String} {vars : List String}
    {body : Expr} {rest : List Clause} {vargs : List Val} {r : Result}
    (hlen : vars.length = vargs.length)
    (h : MatchClause p env (Val.con tag vargs) (Clause.con tag vars body :: rest) r) :
    Eval p (List.zip vars vargs ++ env) body r := by
  cases h with
  | conHit _ _ _ _ _ _ _ _ heq _ hbody =>
    injection heq with _ hv; subst hv; exact hbody
  | conMiss _ _ _ _ _ _ _ hmiss _ =>
    exact absurd hlen (hmiss vargs rfl)

private theorem matchClause_con_miss {p : Prog} {env : Env} {t1 t2 : String} {vargs : List Val}
    {vars : List String} {body : Expr} {rest : List Clause} {r : Result}
    (hne : t1 ≠ t2)
    (h : MatchClause p env (Val.con t1 vargs) (Clause.con t2 vars body :: rest) r) :
    MatchClause p env (Val.con t1 vargs) rest r := by
  cases h with
  | conHit _ _ _ _ _ _ _ _ heq _ _ =>
    injection heq with ht; exact absurd ht hne
  | conMiss _ _ _ _ _ _ _ _ hrest => exact hrest

private theorem matchClause_default_inv {p : Prog} {env : Env} {v : Val} {body : Expr}
    {rest : List Clause} {r : Result}
    (h : MatchClause p env v (Clause.default body :: rest) r) :
    Eval p env body r := by
  cases h with
  | default _ _ _ _ _ hb => exact hb

private theorem matchClause_nil_false {p : Prog} {env : Env} {v : Val} {r : Result}
    (h : MatchClause p env v [] r) : False := by
  cases h

private theorem vargs_nil_of_len0 {vargs : List Val} (h : ([] : List String).length = vargs.length) :
    vargs = [] := by
  cases vargs with
  | nil => rfl
  | cons _ _ => simp at h

private theorem vargs_1_of_len1 {x : String} {vargs : List Val}
    (h : ([x] : List String).length = vargs.length) :
    ∃ v1, vargs = [v1] := by
  cases vargs with
  | nil => simp at h
  | cons v1 rest =>
    cases rest with
    | nil => exact ⟨v1, rfl⟩
    | cons _ _ => simp at h

private theorem vargs_2_of_len2 {x y : String} {vargs : List Val}
    (h : ([x, y] : List String).length = vargs.length) :
    ∃ v1 v2, vargs = [v1, v2] := by
  cases vargs with
  | nil => simp at h
  | cons v1 r1 =>
    cases r1 with
    | nil => simp at h
    | cons v2 r2 =>
      cases r2 with
      | nil => exact ⟨v1, v2, rfl⟩
      | cons _ _ => simp at h

private theorem vargs_9_of_len9 {a b c d e f g h1 i : String} {vargs : List Val}
    (h : ([a, b, c, d, e, f, g, h1, i] : List String).length = vargs.length) :
    ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, vargs = [v1, v2, v3, v4, v5, v6, v7, v8, v9] := by
  cases vargs with
  | nil => simp at h
  | cons v1 r1 =>
    cases r1 with
    | nil => simp at h
    | cons v2 r2 =>
      cases r2 with
      | nil => simp at h
      | cons v3 r3 =>
        cases r3 with
        | nil => simp at h
        | cons v4 r4 =>
          cases r4 with
          | nil => simp at h
          | cons v5 r5 =>
            cases r5 with
            | nil => simp at h
            | cons v6 r6 =>
              cases r6 with
              | nil => simp at h
              | cons v7 r7 =>
                cases r7 with
                | nil => simp at h
                | cons v8 r8 =>
                  cases r8 with
                  | nil => simp at h
                  | cons v9 r9 =>
                    cases r9 with
                    | nil => exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, rfl⟩
                    | cons _ _ => simp at h

private theorem eval_and_true_inv {p : Prog} {env : Env} {e1 e2 : Expr}
    (h : Eval p env
      (Expr.matchE e1 [Clause.con "True" [] e2, Clause.con "False" [] (Expr.con "False" [])])
      (Result.val (Val.con "True" []))) :
    Eval p env e1 (Result.val (Val.con "True" [])) ∧
    Eval p env e2 (Result.val (Val.con "True" [])) := by
  rcases eval_matchE_inv h with ⟨v1, hv1, hm1⟩
  cases hm1 with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rw [vargs_nil_of_len0 hlen] at heq; subst heq
    exact ⟨hv1, hb⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hb =>
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; simp at hr
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_or_false_inv {p : Prog} {env : Env} {e1 e2 : Expr}
    (h : Eval p env
      (Expr.matchE e1 [Clause.con "True" [] (Expr.con "True" []), Clause.con "False" [] e2])
      (Result.val (Val.con "False" []))) :
    Eval p env e1 (Result.val (Val.con "False" [])) ∧
    Eval p env e2 (Result.val (Val.con "False" [])) := by
  rcases eval_matchE_inv h with ⟨v1, hv1, hm1⟩
  cases hm1 with
  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; simp at hr
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact ⟨hv1, hb⟩
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

/-! ### 3. Mathematical domain for declarations, hints, closedness, heights, and ENC-7 sets -/

/-- The four plain declaration kinds (`kernel/env.kc`). -/
inductive MPlainKind where
  | axiomK
  | defK
  | thmK
  | opaqueK
  deriving DecidableEq

def encodePlainKind : MPlainKind → Val
  | .axiomK  => Val.con "AxiomK" []
  | .defK    => Val.con "DefK" []
  | .thmK    => Val.con "ThmK" []
  | .opaqueK => Val.con "OpaqueK" []

/-- Encoding of a list of `MName`s as a KC list. -/
def encodeNameList : List MName → Val
  | [] => Val.con "Nil" []
  | n :: ns => Val.con "Cons" [encodeName n, encodeNameList ns]

/-- Injectivity of `encodeIntList`. -/
private theorem encodeIntList_inj : ∀ {xs ys : List Int},
    encodeIntList xs = encodeIntList ys → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [encodeIntList] at h
      injection h with _ ha; injection ha with hxy htl
      injection hxy with hxy'; injection htl with htl'
      rw [hxy', encodeIntList_inj htl']
  | [], _ :: _, h => by simp [encodeIntList] at h
  | _ :: _, [], h => by simp [encodeIntList] at h

/-- Injectivity of `encodeName`. -/
private theorem encodeName_inj : ∀ {a b : MName},
    encodeName a = encodeName b → a = b
  | .anon, .anon, _ => rfl
  | .str p cs, .str q ds, h => by
      simp only [encodeName] at h
      injection h with _ ha; injection ha with hpq hcs; injection hcs with hcs'
      rw [encodeName_inj hpq, encodeIntList_inj hcs']
  | .num p k, .num q j, h => by
      simp only [encodeName] at h
      injection h with _ ha; injection ha with hpq hkj
      injection hkj with hkj'; injection hkj' with hkj''
      rw [encodeName_inj hpq, hkj'']
  | .ext a, .ext b, h => by
      simp only [encodeName] at h
      injection h with _ ha; injection ha with hab
      rw [encodeName_inj hab]
  | .anon, .str _ _, h | .anon, .num _ _, h | .anon, .ext _, h
  | .str _ _, .anon, h | .str _ _, .num _ _, h | .str _ _, .ext _, h
  | .num _ _, .anon, h | .num _ _, .str _ _, h | .num _ _, .ext _, h
  | .ext _, .anon, h | .ext _, .str _ _, h | .ext _, .num _ _, h => by
      simp [encodeName] at h

/-- Injectivity of `encodeNameList`. -/
private theorem encodeNameList_inj : ∀ {xs ys : List MName},
    encodeNameList xs = encodeNameList ys → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [encodeNameList] at h
      injection h with _ ha; injection ha with hxy htl; injection htl with htl'
      rw [encodeName_inj hxy, encodeNameList_inj htl']
  | [], _ :: _, h => by simp [encodeNameList] at h
  | _ :: _, [], h => by simp [encodeNameList] at h

/-- Strict total order relation on `MName` (`nameCmp a b = .lt`). -/
def nameLt (a b : MName) : Prop := nameCmp a b = .lt

/-- ENC-7: a list of names/extension IDs strictly increasing in `nameCmp` order. -/
inductive StrictlySorted : List MName → Prop where
  | nil : StrictlySorted []
  | single (x : MName) : StrictlySorted [x]
  | cons {x y : MName} {rest : List MName} :
      nameLt x y → StrictlySorted (y :: rest) → StrictlySorted (x :: y :: rest)

/-- Every element in `xs` is strictly greater than `x` in `nameCmp` order. -/
private theorem strictlySorted_head_lt {x : MName} {xs : List MName}
    (hs : StrictlySorted (x :: xs)) : ∀ y ∈ xs, nameLt x y := by
  induction xs generalizing x with
  | nil => intro _ hy; cases hy
  | cons y rest ih =>
    cases hs with
    | cons hxy hrest =>
      intro z hz
      cases hz with
      | head => exact hxy
      | tail _ hmem => exact nameCmp_trans hxy (ih hrest z hmem)

private theorem strictlySorted_tail {x : MName} {xs : List MName}
    (hs : StrictlySorted (x :: xs)) : StrictlySorted xs := by
  cases hs with
  | single => exact .nil
  | cons _ hrest => exact hrest

private theorem strictlySorted_cons_of_lt {x : MName} {xs : List MName}
    (hxs : StrictlySorted xs) (hlt : ∀ y ∈ xs, nameLt x y) :
    StrictlySorted (x :: xs) := by
  cases xs with
  | nil => exact .single x
  | cons y rest => exact .cons (hlt y (List.Mem.head _)) hxs

/-- Mathematical `has-fvar?`: whether any `(FVar k)` occurs in `e`. -/
def exprHasFVar : MExpr → Bool
  | .fvar _      => true
  | .app f a     => exprHasFVar f || exprHasFVar a
  | .lam d b     => exprHasFVar d || exprHasFVar b
  | .pi d b      => exprHasFVar d || exprHasFVar b
  | .letE t x b  => exprHasFVar t || (exprHasFVar x || exprHasFVar b)
  | .proj _ _ x  => exprHasFVar x
  | _            => false

/-- D-CLOSED: no loose bound variables and no free variables. -/
def ExprClosed (e : MExpr) : Prop :=
  e.bvarsBelow 0 = true ∧ exprHasFVar e = false

/-- D-UPARAMS: a list of ENC-1 names with no duplicates. -/
def UParamsOk (us : Val) : Prop :=
  ∃ ns : List Val, us = encodeValList ns ∧ (∀ u ∈ ns, IsEnc1Name u) ∧ ns.Nodup

/-- Valid reducibility hint shape (`valid-hint?`, SPEC §7.3). -/
def ValidHintShape (hint : Val) : Prop :=
  hint = Val.con "NoHint" [] ∨
  hint = Val.con "HintOpaque" [] ∨
  hint = Val.con "HintAbbrev" [] ∨
  ∃ n : Int, hint = Val.con "HintRegular" [Val.int n] ∧ 0 ≤ n

/-- Valid reducibility hint for a declaration kind (`check-hint`, SPEC §7.3). -/
def ValidHint (kind hint : Val) : Prop :=
  ValidHintShape hint ∧ (hint ≠ Val.con "NoHint" [] → kind = Val.con "DefK" [])

/-- Constant `c` in `t` at `n` has `constant-axioms = encodeNameList ax` with `StrictlySorted ax`. -/
def EnvAxiomsEnc7 (t : MTree) : Prop :=
  ∀ (n : MName) (c : Val), t.lookup n = some c →
    ∃ (cn ck cus cty cv ch chint cok : Val) (ax : List MName),
      c = Val.con "Constant" [cn, ck, cus, cty, cv, ch, chint, encodeNameList ax, cok] ∧
      StrictlySorted ax

/-- Extract the axiom list of constant `n` in `t`. -/
def ConstantHasAxioms (t : MTree) (n : MName) (ax : List MName) : Prop :=
  ∃ (cn ck cus cty cv ch chint cok : Val),
    t.lookup n = some (Val.con "Constant"
      [cn, ck, cus, cty, cv, ch, chint, encodeNameList ax, cok])

/-- Extract the definitional height contribution of `n` in `t` (SPEC §7.3):
    `h` if `n` is a `DefK` constant with integer height `h`, else `acc` unchanged. -/
def defHeightStep (t : MTree) (n : MName) (acc : Int) : Int → Prop := fun acc' =>
  match t.lookup n with
  | none => acc' = acc
  | some c =>
    (∃ (cn cus cty cv chint cax cok : Val) (h : Int),
      c = Val.con "Constant" [cn, Val.con "DefK" [], cus, cty, cv, Val.int h, chint, cax, cok] ∧
      acc' = if acc < h then h else acc) ∨
    (∃ (cn ck cus cty cv ch chint cax cok : Val),
      c = Val.con "Constant" [cn, ck, cus, cty, cv, ch, chint, cax, cok] ∧
      ck ≠ Val.con "DefK" [] ∧
      acc' = acc)

/-- Relational specification of `max-height env names acc` (SPEC §7.3). -/
inductive MaxHeightRel (t : MTree) : List MName → Int → Int → Prop where
  | nil (acc : Int) : MaxHeightRel t [] acc acc
  | cons {n : MName} {rest : List MName} {acc acc1 out : Int} :
      defHeightStep t n acc acc1 →
      MaxHeightRel t rest acc1 out →
      MaxHeightRel t (n :: rest) acc out

/-- Mathematical predicate: every `Const c ls` inside `e` carries an encoded `MName`. -/
def ExprAllConstNames : MExpr → Prop
  | .const c _   => ∃ n : MName, c = encodeName n
  | .app f a     => ExprAllConstNames f ∧ ExprAllConstNames a
  | .lam d b     => ExprAllConstNames d ∧ ExprAllConstNames b
  | .pi d b      => ExprAllConstNames d ∧ ExprAllConstNames b
  | .letE t x b  => ExprAllConstNames t ∧ ExprAllConstNames x ∧ ExprAllConstNames b
  | .proj _ _ x  => ExprAllConstNames x
  | _            => True

/-- Mathematical predicate: constant `n` occurs in `e`. -/
def ExprHasConst (n : MName) : MExpr → Prop
  | .const c _   => c = encodeName n
  | .app f a     => ExprHasConst n f ∨ ExprHasConst n a
  | .lam d b     => ExprHasConst n d ∨ ExprHasConst n b
  | .pi d b      => ExprHasConst n d ∨ ExprHasConst n b
  | .letE t x b  => ExprHasConst n t ∨ ExprHasConst n x ∨ ExprHasConst n b
  | .proj _ _ x  => ExprHasConst n x
  | _            => False

/-- Exact typing premises enforced by `check-kind` for each plain declaration kind. -/
def CheckKindPremises (p : Prog) (s ty val : Val) : MPlainKind → Prop
  | .axiomK =>
      ∃ u : Val,
        Eval p [("s", s), ("type", ty)]
          (Expr.global "ensure-sort" [Expr.var "s", Expr.global "infer" [Expr.var "s", Expr.var "type"]])
          (Result.val u)
  | .defK =>
      (∃ u : Val,
        Eval p [("s", s), ("type", ty)]
          (Expr.global "ensure-sort" [Expr.var "s", Expr.global "infer" [Expr.var "s", Expr.var "type"]])
          (Result.val u)) ∧
      (∃ v rv : Val,
        val = Val.con "Some" [v] ∧
        Eval p [("s", s), ("type", ty), ("v", v)]
          (Expr.global "check-expr" [Expr.var "s", Expr.var "v", Expr.var "type"])
          (Result.val rv))
  | .opaqueK =>
      (∃ u : Val,
        Eval p [("s", s), ("type", ty)]
          (Expr.global "ensure-sort" [Expr.var "s", Expr.global "infer" [Expr.var "s", Expr.var "type"]])
          (Result.val u)) ∧
      (∃ v rv : Val,
        val = Val.con "Some" [v] ∧
        Eval p [("s", s), ("type", ty), ("v", v)]
          (Expr.global "check-expr" [Expr.var "s", Expr.var "v", Expr.var "type"])
          (Result.val rv))
  | .thmK =>
      (∃ u : Val,
        Eval p [("s", s), ("type", ty)]
          (Expr.global "ensure-sort" [Expr.var "s", Expr.global "infer" [Expr.var "s", Expr.var "type"]])
          (Result.val u) ∧
        Eval p [("a", u), ("b", Val.con "Zero" [])] fn_level_equiv.body
          (Result.val (Val.con "True" [])) ∧
        (∀ ul : MLevel, u = encodeLevel ul → ∀ V, ul.eval V = 0)) ∧
      (∃ v rv : Val,
        val = Val.con "Some" [v] ∧
        Eval p [("s", s), ("type", ty), ("v", v)]
          (Expr.global "check-expr" [Expr.var "s", Expr.var "v", Expr.var "type"])
          (Result.val rv))

/-! ### 4. Modular `DeclProg p` interface and `KCSlice` instantiation -/

/-- Any KC program extending the `KCSlice` declaration/name/expr/env/level fragment
    and satisfying the discharged `O-ENV-1` and `O-LVL-1` contracts. -/
structure DeclProg (p : Prog) : Prop where
  l_not               : lookupProg p "not" = some fn_not
  l_member_p          : lookupProg p "member?" = some fn_member_p
  l_codepoints_p      : lookupProg p "codepoints?" = some fn_codepoints_p
  l_name_p            : lookupProg p "name?" = some fn_name_p
  l_distinct_p        : lookupProg p "distinct?" = some fn_distinct_p
  l_name_list_p       : lookupProg p "name-list?" = some fn_name_list_p
  l_name_compare      : lookupProg p "name-compare" = some fn_name_compare
  l_name_insert       : lookupProg p "name-insert" = some fn_name_insert
  l_name_union        : lookupProg p "name-union" = some fn_name_union
  l_int_max           : lookupProg p "int-max" = some fn_int_max
  l_bvar_range        : lookupProg p "bvar-range" = some fn_bvar_range
  l_bvars_below_p     : lookupProg p "bvars-below?" = some fn_bvars_below_p
  l_has_fvar_p        : lookupProg p "has-fvar?" = some fn_has_fvar_p
  l_constants_of      : lookupProg p "constants-of" = some fn_constants_of
  l_expr_constants    : lookupProg p "expr-constants" = some fn_expr_constants
  l_env_lookup        : lookupProg p "env-lookup" = some fn_env_lookup
  l_env_insert        : lookupProg p "env-insert" = some fn_env_insert
  l_env_mode          : lookupProg p "env-mode" = some fn_env_mode
  l_constant_kind     : lookupProg p "constant-kind" = some fn_constant_kind
  l_constant_height   : lookupProg p "constant-height" = some fn_constant_height
  l_constant_axioms   : lookupProg p "constant-axioms" = some fn_constant_axioms
  l_definition_p      : lookupProg p "definition?" = some fn_definition_p
  l_unfolds_p         : lookupProg p "unfolds?" = some fn_unfolds_p
  l_level_equiv       : lookupProg p "level-equiv" = some fn_level_equiv
  l_check_fresh       : lookupProg p "check-fresh" = some fn_check_fresh
  l_check_uparams     : lookupProg p "check-uparams" = some fn_check_uparams
  l_check_closed      : lookupProg p "check-closed" = some fn_check_closed
  l_valid_hint_p      : lookupProg p "valid-hint?" = some fn_valid_hint_p
  l_check_hint        : lookupProg p "check-hint" = some fn_check_hint
  l_check_value       : lookupProg p "check-value" = some fn_check_value
  l_check_typed_value : lookupProg p "check-typed-value" = some fn_check_typed_value
  l_check_kind        : lookupProg p "check-kind" = some fn_check_kind
  l_max_height        : lookupProg p "max-height" = some fn_max_height
  l_decl_height       : lookupProg p "decl-height" = some fn_decl_height
  l_axioms_of_names   : lookupProg p "axioms-of-names" = some fn_axioms_of_names
  l_decl_axioms       : lookupProg p "decl-axioms" = some fn_decl_axioms
  l_make_constant     : lookupProg p "make-constant" = some fn_make_constant
  l_check_declaration : lookupProg p "check-declaration" = some fn_check_declaration
  nameCompareSound    : ∀ (a b : MName) (r : Val),
      Eval p [("a", encodeName a), ("b", encodeName b)]
        fn_name_compare.body (Result.val r) →
      r = encodeOrd (nameCmp a b)
  envLookupSound      : ∀ (t : MTree) (m : Val) (name : MName) (r : Val),
      Eval p [("env", encodeEnv t m), ("name", encodeName name)]
        fn_env_lookup.body (Result.val r) →
      r = encodeOption (t.lookup name)
  envInsertSound      : ∀ (t : MTree) (m c env' : Val) (name : MName),
      t.AVL → t.lookup name = none →
      Eval p [("env", encodeEnv t m), ("name", encodeName name), ("c", c)]
        fn_env_insert.body (Result.val env') →
      ∃ t' : MTree,
        env' = encodeEnv t' m ∧ t'.AVL ∧ t'.lookup name = some c ∧
        (∀ other, other ≠ name → t'.lookup other = t.lookup other)
  levelEquivZeroSound : ∀ (u : MLevel),
      Eval p [("a", encodeLevel u), ("b", Val.con "Zero" [])]
        fn_level_equiv.body (Result.val (Val.con "True" [])) →
      ∀ V, u.eval V = 0

private theorem env_lookup_sound_KCSlice (t : MTree) (m : Val) (name : MName) (r : Val)
    (hl : Eval prog [("env", encodeEnv t m), ("name", encodeName name)]
      fn_env_lookup.body (Result.val r)) :
    r = encodeOption (t.lookup name) :=
  quotProg_KCSlice.envLookupSound t m name r hl

/-- `Lean4Lisp.Kernel.prog` (KCSlice) satisfies `DeclProg`. -/
theorem declProg_KCSlice : DeclProg prog where
  l_not               := lookup_not
  l_member_p          := lookup_member_p
  l_codepoints_p      := lookup_codepoints_p
  l_name_p            := lookup_name_p
  l_distinct_p        := lookup_distinct_p
  l_name_list_p       := lookup_name_list_p
  l_name_compare      := lookup_name_compare
  l_name_insert       := lookup_name_insert
  l_name_union        := lookup_name_union
  l_int_max           := O_ENV_1.lookup_int_max
  l_bvar_range        := O_SUB_3.lookup_bvar_range
  l_bvars_below_p     := lookup_bvars_below_p
  l_has_fvar_p        := lookup_has_fvar_p
  l_constants_of      := lookup_constants_of
  l_expr_constants    := lookup_expr_constants
  l_env_lookup        := lookup_env_lookup
  l_env_insert        := lookup_env_insert
  l_env_mode          := lookup_env_mode
  l_constant_kind     := lookup_constant_kind
  l_constant_height   := lookup_constant_height
  l_constant_axioms   := lookup_constant_axioms
  l_definition_p      := lookup_definition_p
  l_unfolds_p         := lookup_unfolds_p
  l_level_equiv       := lookup_level_equiv
  l_check_fresh       := lookup_check_fresh
  l_check_uparams     := lookup_check_uparams
  l_check_closed      := lookup_check_closed
  l_valid_hint_p      := lookup_valid_hint_p
  l_check_hint        := lookup_check_hint
  l_check_value       := lookup_check_value
  l_check_typed_value := lookup_check_typed_value
  l_check_kind        := lookup_check_kind
  l_max_height        := lookup_max_height
  l_decl_height       := lookup_decl_height
  l_axioms_of_names   := lookup_axioms_of_names
  l_decl_axioms       := lookup_decl_axioms
  l_make_constant     := lookup_make_constant
  l_check_declaration := lookup_check_declaration
  nameCompareSound    := fun a b _ h => eval_name_compare_inv a b h
  envLookupSound      := env_lookup_sound_KCSlice
  envInsertSound      := O_ENV_1_env_insert_sound
  levelEquivZeroSound := fun u h V => by
    have h0 := O_LVL_1_level_equiv_sound u .zero h V
    simpa [MLevel.eval] using h0

/-! ### 5. Small helper inversions (`not`, `int-max`, accessors, guards) -/

private theorem eval_not_inv {p : Prog} {v r : Val}
    (h : Eval p [("b", v)] fn_not.body (Result.val r)) :
    (v = Val.con "True" [] ∧ r = Val.con "False" []) ∨
    (v = Val.con "False" [] ∧ r = Val.con "True" []) := by
  unfold fn_not at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩
  cases eval_var_eq hvb rfl
  cases hmb with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rw [vargs_nil_of_len0 hlen] at heq; subst heq
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
    exact Or.inl ⟨rfl, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hmb2 =>
    cases hmb2 with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
      exact Or.inr ⟨rfl, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ hmb3 => exact absurd hmb3 matchClause_nil_false

private theorem eval_guard_not_abort_inv {p : Prog} (hp : DeclProg p)
    {env : Env} {condE tagE msgE restE : Expr} {r : Val}
    (h : Eval p env
      (Expr.matchE (Expr.global "not" [condE])
        [Clause.con "True" [] (Expr.abort tagE msgE),
         Clause.con "False" [] restE])
      (Result.val r)) :
    Eval p env condE (Result.val (Val.con "True" [])) ∧
    Eval p env restE (Result.val r) := by
  rcases eval_matchE_inv h with ⟨vn, hvn, hmn⟩
  rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
  rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
  rcases evalList_1_inv hnvs with ⟨vc, rfl, hvc⟩
  rcases eval_not_inv hnbody with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hmn2 := matchClause_con_miss (by decide) hmn
    exact ⟨hvc, matchClause_con_hit rfl hmn2⟩
  · have hb := matchClause_con_hit rfl hmn
    exact absurd hb eval_abort_val_false

private theorem eval_guard_abort_inv {p : Prog}
    {env : Env} {condE tagE msgE restE : Expr} {r : Val}
    (h : Eval p env
      (Expr.matchE condE
        [Clause.con "True" [] (Expr.abort tagE msgE),
         Clause.con "False" [] restE])
      (Result.val r)) :
    Eval p env condE (Result.val (Val.con "False" [])) ∧
    Eval p env restE (Result.val r) := by
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
  cases hmc with
  | conHit _ _ _ _ _ _ _ _ _ _ hb => exact absurd hb eval_abort_val_false
  | conMiss _ _ _ _ _ _ _ _ hmc2 =>
    cases hmc2 with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact ⟨hvc, hb⟩
    | conMiss _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClause_nil_false

private theorem eval_int_max_inv {p : Prog} {a b : Int} {r : Val}
    (h : Eval p [("a", Val.int a), ("b", Val.int b)] fn_int_max.body (Result.val r)) :
    r = Val.int (if a < b then b else a) := by
  unfold fn_int_max at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
  rcases eval_prim_inv hvc with ⟨vs, hvs, hp⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl
  simp only [evalPrim] at hp
  injection hp with hvc_eq; subst hvc_eq
  by_cases hlt : a < b
  · simp only [hlt, decide_true, boolVal] at hmc ⊢
    have hb := matchClause_con_hit rfl hmc
    exact eval_var_eq hb rfl
  · simp only [hlt, decide_false, boolVal] at hmc ⊢
    have hmc2 := matchClause_con_miss (by decide) hmc
    have hb := matchClause_con_hit rfl hmc2
    exact eval_var_eq hb rfl

private theorem eval_constant_kind_inv {p : Prog} {c r : Val}
    (h : Eval p [("c", c)] fn_constant_kind.body (Result.val r)) :
    ∃ cn cus cty cv ch chint cax cok,
      c = Val.con "Constant" [cn, r, cus, cty, cv, ch, chint, cax, cok] := by
  unfold fn_constant_kind at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
  cases eval_var_eq hvc rfl
  cases hmc with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rcases vargs_9_of_len9 hlen with ⟨n, k, us, ty, v, ch, hint, ax, ok, rfl⟩
    subst heq
    cases eval_var_eq hb rfl
    exact ⟨n, us, ty, v, ch, hint, ax, ok, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hmc2 => exact absurd hmc2 matchClause_nil_false

private theorem eval_constant_height_inv {p : Prog} {c r : Val}
    (h : Eval p [("c", c)] fn_constant_height.body (Result.val r)) :
    ∃ cn ck cus cty cv chint cax cok,
      c = Val.con "Constant" [cn, ck, cus, cty, cv, r, chint, cax, cok] := by
  unfold fn_constant_height at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
  cases eval_var_eq hvc rfl
  cases hmc with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rcases vargs_9_of_len9 hlen with ⟨n, k, us, ty, v, ch, hint, ax, ok, rfl⟩
    subst heq
    cases eval_var_eq hb rfl
    exact ⟨n, k, us, ty, v, hint, ax, ok, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hmc2 => exact absurd hmc2 matchClause_nil_false

private theorem eval_constant_axioms_inv {p : Prog} {c r : Val}
    (h : Eval p [("c", c)] fn_constant_axioms.body (Result.val r)) :
    ∃ cn ck cus cty cv ch chint cok,
      c = Val.con "Constant" [cn, ck, cus, cty, cv, ch, chint, r, cok] := by
  unfold fn_constant_axioms at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
  cases eval_var_eq hvc rfl
  cases hmc with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rcases vargs_9_of_len9 hlen with ⟨n, k, us, ty, v, ch, hint, ax, ok, rfl⟩
    subst heq
    cases eval_var_eq hb rfl
    exact ⟨n, k, us, ty, v, ch, hint, ok, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hmc2 => exact absurd hmc2 matchClause_nil_false

private theorem eval_env_mode_inv {p : Prog} {t : MTree} {m r : Val}
    (h : Eval p [("env", encodeEnv t m)] fn_env_mode.body (Result.val r)) :
    r = m := by
  unfold fn_env_mode at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
  cases eval_var_eq hve rfl
  have hb := matchClause_con_hit rfl hme
  exact eval_var_eq hb rfl

private theorem eval_definition_p_inv {p : Prog} (hp : DeclProg p) {c r : Val}
    (h : Eval p [("c", c)] fn_definition_p.body (Result.val r)) :
    ∃ cn ck cus cty cv ch chint cax cok,
      c = Val.con "Constant" [cn, ck, cus, cty, cv, ch, chint, cax, cok] ∧
      ((ck = Val.con "DefK" [] ∧ r = Val.con "True" []) ∨
       (ck ≠ Val.con "DefK" [] ∧ r = Val.con "False" [])) := by
  unfold fn_definition_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vk, hvk, hmk⟩
  rcases eval_global_inv hvk with ⟨kvs, kd, hkvs, hklook, _, hkbody⟩
  rw [hp.l_constant_kind] at hklook; injection hklook with hkd; subst hkd
  rcases evalList_1_inv hkvs with ⟨kc, rfl, hkc⟩
  cases eval_var_eq hkc rfl
  rcases eval_constant_kind_inv hkbody with ⟨cn, cus, cty, cv, ch, chint, cax, cok, rfl⟩
  cases hmk with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rw [vargs_nil_of_len0 hlen] at heq; subst heq
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
    exact ⟨cn, Val.con "DefK" [], cus, cty, cv, ch, chint, cax, cok, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | conMiss _ _ _ _ _ _ _ hmiss hmk2 =>
    have hne : vk ≠ Val.con "DefK" [] := by
      intro heq; exact hmiss [] heq rfl
    have hb := matchClause_default_inv hmk2
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
    exact ⟨cn, vk, cus, cty, cv, ch, chint, cax, cok, rfl, Or.inr ⟨hne, rfl⟩⟩

private theorem eval_unfolds_p_false_of_non_unfold {p : Prog} (hp : DeclProg p)
    {cn ck cus cty cv ch chint cax cok r : Val}
    (hne1 : ck ≠ Val.con "DefK" []) (hne2 : ck ≠ Val.con "ThmK" [])
    (h : Eval p [("c", Val.con "Constant" [cn, ck, cus, cty, cv, ch, chint, cax, cok])]
      fn_unfolds_p.body (Result.val r)) :
    r = Val.con "False" [] := by
  unfold fn_unfolds_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vk, hvk, hmk⟩
  rcases eval_global_inv hvk with ⟨kvs, kd, hkvs, hklook, _, hkbody⟩
  rw [hp.l_constant_kind] at hklook; injection hklook with hkd; subst hkd
  rcases evalList_1_inv hkvs with ⟨kc, rfl, hkc⟩
  cases eval_var_eq hkc rfl
  rcases eval_constant_kind_inv hkbody with ⟨_, _, _, _, _, _, _, _, hceq⟩
  injection hceq with _ hargs; injection hargs with _ h2; injection h2 with hvk_eq _
  subst hvk_eq
  cases hmk with
  | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
    rw [vargs_nil_of_len0 hlen] at heq; exact absurd heq hne1
  | conMiss _ _ _ _ _ _ _ _ hmk2 =>
    cases hmk2 with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_nil_of_len0 hlen] at heq; exact absurd heq hne2
    | conMiss _ _ _ _ _ _ _ _ hmk3 =>
      have hb := matchClause_default_inv hmk3
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr

/-! ### 6. D-FRESH (`check-fresh`) -/

theorem eval_check_fresh_inv {p : Prog} (hp : DeclProg p)
    (t : MTree) (m : Val) (name : MName) {r : Val}
    (h : Eval p [("env", encodeEnv t m), ("name", encodeName name)]
      fn_check_fresh.body (Result.val r)) :
    t.lookup name = none ∧ r = Val.con "True" [] := by
  unfold fn_check_fresh at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vl, hvl, hml⟩
  rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [hp.l_env_lookup] at hllook; injection hllook with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨le, ln, rfl, hle, hln⟩
  cases eval_var_eq hle rfl; cases eval_var_eq hln rfl
  have hlook := hp.envLookupSound t m name vl hlbody
  subst hlook
  cases htl : t.lookup name with
  | none =>
    rw [htl] at hml; simp only [encodeOption] at hml
    have hb := matchClause_con_hit rfl hml
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hr'; subst hr'
    exact ⟨rfl, rfl⟩
  | some c =>
    rw [htl] at hml; simp only [encodeOption] at hml
    have hml2 := matchClause_con_miss (by decide) hml
    have hb := matchClause_con_hit rfl hml2
    exact absurd hb eval_abort_val_false

/-! ### 7. D-UPARAMS (`codepoints?`, `name?`, `name-list?`, `member?`, `distinct?`, `check-uparams`) -/

private theorem eval_codepoints_p_sound_aux {p : Prog} (hp : DeclProg p) :
    ∀ (n : Nat) (v : Val), valSize v ≤ n →
      Eval p [("v", v)] fn_codepoints_p.body (Result.val (Val.con "True" [])) →
      ∃ cs : List Int, v = encodeIntList cs := by
  intro n
  induction n with
  | zero =>
    intro v hsz
    cases v <;> simp [valSize] at hsz
  | succ n ih =>
    intro v hsz h
    unfold fn_codepoints_p at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vv, hvv, hmv⟩
    cases eval_var_eq hvv rfl
    cases hmv with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact ⟨[], rfl⟩
    | conMiss _ _ _ _ _ _ _ _ hmv2 =>
      cases hmv2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vc, vrest, rfl⟩
        subst heq
        rcases eval_and_true_inv hb with ⟨hint, hrest⟩
        rcases eval_prim_inv hint with ⟨ivs, hivs, hip⟩
        rcases evalList_1_inv hivs with ⟨vi, rfl, hvi⟩
        cases eval_var_eq hvi rfl
        cases vc with
        | con _ _ => simp [evalPrim, boolVal] at hip
        | closure _ _ _ => simp [evalPrim, boolVal] at hip
        | int k =>
          rcases eval_global_inv hrest with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [hp.l_codepoints_p] at hrlook; injection hrlook with hrd; subst hrd
          rcases evalList_1_inv hrvs with ⟨vr, rfl, hvr⟩
          cases eval_var_eq hvr rfl
          have hsz_rest : valSize vrest ≤ n := by
            simp only [valSize, valListSize] at hsz; omega
          rcases ih vrest hsz_rest hrbody with ⟨cs, rfl⟩
          exact ⟨k :: cs, rfl⟩
      | conMiss _ _ _ _ _ _ _ _ hmv3 =>
        have hb := matchClause_default_inv hmv3
        rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
        rw [evalList_nil_inv hvs] at hr; simp at hr

private theorem eval_name_p_sound_aux {p : Prog} (hp : DeclProg p) :
    ∀ (n : Nat) (v : Val), valSize v ≤ n →
      Eval p [("v", v)] fn_name_p.body (Result.val (Val.con "True" [])) →
      IsEnc1Name v := by
  intro n
  induction n with
  | zero =>
    intro v hsz
    cases v <;> simp [valSize] at hsz
  | succ n ih =>
    intro v hsz h
    unfold fn_name_p at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vv, hvv, hmv⟩
    cases eval_var_eq hvv rfl
    cases hmv with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact .anon
    | conMiss _ _ _ _ _ _ _ _ hmv2 =>
      cases hmv2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vp, vcs, rfl⟩
        subst heq
        rcases eval_and_true_inv hb with ⟨hcp, hnp⟩
        rcases eval_global_inv hcp with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
        rw [hp.l_codepoints_p] at hclook; injection hclook with hcd; subst hcd
        rcases evalList_1_inv hcvs with ⟨vc, rfl, hvc⟩
        cases eval_var_eq hvc rfl
        rcases eval_codepoints_p_sound_aux hp (valSize vcs) vcs (Nat.le_refl _) hcbody with ⟨cs, rfl⟩
        rcases eval_global_inv hnp with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
        rw [hp.l_name_p] at hnlook; injection hnlook with hnd; subst hnd
        rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
        cases eval_var_eq hvn rfl
        have hsz_p : valSize vp ≤ n := by
          simp only [valSize, valListSize] at hsz; omega
        exact .str (ih vp hsz_p hnbody)
      | conMiss _ _ _ _ _ _ _ _ hmv3 =>
        cases hmv3 with
        | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_2_of_len2 hlen with ⟨vp, vk, rfl⟩
          subst heq
          rcases eval_and_true_inv hb with ⟨hint, hrest⟩
          rcases eval_prim_inv hint with ⟨ivs, hivs, hip⟩
          rcases evalList_1_inv hivs with ⟨vi, rfl, hvi⟩
          cases eval_var_eq hvi rfl
          cases vk with
          | con _ _ => simp [evalPrim, boolVal] at hip
          | closure _ _ _ => simp [evalPrim, boolVal] at hip
          | int k =>
            rcases eval_and_true_inv hrest with ⟨hge0, hnp⟩
            rcases eval_global_inv hge0 with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
            rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
            rcases evalList_1_inv hnvs with ⟨vlt, rfl, hvlt⟩
            rcases eval_not_inv hnbody with ⟨_, hcontra⟩ | ⟨rfl, _⟩
            · simp at hcontra
            · rcases eval_prim_inv hvlt with ⟨lvs, hlvs, hlp⟩
              rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
              cases eval_var_eq hl1 rfl
              have := eval_int_inv hl2; injection this with hl2'; subst hl2'
              simp only [evalPrim] at hlp
              have hk0 : 0 ≤ k := by
                by_cases hlt : k < 0
                · simp [hlt, boolVal] at hlp
                · omega
              rcases eval_global_inv hnp with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
              rw [hp.l_name_p] at hplook; injection hplook with hpd; subst hpd
              rcases evalList_1_inv hpvs with ⟨vp', rfl, hvp'⟩
              cases eval_var_eq hvp' rfl
              have hsz_p : valSize vp ≤ n := by
                simp only [valSize, valListSize] at hsz; omega
              exact .num hk0 (ih vp hsz_p hpbody)
        | conMiss _ _ _ _ _ _ _ _ hmv4 =>
          have hb := matchClause_default_inv hmv4
          rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
          rw [evalList_nil_inv hvs] at hr; simp at hr

private theorem eval_name_list_p_sound_aux {p : Prog} (hp : DeclProg p) :
    ∀ (n : Nat) (v : Val), valSize v ≤ n →
      Eval p [("v", v)] fn_name_list_p.body (Result.val (Val.con "True" [])) →
      ∃ ns : List Val, v = encodeValList ns ∧ ∀ u ∈ ns, IsEnc1Name u := by
  intro n
  induction n with
  | zero =>
    intro v hsz
    cases v <;> simp [valSize] at hsz
  | succ n ih =>
    intro v hsz h
    unfold fn_name_list_p at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vv, hvv, hmv⟩
    cases eval_var_eq hvv rfl
    cases hmv with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact ⟨[], rfl, fun _ hm => nomatch hm⟩
    | conMiss _ _ _ _ _ _ _ _ hmv2 =>
      cases hmv2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vn, vrest, rfl⟩
        subst heq
        rcases eval_and_true_inv hb with ⟨hnm, hrest⟩
        rcases eval_global_inv hnm with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
        rw [hp.l_name_p] at hnlook; injection hnlook with hnd; subst hnd
        rcases evalList_1_inv hnvs with ⟨vn', rfl, hvn'⟩
        cases eval_var_eq hvn' rfl
        have hvn_ok : IsEnc1Name vn := eval_name_p_sound_aux hp (valSize vn) vn (Nat.le_refl _) hnbody
        rcases eval_global_inv hrest with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [hp.l_name_list_p] at hrlook; injection hrlook with hrd; subst hrd
        rcases evalList_1_inv hrvs with ⟨vr, rfl, hvr⟩
        cases eval_var_eq hvr rfl
        have hsz_rest : valSize vrest ≤ n := by
          simp only [valSize, valListSize] at hsz; omega
        rcases ih vrest hsz_rest hrbody with ⟨ns, rfl, hns⟩
        refine ⟨vn :: ns, rfl, ?_⟩
        intro u hu
        cases hu with
        | head => exact hvn_ok
        | tail _ hmem => exact hns u hmem
      | conMiss _ _ _ _ _ _ _ _ hmv3 =>
        have hb := matchClause_default_inv hmv3
        rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
        rw [evalList_nil_inv hvs] at hr; simp at hr

private theorem eval_member_p_false_sound {p : Prog} (hp : DeclProg p) :
    ∀ (x : Val) (xs : List Val),
      Eval p [("x", x), ("xs", encodeValList xs)] fn_member_p.body (Result.val (Val.con "False" [])) →
      x ∉ xs
  | _, [], _ => fun hm => nomatch hm
  | x, y :: ys, h => by
      unfold fn_member_p at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vxs, hvxs, hmxs⟩
      cases eval_var_eq hvxs rfl
      simp only [encodeValList] at hmxs
      have hm2 := matchClause_con_miss (by decide) hmxs
      have hb := matchClause_con_hit rfl hm2
      rcases eval_matchE_inv hb with ⟨veq, hveq, hmeq⟩
      rcases eval_prim_inv hveq with ⟨evs, hevs, hep⟩
      rcases evalList_2_inv hevs with ⟨e1, e2, rfl, he1, he2⟩
      cases eval_var_eq he1 rfl; cases eval_var_eq he2 rfl
      simp only [evalPrim] at hep
      cases hval : valEq x y with
      | none => rw [hval] at hep; simp [typeError] at hep
      | some b =>
        rw [hval] at hep
        cases b with
        | true =>
          simp only [boolVal] at hep; injection hep with hveq'; subst hveq'
          have htrue := matchClause_con_hit rfl hmeq
          rcases eval_con_inv htrue with ⟨vs, hvs, hr⟩
          rw [evalList_nil_inv hvs] at hr; simp at hr
        | false =>
          simp only [boolVal] at hep; injection hep with hveq'; subst hveq'
          have hne : x ≠ y := valEq_ne_of_some_false hval
          have hmeq2 := matchClause_con_miss (by decide) hmeq
          have hrec := matchClause_con_hit rfl hmeq2
          rcases eval_global_inv hrec with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [hp.l_member_p] at hrlook; injection hrlook with hrd; subst hrd
          rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
          cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
          have hnot_ys := eval_member_p_false_sound hp x ys hrbody
          intro hmem
          cases hmem with
          | head => exact hne rfl
          | tail _ hmem' => exact hnot_ys hmem'

private theorem eval_distinct_p_sound {p : Prog} (hp : DeclProg p) :
    ∀ (xs : List Val),
      Eval p [("xs", encodeValList xs)] fn_distinct_p.body (Result.val (Val.con "True" [])) →
      xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      unfold fn_distinct_p at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vxs, hvxs, hmxs⟩
      cases eval_var_eq hvxs rfl
      simp only [encodeValList] at hmxs
      have hm2 := matchClause_con_miss (by decide) hmxs
      have hb := matchClause_con_hit rfl hm2
      rcases eval_and_true_inv hb with ⟨hnotmem, hrest⟩
      rcases eval_global_inv hnotmem with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_1_inv hnvs with ⟨vm, rfl, hvm⟩
      rcases eval_not_inv hnbody with ⟨_, hcontra⟩ | ⟨rfl, _⟩
      · simp at hcontra
      · rcases eval_global_inv hvm with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
        rw [hp.l_member_p] at hmlook; injection hmlook with hmd; subst hmd
        rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2⟩
        cases eval_var_eq hm1 rfl; cases eval_var_eq hm2 rfl
        have hnotIn : x ∉ xs := eval_member_p_false_sound hp x xs hmbody
        rcases eval_global_inv hrest with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
        rw [hp.l_distinct_p] at hdlook; injection hdlook with hdd; subst hdd
        rcases evalList_1_inv hdvs with ⟨d1, rfl, hd1⟩
        cases eval_var_eq hd1 rfl
        exact List.nodup_cons.mpr ⟨hnotIn, eval_distinct_p_sound hp xs hdbody⟩

theorem eval_check_uparams_inv {p : Prog} (hp : DeclProg p) {us r : Val}
    (h : Eval p [("us", us)] fn_check_uparams.body (Result.val r)) :
    UParamsOk us := by
  unfold fn_check_uparams at h; dsimp only at h
  rcases eval_guard_not_abort_inv hp h with ⟨hnl, hcond2⟩
  rcases eval_guard_not_abort_inv hp hcond2 with ⟨hdist, _⟩
  rcases eval_global_inv hnl with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
  rw [hp.l_name_list_p] at hnlook; injection hnlook with hnd; subst hnd
  rcases evalList_1_inv hnvs with ⟨vu, rfl, hvu⟩
  cases eval_var_eq hvu rfl
  rcases eval_name_list_p_sound_aux hp (valSize us) us (Nat.le_refl _) hnbody with ⟨ns, rfl, hns⟩
  rcases eval_global_inv hdist with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_distinct_p] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_1_inv hdvs with ⟨vd, rfl, hvd⟩
  cases eval_var_eq hvd rfl
  exact ⟨ns, rfl, hns, eval_distinct_p_sound hp ns hdbody⟩

/-! ### 8. D-CLOSED (`bvars-below?`, `has-fvar?`, `check-closed`) -/

private theorem eval_bvar_range_sound {p : Prog} (hp : DeclProg p) :
    ∀ (e : MExpr) (r : Val),
      Eval p [("e", encodeExpr e)] fn_bvar_range.body (Result.val r) →
      r = Val.int e.bvarRange
  | .bvar i, r, h => by
      unfold fn_bvar_range at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hb := matchClause_con_hit rfl hme
      rcases eval_matchE_inv hb with ⟨vc, hvc, hmc⟩
      rcases eval_prim_inv hvc with ⟨vs, hvs, hpr⟩
      rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
      cases eval_var_eq h1 rfl
      have := eval_int_inv h2; injection this with hv2; subst hv2
      simp only [evalPrim] at hpr; injection hpr with hvc'; subst hvc'
      by_cases hlt : i < 0
      · simp only [hlt, boolVal] at hmc
        have h0 := matchClause_con_hit rfl hmc
        have := eval_int_inv h0; injection this with hr; subst hr
        simp [MExpr.bvarRange, hlt]
      · simp only [hlt, boolVal] at hmc
        have hmc2 := matchClause_con_miss (by decide) hmc
        have h1' := matchClause_con_hit rfl hmc2
        rcases eval_prim_inv h1' with ⟨pvs, hpvs, hpp⟩
        rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
        cases eval_var_eq hp1 rfl
        have := eval_int_inv hp2; injection this with hp2'; subst hp2'
        simp only [evalPrim] at hpp; injection hpp with hr; subst hr
        simp [MExpr.bvarRange, hlt]
  | .fvar _, r, h | .sort _, r, h | .const _ _, r, h | .natLit _, r, h | .strLit _, r, h => by
      unfold fn_bvar_range at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hm6 := matchClause_con_miss (by decide) hm5
      have hm7 := matchClause_con_miss (by decide) hm6
      have hb := matchClause_default_inv hm7
      have := eval_int_inv hb; injection this
  | .app f a, r, h => by
      unfold fn_bvar_range at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hb := matchClause_con_hit rfl hm2
      rcases eval_global_inv hb with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
      rw [hp.l_int_max] at hmlook; injection hmlook with hmd; subst hmd
      rcases evalList_2_inv hmvs with ⟨vf, va, rfl, hf, ha⟩
      rcases eval_global_inv hf with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
      rw [hp.l_bvar_range] at hflook; injection hflook with hfd; subst hfd
      rcases evalList_1_inv hfvs with ⟨f1, rfl, hf1⟩
      cases eval_var_eq hf1 rfl
      have hvf := eval_bvar_range_sound hp f vf hfbody; subst hvf
      rcases eval_global_inv ha with ⟨avs, ad, havs, halook, _, habody⟩
      rw [hp.l_bvar_range] at halook; injection halook with had; subst had
      rcases evalList_1_inv havs with ⟨a1, rfl, ha1⟩
      cases eval_var_eq ha1 rfl
      have hva := eval_bvar_range_sound hp a va habody; subst hva
      have hmax := eval_int_max_inv hmbody
      rw [hmax]; simp only [MExpr.bvarRange]; congr 1; omega
  | .lam d b, r, h => by
      unfold fn_bvar_range at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hb := matchClause_con_hit rfl hm3
      rcases eval_global_inv hb with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
      rw [hp.l_int_max] at hmlook; injection hmlook with hmd; subst hmd
      rcases evalList_2_inv hmvs with ⟨vd, vb0, rfl, hd, hb0⟩
      rcases eval_global_inv hd with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hp.l_bvar_range] at hdlook; injection hdlook with hdd; subst hdd
      rcases evalList_1_inv hdvs with ⟨d1, rfl, hd1⟩
      cases eval_var_eq hd1 rfl
      have hvd := eval_bvar_range_sound hp d vd hdbody; subst hvd
      rcases eval_global_inv hb0 with ⟨m2vs, m2d, hm2vs, hm2look, _, hm2body⟩
      rw [hp.l_int_max] at hm2look; injection hm2look with hm2d; subst hm2d
      rcases evalList_2_inv hm2vs with ⟨v0, vb1, rfl, h0, hb1⟩
      have := eval_int_inv h0; injection this with hv0; subst hv0
      rcases eval_prim_inv hb1 with ⟨pvs, hpvs, hpp⟩
      rcases evalList_2_inv hpvs with ⟨vb, v1, rfl, hgb, h1⟩
      have := eval_int_inv h1; injection this with hv1; subst hv1
      rcases eval_global_inv hgb with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
      rw [hp.l_bvar_range] at hblook; injection hblook with hbd; subst hbd
      rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1'⟩
      cases eval_var_eq hb1' rfl
      have hvb := eval_bvar_range_sound hp b vb hbbody; subst hvb
      simp only [evalPrim] at hpp; injection hpp with hvb1; subst hvb1
      have hm2 := eval_int_max_inv hm2body; subst hm2
      have hm1 := eval_int_max_inv hmbody
      rw [hm1]; simp only [MExpr.bvarRange]; congr 1; omega
  | .pi d b, r, h => by
      unfold fn_bvar_range at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hb := matchClause_con_hit rfl hm4
      rcases eval_global_inv hb with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
      rw [hp.l_int_max] at hmlook; injection hmlook with hmd; subst hmd
      rcases evalList_2_inv hmvs with ⟨vd, vb0, rfl, hd, hb0⟩
      rcases eval_global_inv hd with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hp.l_bvar_range] at hdlook; injection hdlook with hdd; subst hdd
      rcases evalList_1_inv hdvs with ⟨d1, rfl, hd1⟩
      cases eval_var_eq hd1 rfl
      have hvd := eval_bvar_range_sound hp d vd hdbody; subst hvd
      rcases eval_global_inv hb0 with ⟨m2vs, m2d, hm2vs, hm2look, _, hm2body⟩
      rw [hp.l_int_max] at hm2look; injection hm2look with hm2d; subst hm2d
      rcases evalList_2_inv hm2vs with ⟨v0, vb1, rfl, h0, hb1⟩
      have := eval_int_inv h0; injection this with hv0; subst hv0
      rcases eval_prim_inv hb1 with ⟨pvs, hpvs, hpp⟩
      rcases evalList_2_inv hpvs with ⟨vb, v1, rfl, hgb, h1⟩
      have := eval_int_inv h1; injection this with hv1; subst hv1
      rcases eval_global_inv hgb with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
      rw [hp.l_bvar_range] at hblook; injection hblook with hbd; subst hbd
      rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1'⟩
      cases eval_var_eq hb1' rfl
      have hvb := eval_bvar_range_sound hp b vb hbbody; subst hvb
      simp only [evalPrim] at hpp; injection hpp with hvb1; subst hvb1
      have hm2 := eval_int_max_inv hm2body; subst hm2
      have hm1 := eval_int_max_inv hmbody
      rw [hm1]; simp only [MExpr.bvarRange]; congr 1; omega
  | .letE t x b, r, h => by
      unfold fn_bvar_range at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hb := matchClause_con_hit rfl hm5
      rcases eval_global_inv hb with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
      rw [hp.l_int_max] at hmlook; injection hmlook with hmd; subst hmd
      rcases evalList_2_inv hmvs with ⟨vt, vxb, rfl, ht, hxb⟩
      rcases eval_global_inv ht with ⟨tvs, td, htvs, htlook, _, htbody⟩
      rw [hp.l_bvar_range] at htlook; injection htlook with htd; subst htd
      rcases evalList_1_inv htvs with ⟨t1, rfl, ht1⟩
      cases eval_var_eq ht1 rfl
      have hvt := eval_bvar_range_sound hp t vt htbody; subst hvt
      rcases eval_global_inv hxb with ⟨m2vs, m2d, hm2vs, hm2look, _, hm2body⟩
      rw [hp.l_int_max] at hm2look; injection hm2look with hm2d; subst hm2d
      rcases evalList_2_inv hm2vs with ⟨vx, vb0, rfl, hx, hb0⟩
      rcases eval_global_inv hx with ⟨xvs, xd, hxvs, hxlook, _, hxbody⟩
      rw [hp.l_bvar_range] at hxlook; injection hxlook with hxd; subst hxd
      rcases evalList_1_inv hxvs with ⟨x1, rfl, hx1⟩
      cases eval_var_eq hx1 rfl
      have hvx := eval_bvar_range_sound hp x vx hxbody; subst hvx
      rcases eval_global_inv hb0 with ⟨m3vs, m3d, hm3vs, hm3look, _, hm3body⟩
      rw [hp.l_int_max] at hm3look; injection hm3look with hm3d; subst hm3d
      rcases evalList_2_inv hm3vs with ⟨v0, vb1, rfl, h0, hb1⟩
      have := eval_int_inv h0; injection this with hv0; subst hv0
      rcases eval_prim_inv hb1 with ⟨pvs, hpvs, hpp⟩
      rcases evalList_2_inv hpvs with ⟨vb, v1, rfl, hgb, h1⟩
      have := eval_int_inv h1; injection this with hv1; subst hv1
      rcases eval_global_inv hgb with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
      rw [hp.l_bvar_range] at hblook; injection hblook with hbd; subst hbd
      rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1'⟩
      cases eval_var_eq hb1' rfl
      have hvb := eval_bvar_range_sound hp b vb hbbody; subst hvb
      simp only [evalPrim] at hpp; injection hpp with hvb1; subst hvb1
      have hm3 := eval_int_max_inv hm3body; subst hm3
      have hm2 := eval_int_max_inv hm2body; subst hm2
      have hm1 := eval_int_max_inv hmbody
      rw [hm1]; simp only [MExpr.bvarRange]; congr 1; omega
  | .proj _ _ x, r, h => by
      unfold fn_bvar_range at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hm6 := matchClause_con_miss (by decide) hm5
      have hb := matchClause_con_hit rfl hm6
      rcases eval_global_inv hb with ⟨xvs, xd, hxvs, hxlook, _, hxbody⟩
      rw [hp.l_bvar_range] at hxlook; injection hxlook with hxd; subst hxd
      rcases evalList_1_inv hxvs with ⟨x1, rfl, hx1⟩
      cases eval_var_eq hx1 rfl
      exact eval_bvar_range_sound hp x r hxbody

private theorem eval_bvars_below_true_sound {p : Prog} (hp : DeclProg p)
    (e : MExpr) (off : Int) (hoff : 0 ≤ off)
    (h : Eval p [("e", encodeExpr e), ("off", Val.int off)] fn_bvars_below_p.body
      (Result.val (Val.con "True" []))) :
    e.bvarsBelow off = true := by
  unfold fn_bvars_below_p at h; dsimp only at h
  rcases eval_global_inv h with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
  rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
  rcases evalList_1_inv hnvs with ⟨vc, rfl, hvc⟩
  rcases eval_not_inv hnbody with ⟨_, hbad⟩ | ⟨rfl, _⟩
  · simp at hbad
  · rcases eval_prim_inv hvc with ⟨pvs, hpvs, hpp⟩
    rcases evalList_2_inv hpvs with ⟨v1, v2, rfl, h1, h2⟩
    cases eval_var_eq h1 rfl
    rcases eval_global_inv h2 with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
    rw [hp.l_bvar_range] at hrlook; injection hrlook with hrd; subst hrd
    rcases evalList_1_inv hrvs with ⟨r1, rfl, hr1⟩
    cases eval_var_eq hr1 rfl
    have hv2 := eval_bvar_range_sound hp e v2 hrbody; subst hv2
    rw [MExpr.bvarRange_spec e off hoff]
    simp only [evalPrim] at hpp
    by_cases hlt : off < e.bvarRange
    · simp [hlt, boolVal] at hpp
    · simp [hlt]

private theorem eval_has_fvar_false_sound {p : Prog} (hp : DeclProg p) :
    ∀ (e : MExpr),
      Eval p [("e", encodeExpr e)] fn_has_fvar_p.body (Result.val (Val.con "False" [])) →
      exprHasFVar e = false
  | .fvar _, h => by
      unfold fn_has_fvar_p at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hb := matchClause_con_hit rfl hme
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; simp at hr
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .natLit _, _ => rfl
  | .strLit _, _ => rfl
  | .app f a, h => by
      unfold fn_has_fvar_p at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hb := matchClause_con_hit rfl hm2
      rcases eval_or_false_inv hb with ⟨hf, ha⟩
      rcases eval_global_inv hf with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
      rw [hp.l_has_fvar_p] at hflook; injection hflook with hfd; subst hfd
      rcases evalList_1_inv hfvs with ⟨f1, rfl, hf1⟩
      cases eval_var_eq hf1 rfl
      rcases eval_global_inv ha with ⟨avs, ad, havs, halook, _, habody⟩
      rw [hp.l_has_fvar_p] at halook; injection halook with had; subst had
      rcases evalList_1_inv havs with ⟨a1, rfl, ha1⟩
      cases eval_var_eq ha1 rfl
      simp [exprHasFVar, eval_has_fvar_false_sound hp f hfbody,
            eval_has_fvar_false_sound hp a habody]
  | .lam d b, h => by
      unfold fn_has_fvar_p at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hb := matchClause_con_hit rfl hm3
      rcases eval_or_false_inv hb with ⟨hd, hbd⟩
      rcases eval_global_inv hd with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hp.l_has_fvar_p] at hdlook; injection hdlook with hdd; subst hdd
      rcases evalList_1_inv hdvs with ⟨d1, rfl, hd1⟩
      cases eval_var_eq hd1 rfl
      rcases eval_global_inv hbd with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
      rw [hp.l_has_fvar_p] at hblook; injection hblook with hbd'; subst hbd'
      rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1⟩
      cases eval_var_eq hb1 rfl
      simp [exprHasFVar, eval_has_fvar_false_sound hp d hdbody,
            eval_has_fvar_false_sound hp b hbbody]
  | .pi d b, h => by
      unfold fn_has_fvar_p at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hb := matchClause_con_hit rfl hm4
      rcases eval_or_false_inv hb with ⟨hd, hbd⟩
      rcases eval_global_inv hd with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hp.l_has_fvar_p] at hdlook; injection hdlook with hdd; subst hdd
      rcases evalList_1_inv hdvs with ⟨d1, rfl, hd1⟩
      cases eval_var_eq hd1 rfl
      rcases eval_global_inv hbd with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
      rw [hp.l_has_fvar_p] at hblook; injection hblook with hbd'; subst hbd'
      rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1⟩
      cases eval_var_eq hb1 rfl
      simp [exprHasFVar, eval_has_fvar_false_sound hp d hdbody,
            eval_has_fvar_false_sound hp b hbbody]
  | .letE t x b, h => by
      unfold fn_has_fvar_p at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hb := matchClause_con_hit rfl hm5
      rcases eval_or_false_inv hb with ⟨ht, hxb⟩
      rcases eval_or_false_inv hxb with ⟨hx, hbd⟩
      rcases eval_global_inv ht with ⟨tvs, td, htvs, htlook, _, htbody⟩
      rw [hp.l_has_fvar_p] at htlook; injection htlook with htd; subst htd
      rcases evalList_1_inv htvs with ⟨t1, rfl, ht1⟩
      cases eval_var_eq ht1 rfl
      rcases eval_global_inv hx with ⟨xvs, xd, hxvs, hxlook, _, hxbody⟩
      rw [hp.l_has_fvar_p] at hxlook; injection hxlook with hxd; subst hxd
      rcases evalList_1_inv hxvs with ⟨x1, rfl, hx1⟩
      cases eval_var_eq hx1 rfl
      rcases eval_global_inv hbd with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
      rw [hp.l_has_fvar_p] at hblook; injection hblook with hbd'; subst hbd'
      rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1⟩
      cases eval_var_eq hb1 rfl
      simp [exprHasFVar, eval_has_fvar_false_sound hp t htbody,
            eval_has_fvar_false_sound hp x hxbody,
            eval_has_fvar_false_sound hp b hbbody]
  | .proj _ _ x, h => by
      unfold fn_has_fvar_p at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hm6 := matchClause_con_miss (by decide) hm5
      have hb := matchClause_con_hit rfl hm6
      rcases eval_global_inv hb with ⟨xvs, xd, hxvs, hxlook, _, hxbody⟩
      rw [hp.l_has_fvar_p] at hxlook; injection hxlook with hxd; subst hxd
      rcases evalList_1_inv hxvs with ⟨x1, rfl, hx1⟩
      cases eval_var_eq hx1 rfl
      exact eval_has_fvar_false_sound hp x hxbody

theorem eval_check_closed_inv {p : Prog} (hp : DeclProg p) {e : MExpr} {r : Val}
    (h : Eval p [("e", encodeExpr e)] fn_check_closed.body (Result.val r)) :
    ExprClosed e := by
  unfold fn_check_closed at h; dsimp only at h
  rcases eval_guard_not_abort_inv hp h with ⟨hbv, hcond2⟩
  rcases eval_guard_abort_inv hcond2 with ⟨hfv, _⟩
  rcases eval_global_inv hbv with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
  rw [hp.l_bvars_below_p] at hblook; injection hblook with hbd; subst hbd
  rcases evalList_2_inv hbvs with ⟨b1, b2, rfl, hb1, hb2⟩
  cases eval_var_eq hb1 rfl
  have := eval_int_inv hb2; injection this with hb2'; subst hb2'
  rcases eval_global_inv hfv with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
  rw [hp.l_has_fvar_p] at hflook; injection hflook with hfd; subst hfd
  rcases evalList_1_inv hfvs with ⟨f1, rfl, hf1⟩
  cases eval_var_eq hf1 rfl
  exact ⟨eval_bvars_below_true_sound hp e 0 (by omega) hbbody,
         eval_has_fvar_false_sound hp e hfbody⟩

/-! ### 9. Reducibility hint (`valid-hint?`, `check-hint`) -/

private theorem eval_valid_hint_p_sound {p : Prog} (hp : DeclProg p) {hint : Val}
    (h : Eval p [("hint", hint)] fn_valid_hint_p.body (Result.val (Val.con "True" []))) :
    ValidHintShape hint := by
  unfold fn_valid_hint_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vh, hvh, hmh⟩
  cases eval_var_eq hvh rfl
  cases hmh with
  | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
    rw [vargs_nil_of_len0 hlen] at heq; subst heq
    exact Or.inl rfl
  | conMiss _ _ _ _ _ _ _ _ hmh2 =>
    cases hmh2 with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact Or.inr (Or.inl rfl)
    | conMiss _ _ _ _ _ _ _ _ hmh3 =>
      cases hmh3 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
        rw [vargs_nil_of_len0 hlen] at heq; subst heq
        exact Or.inr (Or.inr (Or.inl rfl))
      | conMiss _ _ _ _ _ _ _ _ hmh4 =>
        cases hmh4 with
        | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_1_of_len1 hlen with ⟨vn, rfl⟩
          subst heq
          rcases eval_and_true_inv hb with ⟨hint_p, hge0⟩
          rcases eval_prim_inv hint_p with ⟨ivs, hivs, hip⟩
          rcases evalList_1_inv hivs with ⟨vi, rfl, hvi⟩
          cases eval_var_eq hvi rfl
          cases vn with
          | con _ _ => simp [evalPrim, boolVal] at hip
          | closure _ _ _ => simp [evalPrim, boolVal] at hip
          | int n =>
            rcases eval_global_inv hge0 with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
            rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
            rcases evalList_1_inv hnvs with ⟨vlt, rfl, hvlt⟩
            rcases eval_not_inv hnbody with ⟨_, hcontra⟩ | ⟨rfl, _⟩
            · simp at hcontra
            · rcases eval_prim_inv hvlt with ⟨lvs, hlvs, hlp⟩
              rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
              cases eval_var_eq hl1 rfl
              have := eval_int_inv hl2; injection this with hl2'; subst hl2'
              simp only [evalPrim] at hlp
              have hn0 : 0 ≤ n := by
                by_cases hlt : n < 0
                · simp [hlt, boolVal] at hlp
                · omega
              exact Or.inr (Or.inr (Or.inr ⟨n, rfl, hn0⟩))
        | conMiss _ _ _ _ _ _ _ _ hmh5 =>
          have hb := matchClause_default_inv hmh5
          rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
          rw [evalList_nil_inv hvs] at hr; simp at hr

theorem eval_check_hint_inv {p : Prog} (hp : DeclProg p) {kind hint r : Val}
    (h : Eval p [("kind", kind), ("hint", hint)] fn_check_hint.body (Result.val r)) :
    ValidHint kind hint := by
  unfold fn_check_hint at h; dsimp only at h
  rcases eval_guard_not_abort_inv hp h with ⟨hvh, hcond2⟩
  rcases eval_guard_abort_inv hcond2 with ⟨hnondef, _⟩
  rcases eval_global_inv hvh with ⟨vvs, vd, hvvs, hvlook, _, hvbody⟩
  rw [hp.l_valid_hint_p] at hvlook; injection hvlook with hvd; subst hvd
  rcases evalList_1_inv hvvs with ⟨v1, rfl, hv1⟩
  cases eval_var_eq hv1 rfl
  have hshape : ValidHintShape hint := eval_valid_hint_p_sound hp hvbody
  refine ⟨hshape, ?_⟩
  intro hne
  rcases eval_matchE_inv hnondef with ⟨vh2, hvh2, hmh2⟩
  cases eval_var_eq hvh2 rfl
  cases hmh2 with
  | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
    rw [vargs_nil_of_len0 hlen] at heq; exact absurd heq hne
  | conMiss _ _ _ _ _ _ _ _ hmh2' =>
    have hb := matchClause_default_inv hmh2'
    rcases eval_matchE_inv hb with ⟨vk, hvk, hmk⟩
    cases eval_var_eq hvk rfl
    cases hmk with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_nil_of_len0 hlen] at heq; exact heq
    | conMiss _ _ _ _ _ _ _ _ hmk2 =>
      have hb2 := matchClause_default_inv hmk2
      rcases eval_con_inv hb2 with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; simp at hr

/-! ### 10. ENC-7 strictly sorted name sets (`name-insert`, `name-union`) -/

theorem eval_name_insert_sound {p : Prog} (hp : DeclProg p) (n : MName) :
    ∀ (xs : List MName) {r : Val},
      StrictlySorted xs →
      Eval p [("n", encodeName n), ("xs", encodeNameList xs)]
        fn_name_insert.body (Result.val r) →
      ∃ out : List MName,
        r = encodeNameList out ∧
        StrictlySorted out ∧
        (∀ z, z ∈ out ↔ z = n ∨ z ∈ xs)
  | [], r, _, h => by
      unfold fn_name_insert at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vxs, hvxs, hmxs⟩
      cases eval_var_eq hvxs rfl
      have hb := matchClause_con_hit rfl hmxs
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
      cases eval_var_eq h1 rfl
      rcases eval_con_inv h2 with ⟨nvs, hnvs, hn⟩
      rw [evalList_nil_inv hnvs] at hn; injection hn with hn'; subst hn'
      injection hr with hr'; subst hr'
      refine ⟨[n], rfl, .single n, ?_⟩
      intro z; simp
  | x :: rest, r, hxs, h => by
      unfold fn_name_insert at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vxs, hvxs, hmxs⟩
      cases eval_var_eq hvxs rfl
      simp only [encodeNameList] at hmxs
      have hm2 := matchClause_con_miss (by decide) hmxs
      have hb := matchClause_con_hit rfl hm2
      rcases eval_matchE_inv hb with ⟨vcmp, hvcmp, hmcmp⟩
      rcases eval_global_inv hvcmp with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
      rw [hp.l_name_compare] at hclook; injection hclook with hcd; subst hcd
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
      have hcmp := hp.nameCompareSound n x vcmp hcbody
      subst hcmp
      cases hord : nameCmp n x with
      | lt =>
        rw [hord] at hmcmp; simp only [encodeOrd] at hmcmp
        have hlt_b := matchClause_con_hit rfl hmcmp
        rcases eval_con_inv hlt_b with ⟨vs, hvs, hr⟩
        rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
        cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl
        injection hr with hr'; subst hr'
        refine ⟨n :: x :: rest, rfl, .cons hord hxs, ?_⟩
        intro z; simp
      | eq =>
        rw [hord] at hmcmp; simp only [encodeOrd] at hmcmp
        have hmcmp2 := matchClause_con_miss (by decide) hmcmp
        have heq_b := matchClause_con_hit rfl hmcmp2
        cases eval_var_eq heq_b rfl
        have hnx : n = x := (nameCmp_eq_iff n x).mp hord
        subst hnx
        refine ⟨n :: rest, rfl, hxs, ?_⟩
        intro z; constructor
        · intro hz; exact Or.inr hz
        · rintro (rfl | hz)
          · exact List.Mem.head _
          · exact hz
      | gt =>
        rw [hord] at hmcmp; simp only [encodeOrd] at hmcmp
        have hmcmp2 := matchClause_con_miss (by decide) hmcmp
        have hmcmp3 := matchClause_con_miss (by decide) hmcmp2
        have hgt_b := matchClause_con_hit rfl hmcmp3
        rcases eval_con_inv hgt_b with ⟨vs, hvs, hr⟩
        rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
        cases eval_var_eq h1 rfl
        rcases eval_global_inv h2 with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [hp.l_name_insert] at hrlook; injection hrlook with hrd; subst hrd
        rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
        cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
        rcases eval_name_insert_sound hp n rest (strictlySorted_tail hxs) hrbody with
          ⟨out, rfl, hout_s, hout_mem⟩
        injection hr with hr'; subst hr'
        have hxn : nameLt x n := (nameCmp_dual x n).mpr hord
        have hlt_all : ∀ y ∈ out, nameLt x y := by
          intro y hy
          rcases (hout_mem y).mp hy with rfl | hmem
          · exact hxn
          · exact strictlySorted_head_lt hxs y hmem
        refine ⟨x :: out, rfl, strictlySorted_cons_of_lt hout_s hlt_all, ?_⟩
        intro z
        simp only [List.mem_cons, hout_mem]
        constructor
        · rintro (rfl | rfl | hz)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hz)
        · rintro (rfl | rfl | hz)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hz)

private theorem eval_name_union_sound_aux {p : Prog} (hp : DeclProg p) :
    ∀ (k : Nat) (xs ys : List MName) {r : Val},
      xs.length + ys.length ≤ k →
      StrictlySorted xs → StrictlySorted ys →
      Eval p [("xs", encodeNameList xs), ("ys", encodeNameList ys)]
        fn_name_union.body (Result.val r) →
      ∃ out : List MName,
        r = encodeNameList out ∧
        StrictlySorted out ∧
        (∀ z, z ∈ out ↔ z ∈ xs ∨ z ∈ ys) := by
  intro k
  induction k with
  | zero =>
    intro xs ys r hlen hxs hys h
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        unfold fn_name_union at h; dsimp only at h
        rcases eval_matchE_inv h with ⟨vxs, hvxs, hmxs⟩
        cases eval_var_eq hvxs rfl
        have hb := matchClause_con_hit rfl hmxs
        cases eval_var_eq hb rfl
        exact ⟨[], rfl, .nil, fun z => by simp⟩
      | cons _ _ => simp at hlen
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro xs ys r hlen hxs hys h
    unfold fn_name_union at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vxs, hvxs, hmxs⟩
    cases eval_var_eq hvxs rfl
    cases xs with
    | nil =>
      have hb := matchClause_con_hit rfl hmxs
      cases eval_var_eq hb rfl
      exact ⟨ys, rfl, hys, fun z => by simp⟩
    | cons x rest =>
      simp only [encodeNameList] at hmxs
      have hm2 := matchClause_con_miss (by decide) hmxs
      have hb := matchClause_con_hit rfl hm2
      rcases eval_matchE_inv hb with ⟨vys, hvys, hmys⟩
      cases eval_var_eq hvys rfl
      cases ys with
      | nil =>
        have hb2 := matchClause_con_hit rfl hmys
        cases eval_var_eq hb2 rfl
        exact ⟨x :: rest, rfl, hxs, fun z => by simp⟩
      | cons y more =>
        simp only [encodeNameList] at hmys
        have hmys2 := matchClause_con_miss (by decide) hmys
        have hb2 := matchClause_con_hit rfl hmys2
        rcases eval_matchE_inv hb2 with ⟨vcmp, hvcmp, hmcmp⟩
        rcases eval_global_inv hvcmp with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
        rw [hp.l_name_compare] at hclook; injection hclook with hcd; subst hcd
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
        have hcmp := hp.nameCompareSound x y vcmp hcbody
        subst hcmp
        cases hord : nameCmp x y with
        | lt =>
          rw [hord] at hmcmp; simp only [encodeOrd] at hmcmp
          have hlt_b := matchClause_con_hit rfl hmcmp
          rcases eval_con_inv hlt_b with ⟨vs, hvs, hr⟩
          rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
          cases eval_var_eq h1 rfl
          rcases eval_global_inv h2 with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [hp.l_name_union] at hrlook; injection hrlook with hrd; subst hrd
          rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
          cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
          have hlen' : rest.length + (y :: more).length ≤ k := by simp at hlen ⊢; omega
          rcases ih rest (y :: more) hlen' (strictlySorted_tail hxs) hys hrbody with
            ⟨out, rfl, hout_s, hout_mem⟩
          injection hr with hr'; subst hr'
          have hlt_all : ∀ z ∈ out, nameLt x z := by
            intro z hz
            rcases (hout_mem z).mp hz with hmr | hmy
            · exact strictlySorted_head_lt hxs z hmr
            · cases hmy with
              | head => exact hord
              | tail _ hmm => exact nameCmp_trans hord (strictlySorted_head_lt hys z hmm)
          refine ⟨x :: out, rfl, strictlySorted_cons_of_lt hout_s hlt_all, ?_⟩
          intro z; simp only [List.mem_cons, hout_mem]
          constructor
          · rintro (rfl | hz | hz)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr hz)
            · exact Or.inr hz
          · rintro ((rfl | hz) | hz)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hz)
            · exact Or.inr (Or.inr hz)
        | eq =>
          rw [hord] at hmcmp; simp only [encodeOrd] at hmcmp
          have hmcmp2 := matchClause_con_miss (by decide) hmcmp
          have heq_b := matchClause_con_hit rfl hmcmp2
          rcases eval_con_inv heq_b with ⟨vs, hvs, hr⟩
          rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
          cases eval_var_eq h1 rfl
          rcases eval_global_inv h2 with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [hp.l_name_union] at hrlook; injection hrlook with hrd; subst hrd
          rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
          cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
          have hlen' : rest.length + more.length ≤ k := by simp at hlen; omega
          rcases ih rest more hlen' (strictlySorted_tail hxs) (strictlySorted_tail hys) hrbody with
            ⟨out, rfl, hout_s, hout_mem⟩
          injection hr with hr'; subst hr'
          have hxy : x = y := (nameCmp_eq_iff x y).mp hord
          subst hxy
          have hlt_all : ∀ z ∈ out, nameLt x z := by
            intro z hz
            rcases (hout_mem z).mp hz with hmr | hmm
            · exact strictlySorted_head_lt hxs z hmr
            · exact strictlySorted_head_lt hys z hmm
          refine ⟨x :: out, rfl, strictlySorted_cons_of_lt hout_s hlt_all, ?_⟩
          intro z; simp only [List.mem_cons, hout_mem]
          constructor
          · rintro (rfl | hz | hz)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr hz)
            · exact Or.inr (Or.inr hz)
          · rintro ((rfl | hz) | (rfl | hz))
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hz)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hz)
        | gt =>
          rw [hord] at hmcmp; simp only [encodeOrd] at hmcmp
          have hmcmp2 := matchClause_con_miss (by decide) hmcmp
          have hmcmp3 := matchClause_con_miss (by decide) hmcmp2
          have hgt_b := matchClause_con_hit rfl hmcmp3
          rcases eval_con_inv hgt_b with ⟨vs, hvs, hr⟩
          rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
          cases eval_var_eq h1 rfl
          rcases eval_global_inv h2 with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [hp.l_name_union] at hrlook; injection hrlook with hrd; subst hrd
          rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
          cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
          have hlen' : (x :: rest).length + more.length ≤ k := by simp at hlen ⊢; omega
          rcases ih (x :: rest) more hlen' hxs (strictlySorted_tail hys) hrbody with
            ⟨out, rfl, hout_s, hout_mem⟩
          injection hr with hr'; subst hr'
          have hyx : nameLt y x := (nameCmp_dual y x).mpr hord
          have hlt_all : ∀ z ∈ out, nameLt y z := by
            intro z hz
            rcases (hout_mem z).mp hz with hmx | hmm
            · cases hmx with
              | head => exact hyx
              | tail _ hmr => exact nameCmp_trans hyx (strictlySorted_head_lt hxs z hmr)
            · exact strictlySorted_head_lt hys z hmm
          refine ⟨y :: out, rfl, strictlySorted_cons_of_lt hout_s hlt_all, ?_⟩
          intro z; simp only [List.mem_cons, hout_mem]
          constructor
          · rintro (rfl | hz | hz)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl hz
            · exact Or.inr (Or.inr hz)
          · rintro (hz | (rfl | hz))
            · exact Or.inr (Or.inl hz)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hz)

theorem eval_name_union_sound {p : Prog} (hp : DeclProg p)
    (xs ys : List MName) {r : Val}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys)
    (h : Eval p [("xs", encodeNameList xs), ("ys", encodeNameList ys)]
      fn_name_union.body (Result.val r)) :
    ∃ out : List MName,
      r = encodeNameList out ∧
      StrictlySorted out ∧
      (∀ z, z ∈ out ↔ z ∈ xs ∨ z ∈ ys) :=
  eval_name_union_sound_aux hp (xs.length + ys.length) xs ys (Nat.le_refl _) hxs hys h

/-! ### 11. Transitive assumption tracking (`axioms-of-names`, `decl-axioms`) -/

theorem eval_axioms_of_names_sound {p : Prog} (hp : DeclProg p)
    (t : MTree) (m : Val) (henc7 : EnvAxiomsEnc7 t) :
    ∀ (names acc : List MName) {r : Val},
      StrictlySorted acc →
      Eval p [("env", encodeEnv t m), ("names", encodeNameList names), ("acc", encodeNameList acc)]
        fn_axioms_of_names.body (Result.val r) →
      (∀ n ∈ names, (t.lookup n).isSome) ∧
      ∃ out : List MName,
        r = encodeNameList out ∧
        StrictlySorted out ∧
        (∀ z, z ∈ out ↔ z ∈ acc ∨ ∃ n ∈ names, ∃ ax, ConstantHasAxioms t n ax ∧ z ∈ ax)
  | [], acc, r, hacc, h => by
      unfold fn_axioms_of_names at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vn, hvn, hmn⟩
      cases eval_var_eq hvn rfl
      have hb := matchClause_con_hit rfl hmn
      cases eval_var_eq hb rfl
      constructor
      · intro _ hm; cases hm
      · exact ⟨acc, rfl, hacc, fun z => by simp⟩
  | n :: rest, acc, r, hacc, h => by
      unfold fn_axioms_of_names at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vn, hvn, hmn⟩
      cases eval_var_eq hvn rfl
      simp only [encodeNameList] at hmn
      have hm2 := matchClause_con_miss (by decide) hmn
      have hb := matchClause_con_hit rfl hm2
      rcases eval_matchE_inv hb with ⟨vl, hvl, hml⟩
      rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [hp.l_env_lookup] at hllook; injection hllook with hld; subst hld
      rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
      cases eval_var_eq hl1 rfl; cases eval_var_eq hl2 rfl
      have hlook := hp.envLookupSound t m n vl hlbody
      subst hlook
      cases htl : t.lookup n with
      | none =>
        rw [htl] at hml; simp only [encodeOption] at hml
        have hml2 := matchClause_con_miss (by decide) hml
        have hab := matchClause_con_hit rfl hml2
        exact absurd hab eval_abort_val_false
      | some c =>
        rw [htl] at hml; simp only [encodeOption] at hml
        have hsome := matchClause_con_hit rfl hml
        rcases eval_global_inv hsome with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [hp.l_axioms_of_names] at hrlook; injection hrlook with hrd; subst hrd
        rcases evalList_3_inv hrvs with ⟨r1, r2, r3, rfl, hr1, hr2, hr3⟩
        cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
        rcases eval_global_inv hr3 with ⟨uvs, ud, huvs, hulook, _, hubody⟩
        rw [hp.l_name_union] at hulook; injection hulook with hud; subst hud
        rcases evalList_2_inv huvs with ⟨u1, u2, rfl, hu1, hu2⟩
        cases eval_var_eq hu2 rfl
        rcases eval_global_inv hu1 with ⟨avs, ad, havs, halook, _, habody⟩
        rw [hp.l_constant_axioms] at halook; injection halook with had; subst had
        rcases evalList_1_inv havs with ⟨a1, rfl, ha1⟩
        cases eval_var_eq ha1 rfl
        rcases henc7 n c htl with ⟨cn, ck, cus, cty, cv, ch, chint, cok, ax, rfl, hax_s⟩
        rcases eval_constant_axioms_inv habody with ⟨_, _, _, _, _, _, _, _, hceq⟩
        injection hceq with _ hargs
        injection hargs with _ h2; injection h2 with _ h3; injection h3 with _ h4
        injection h4 with _ h5; injection h5 with _ h6; injection h6 with _ h7
        injection h7 with _ h8; injection h8 with hu1_eq _
        subst hu1_eq
        rcases eval_name_union_sound hp ax acc hax_s hacc hubody with
          ⟨acc1, rfl, hacc1_s, hacc1_mem⟩
        rcases eval_axioms_of_names_sound hp t m henc7 rest acc1 hacc1_s hrbody with
          ⟨hrest_in, out, rfl, hout_s, hout_mem⟩
        have hhas_n : ConstantHasAxioms t n ax :=
          ⟨cn, ck, cus, cty, cv, ch, chint, cok, htl⟩
        refine ⟨?_, out, rfl, hout_s, ?_⟩
        · intro x hx
          cases hx with
          | head => simp [htl]
          | tail _ hmem => exact hrest_in x hmem
        · intro z
          rw [hout_mem z, hacc1_mem z]
          constructor
          · rintro ((hzax | hzacc) | ⟨m', hm', ax', hhas', hz'⟩)
            · exact Or.inr ⟨n, List.Mem.head _, ax, hhas_n, hzax⟩
            · exact Or.inl hzacc
            · exact Or.inr ⟨m', List.Mem.tail _ hm', ax', hhas', hz'⟩
          · rintro (hzacc | ⟨m', hm', ax', hhas', hz'⟩)
            · exact Or.inl (Or.inr hzacc)
            · cases hm' with
              | head =>
                rcases hhas' with ⟨_, _, _, _, _, _, _, _, htl'⟩
                rw [htl] at htl'; injection htl' with hceq'
                injection hceq' with _ ha'; injection ha' with _ ha2; injection ha2 with _ ha3
                injection ha3 with _ ha4; injection ha4 with _ ha5; injection ha5 with _ ha6
                injection ha6 with _ ha7; injection ha7 with _ ha8; injection ha8 with hax_eq _
                have hax_eq' : ax = ax' := encodeNameList_inj hax_eq
                subst hax_eq'
                exact Or.inl (Or.inl hz')
              | tail _ hmem =>
                exact Or.inr ⟨m', hmem, ax', hhas', hz'⟩

/-! ### 12. Definitional height (`constants-of`, `expr-constants`, `max-height`, `decl-height`) -/

private theorem eval_constants_of_sound {p : Prog} (hp : DeclProg p) :
    ∀ (e : MExpr) {r : Val},
      ExprAllConstNames e →
      Eval p [("e", encodeExpr e)] fn_constants_of.body (Result.val r) →
      ∃ cs : List MName,
        r = encodeNameList cs ∧
        StrictlySorted cs ∧
        (∀ n, n ∈ cs ↔ ExprHasConst n e)
  | .const c ls, r, hnames, h => by
      rcases hnames with ⟨n, rfl⟩
      unfold fn_constants_of at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hb := matchClause_con_hit rfl hme
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
      cases eval_var_eq h1 rfl
      rcases eval_con_inv h2 with ⟨nvs, hnvs, hn⟩
      rw [evalList_nil_inv hnvs] at hn; injection hn with hn'; subst hn'
      injection hr with hr'; subst hr'
      refine ⟨[n], rfl, .single n, ?_⟩
      intro m
      simp only [List.mem_singleton, ExprHasConst]
      constructor
      · rintro rfl; rfl
      · intro heq; exact (encodeName_inj heq).symm
  | .app f a, r, ⟨hf_n, ha_n⟩, h => by
      unfold fn_constants_of at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hb := matchClause_con_hit rfl hm2
      rcases eval_global_inv hb with ⟨uvs, ud, huvs, hulook, _, hubody⟩
      rw [hp.l_name_union] at hulook; injection hulook with hud; subst hud
      rcases evalList_2_inv huvs with ⟨u1, u2, rfl, hu1, hu2⟩
      rcases eval_global_inv hu1 with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
      rw [hp.l_constants_of] at hflook; injection hflook with hfd; subst hfd
      rcases evalList_1_inv hfvs with ⟨f1, rfl, hf1⟩
      cases eval_var_eq hf1 rfl
      rcases eval_global_inv hu2 with ⟨avs, ad, havs, halook, _, habody⟩
      rw [hp.l_constants_of] at halook; injection halook with had; subst had
      rcases evalList_1_inv havs with ⟨a1, rfl, ha1⟩
      cases eval_var_eq ha1 rfl
      rcases eval_constants_of_sound hp f hf_n hfbody with ⟨csf, rfl, hsf, hmf⟩
      rcases eval_constants_of_sound hp a ha_n habody with ⟨csa, rfl, hsa, hma⟩
      rcases eval_name_union_sound hp csf csa hsf hsa hubody with ⟨out, rfl, hsout, hmout⟩
      refine ⟨out, rfl, hsout, fun n => ?_⟩
      simp [ExprHasConst, hmout, hmf, hma]
  | .lam d b, r, ⟨hd_n, hb_n⟩, h => by
      unfold fn_constants_of at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hb := matchClause_con_hit rfl hm3
      rcases eval_global_inv hb with ⟨uvs, ud, huvs, hulook, _, hubody⟩
      rw [hp.l_name_union] at hulook; injection hulook with hud; subst hud
      rcases evalList_2_inv huvs with ⟨u1, u2, rfl, hu1, hu2⟩
      rcases eval_global_inv hu1 with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hp.l_constants_of] at hdlook; injection hdlook with hdd; subst hdd
      rcases evalList_1_inv hdvs with ⟨d1, rfl, hd1⟩
      cases eval_var_eq hd1 rfl
      rcases eval_global_inv hu2 with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
      rw [hp.l_constants_of] at hblook; injection hblook with hbd; subst hbd
      rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1⟩
      cases eval_var_eq hb1 rfl
      rcases eval_constants_of_sound hp d hd_n hdbody with ⟨csd, rfl, hsd, hmd⟩
      rcases eval_constants_of_sound hp b hb_n hbbody with ⟨csb, rfl, hsb, hmb⟩
      rcases eval_name_union_sound hp csd csb hsd hsb hubody with ⟨out, rfl, hsout, hmout⟩
      refine ⟨out, rfl, hsout, fun n => ?_⟩
      simp [ExprHasConst, hmout, hmd, hmb]
  | .pi d b, r, ⟨hd_n, hb_n⟩, h => by
      unfold fn_constants_of at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hb := matchClause_con_hit rfl hm4
      rcases eval_global_inv hb with ⟨uvs, ud, huvs, hulook, _, hubody⟩
      rw [hp.l_name_union] at hulook; injection hulook with hud; subst hud
      rcases evalList_2_inv huvs with ⟨u1, u2, rfl, hu1, hu2⟩
      rcases eval_global_inv hu1 with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hp.l_constants_of] at hdlook; injection hdlook with hdd; subst hdd
      rcases evalList_1_inv hdvs with ⟨d1, rfl, hd1⟩
      cases eval_var_eq hd1 rfl
      rcases eval_global_inv hu2 with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
      rw [hp.l_constants_of] at hblook; injection hblook with hbd; subst hbd
      rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1⟩
      cases eval_var_eq hb1 rfl
      rcases eval_constants_of_sound hp d hd_n hdbody with ⟨csd, rfl, hsd, hmd⟩
      rcases eval_constants_of_sound hp b hb_n hbbody with ⟨csb, rfl, hsb, hmb⟩
      rcases eval_name_union_sound hp csd csb hsd hsb hubody with ⟨out, rfl, hsout, hmout⟩
      refine ⟨out, rfl, hsout, fun n => ?_⟩
      simp [ExprHasConst, hmout, hmd, hmb]
  | .letE t x b, r, ⟨ht_n, hx_n, hb_n⟩, h => by
      unfold fn_constants_of at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hb := matchClause_con_hit rfl hm5
      rcases eval_global_inv hb with ⟨uvs, ud, huvs, hulook, _, hubody⟩
      rw [hp.l_name_union] at hulook; injection hulook with hud; subst hud
      rcases evalList_2_inv huvs with ⟨u1, u2, rfl, hu1, hu2⟩
      rcases eval_global_inv hu1 with ⟨tvs, td, htvs, htlook, _, htbody⟩
      rw [hp.l_constants_of] at htlook; injection htlook with htd; subst htd
      rcases evalList_1_inv htvs with ⟨t1, rfl, ht1⟩
      cases eval_var_eq ht1 rfl
      rcases eval_global_inv hu2 with ⟨uvs2, ud2, huvs2, hulook2, _, hubody2⟩
      rw [hp.l_name_union] at hulook2; injection hulook2 with hud2; subst hud2
      rcases evalList_2_inv huvs2 with ⟨u21, u22, rfl, hu21, hu22⟩
      rcases eval_global_inv hu21 with ⟨xvs, xd, hxvs, hxlook, _, hxbody⟩
      rw [hp.l_constants_of] at hxlook; injection hxlook with hxd; subst hxd
      rcases evalList_1_inv hxvs with ⟨x1, rfl, hx1⟩
      cases eval_var_eq hx1 rfl
      rcases eval_global_inv hu22 with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
      rw [hp.l_constants_of] at hblook; injection hblook with hbd; subst hbd
      rcases evalList_1_inv hbvs with ⟨b1, rfl, hb1⟩
      cases eval_var_eq hb1 rfl
      rcases eval_constants_of_sound hp t ht_n htbody with ⟨cst, rfl, hst, hmt⟩
      rcases eval_constants_of_sound hp x hx_n hxbody with ⟨csx, rfl, hsx, hmx⟩
      rcases eval_constants_of_sound hp b hb_n hbbody with ⟨csb, rfl, hsb, hmb⟩
      rcases eval_name_union_sound hp csx csb hsx hsb hubody2 with ⟨csxb, rfl, hsxb, hmxb⟩
      rcases eval_name_union_sound hp cst csxb hst hsxb hubody with ⟨out, rfl, hsout, hmout⟩
      refine ⟨out, rfl, hsout, fun n => ?_⟩
      simp [ExprHasConst, hmout, hmxb, hmt, hmx, hmb]
  | .proj _ _ x, r, hx_n, h => by
      unfold fn_constants_of at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hm6 := matchClause_con_miss (by decide) hm5
      have hb := matchClause_con_hit rfl hm6
      rcases eval_global_inv hb with ⟨xvs, xd, hxvs, hxlook, _, hxbody⟩
      rw [hp.l_constants_of] at hxlook; injection hxlook with hxd; subst hxd
      rcases evalList_1_inv hxvs with ⟨x1, rfl, hx1⟩
      cases eval_var_eq hx1 rfl
      exact eval_constants_of_sound hp x hx_n hxbody
  | .bvar _, r, _, h => by
      unfold fn_constants_of at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩; cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hm6 := matchClause_con_miss (by decide) hm5
      have hm7 := matchClause_con_miss (by decide) hm6
      have hb := matchClause_default_inv hm7
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr
      injection hr with hr'; subst hr'
      exact ⟨[], rfl, .nil, fun _ => by simp [ExprHasConst]⟩
  | .fvar _, r, _, h => by
      unfold fn_constants_of at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩; cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hm6 := matchClause_con_miss (by decide) hm5
      have hm7 := matchClause_con_miss (by decide) hm6
      have hb := matchClause_default_inv hm7
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr
      injection hr with hr'; subst hr'
      exact ⟨[], rfl, .nil, fun _ => by simp [ExprHasConst]⟩
  | .sort _, r, _, h => by
      unfold fn_constants_of at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩; cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hm6 := matchClause_con_miss (by decide) hm5
      have hm7 := matchClause_con_miss (by decide) hm6
      have hb := matchClause_default_inv hm7
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr
      injection hr with hr'; subst hr'
      exact ⟨[], rfl, .nil, fun _ => by simp [ExprHasConst]⟩
  | .natLit _, r, _, h => by
      unfold fn_constants_of at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩; cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hm6 := matchClause_con_miss (by decide) hm5
      have hm7 := matchClause_con_miss (by decide) hm6
      have hb := matchClause_default_inv hm7
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr
      injection hr with hr'; subst hr'
      exact ⟨[], rfl, .nil, fun _ => by simp [ExprHasConst]⟩
  | .strLit _, r, _, h => by
      unfold fn_constants_of at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩; cases eval_var_eq hve rfl
      have hm2 := matchClause_con_miss (by decide) hme
      have hm3 := matchClause_con_miss (by decide) hm2
      have hm4 := matchClause_con_miss (by decide) hm3
      have hm5 := matchClause_con_miss (by decide) hm4
      have hm6 := matchClause_con_miss (by decide) hm5
      have hm7 := matchClause_con_miss (by decide) hm6
      have hb := matchClause_default_inv hm7
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr
      injection hr with hr'; subst hr'
      exact ⟨[], rfl, .nil, fun _ => by simp [ExprHasConst]⟩

private theorem eval_expr_constants_nil_sound {p : Prog} (hp : DeclProg p)
    (e : MExpr) {r : Val} (hnames : ExprAllConstNames e)
    (h : Eval p [("e", encodeExpr e), ("acc", Val.con "Nil" [])]
      fn_expr_constants.body (Result.val r)) :
    ∃ cs : List MName,
      r = encodeNameList cs ∧ StrictlySorted cs ∧ (∀ n, n ∈ cs ↔ ExprHasConst n e) := by
  unfold fn_expr_constants at h; dsimp only at h
  rcases eval_global_inv h with ⟨uvs, ud, huvs, hulook, _, hubody⟩
  rw [hp.l_name_union] at hulook; injection hulook with hud; subst hud
  rcases evalList_2_inv huvs with ⟨u1, u2, rfl, hu1, hu2⟩
  cases eval_var_eq hu2 rfl
  rcases eval_global_inv hu1 with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
  rw [hp.l_constants_of] at hclook; injection hclook with hcd; subst hcd
  rcases evalList_1_inv hcvs with ⟨c1, rfl, hc1⟩
  cases eval_var_eq hc1 rfl
  rcases eval_constants_of_sound hp e hnames hcbody with ⟨cs, rfl, hcs_s, hcs_m⟩
  rcases eval_name_union_sound hp cs [] hcs_s .nil hubody with ⟨out, rfl, hsout, hmout⟩
  refine ⟨out, rfl, hsout, fun n => ?_⟩
  simp [hmout, hcs_m]

theorem eval_max_height_sound {p : Prog} (hp : DeclProg p) (t : MTree) (m : Val) :
    ∀ (names : List MName) (acc : Int) {r : Val},
      Eval p [("env", encodeEnv t m), ("names", encodeNameList names), ("acc", Val.int acc)]
        fn_max_height.body (Result.val r) →
      ∃ out : Int, r = Val.int out ∧ MaxHeightRel t names acc out
  | [], acc, r, h => by
      unfold fn_max_height at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vn, hvn, hmn⟩
      cases eval_var_eq hvn rfl
      have hb := matchClause_con_hit rfl hmn
      cases eval_var_eq hb rfl
      exact ⟨acc, rfl, .nil acc⟩
  | n :: rest, acc, r, h => by
      unfold fn_max_height at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vn, hvn, hmn⟩
      cases eval_var_eq hvn rfl
      simp only [encodeNameList] at hmn
      have hm2 := matchClause_con_miss (by decide) hmn
      have hb := matchClause_con_hit rfl hm2
      rcases eval_global_inv hb with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
      rw [hp.l_max_height] at hrlook; injection hrlook with hrd; subst hrd
      rcases evalList_3_inv hrvs with ⟨r1, r2, r3, rfl, hr1, hr2, hr3⟩
      cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
      rcases eval_matchE_inv hr3 with ⟨vl, hvl, hml⟩
      rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [hp.l_env_lookup] at hllook; injection hllook with hld; subst hld
      rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
      cases eval_var_eq hl1 rfl; cases eval_var_eq hl2 rfl
      have hlook := hp.envLookupSound t m n vl hlbody
      subst hlook
      cases htl : t.lookup n with
      | none =>
        rw [htl] at hml; simp only [encodeOption] at hml
        have hml2 := matchClause_con_miss (by decide) hml
        have hnone := matchClause_con_hit rfl hml2
        cases eval_var_eq hnone rfl
        rcases eval_max_height_sound hp t m rest acc hrbody with ⟨out, rfl, hrel⟩
        exact ⟨out, rfl, .cons (by simp [defHeightStep, htl]) hrel⟩
      | some c =>
        rw [htl] at hml; simp only [encodeOption] at hml
        have hsome := matchClause_con_hit rfl hml
        rcases eval_matchE_inv hsome with ⟨vd, hvd, hmd⟩
        rcases eval_global_inv hvd with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
        rw [hp.l_definition_p] at hdlook; injection hdlook with hdd; subst hdd
        rcases evalList_1_inv hdvs with ⟨d1, rfl, hd1⟩
        cases eval_var_eq hd1 rfl
        rcases eval_definition_p_inv hp hdbody with
          ⟨cn, ck, cus, cty, cv, ch, chint, cax, cok, rfl, (⟨rfl, rfl⟩ | ⟨hne, rfl⟩)⟩
        · have htrue := matchClause_con_hit rfl hmd
          rcases eval_global_inv htrue with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
          rw [hp.l_int_max] at hmlook; injection hmlook with hmd'; subst hmd'
          rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2⟩
          cases eval_var_eq hm1 rfl
          rcases eval_global_inv hm2 with ⟨hvs, hd, hhvs, hhlook, _, hhbody⟩
          rw [hp.l_constant_height] at hhlook; injection hhlook with hhd; subst hhd
          rcases evalList_1_inv hhvs with ⟨hc1, rfl, hhc1⟩
          cases eval_var_eq hhc1 rfl
          rcases eval_constant_height_inv hhbody with ⟨_, _, _, _, _, _, _, _, hceq⟩
          injection hceq with _ ha; injection ha with _ ha2; injection ha2 with _ ha3
          injection ha3 with _ ha4; injection ha4 with _ ha5; injection ha5 with _ ha6
          injection ha6 with hm2_eq _
          subst hm2_eq
          -- hmbody: int-max acc ch ⇓ r3; ch must be Val.int h
          have hch_int : ∃ hval : Int, ch = Val.int hval := by
            unfold fn_int_max at hmbody; dsimp only at hmbody
            rcases eval_matchE_inv hmbody with ⟨vc, hvc, _⟩
            rcases eval_prim_inv hvc with ⟨pvs, hpvs, hpp⟩
            rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
            cases eval_var_eq hp1 rfl; cases eval_var_eq hp2 rfl
            cases ch with
            | int hval => exact ⟨hval, rfl⟩
            | con _ _ => simp [evalPrim, typeError] at hpp
            | closure _ _ _ => simp [evalPrim, typeError] at hpp
          rcases hch_int with ⟨hval, rfl⟩
          have hr3_eq := eval_int_max_inv hmbody
          subst hr3_eq
          rcases eval_max_height_sound hp t m rest (if acc < hval then hval else acc) hrbody with
            ⟨out, rfl, hrel⟩
          refine ⟨out, rfl, .cons ?_ hrel⟩
          simp only [defHeightStep, htl]
          exact Or.inl ⟨cn, cus, cty, cv, chint, cax, cok, hval, rfl, rfl⟩
        · have hmd2 := matchClause_con_miss (by decide) hmd
          have hfalse := matchClause_con_hit rfl hmd2
          cases eval_var_eq hfalse rfl
          rcases eval_max_height_sound hp t m rest acc hrbody with ⟨out, rfl, hrel⟩
          refine ⟨out, rfl, .cons ?_ hrel⟩
          dsimp only [defHeightStep]; rw [htl]
          exact Or.inr ⟨cn, ck, cus, cty, cv, ch, chint, cax, cok, rfl, hne, rfl⟩

theorem eval_decl_height_non_def {p : Prog} (t : MTree) (m : Val) (k : MPlainKind)
    (hne : k ≠ .defK) (val r : Val)
    (h : Eval p [("env", encodeEnv t m), ("kind", encodePlainKind k), ("value", val)]
      fn_decl_height.body (Result.val r)) :
    r = Val.int 0 := by
  unfold fn_decl_height at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vk, hvk, hmk⟩
  cases eval_var_eq hvk rfl
  have hk_ne : encodePlainKind k ≠ Val.con "DefK" [] := by
    cases k <;> simp [encodePlainKind] at hne ⊢
  cases hmk with
  | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
    rw [vargs_nil_of_len0 hlen] at heq; exact absurd heq hk_ne
  | conMiss _ _ _ _ _ _ _ _ hmk2 =>
    have hb := matchClause_default_inv hmk2
    have := eval_int_inv hb; injection this

theorem eval_decl_height_def {p : Prog} (hp : DeclProg p) (t : MTree) (m : Val)
    (v : MExpr) (hnames : ExprAllConstNames v) {r : Val}
    (h : Eval p [("env", encodeEnv t m), ("kind", Val.con "DefK" []),
                 ("value", Val.con "Some" [encodeExpr v])]
      fn_decl_height.body (Result.val r)) :
    ∃ (cs : List MName) (mh : Int),
      StrictlySorted cs ∧
      (∀ n, n ∈ cs ↔ ExprHasConst n v) ∧
      MaxHeightRel t cs 0 mh ∧
      r = Val.int (1 + mh) := by
  unfold fn_decl_height at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vk, hvk, hmk⟩
  cases eval_var_eq hvk rfl
  have hb := matchClause_con_hit rfl hmk
  rcases eval_matchE_inv hb with ⟨vv, hvv, hmv⟩
  cases eval_var_eq hvv rfl
  have hsome := matchClause_con_hit rfl hmv
  rcases eval_prim_inv hsome with ⟨pvs, hpvs, hpp⟩
  rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
  have := eval_int_inv hp1; injection this with hp1'; subst hp1'
  rcases eval_global_inv hp2 with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
  rw [hp.l_max_height] at hmlook; injection hmlook with hmd; subst hmd
  rcases evalList_3_inv hmvs with ⟨m1, m2, m3, rfl, hm1, hm2, hm3⟩
  cases eval_var_eq hm1 rfl
  have := eval_int_inv hm3; injection this with hm3'; subst hm3'
  rcases eval_global_inv hm2 with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
  rw [hp.l_expr_constants] at hclook; injection hclook with hcd; subst hcd
  rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
  cases eval_var_eq hc1 rfl
  rcases eval_con_inv hc2 with ⟨nvs, hnvs, hn⟩
  rw [evalList_nil_inv hnvs] at hn; injection hn with hn'; subst hn'
  rcases eval_expr_constants_nil_sound hp v hnames hcbody with ⟨cs, rfl, hcs_s, hcs_m⟩
  rcases eval_max_height_sound hp t m cs 0 hmbody with ⟨mh, rfl, hrel⟩
  simp only [evalPrim] at hpp; injection hpp with hr'
  exact ⟨cs, mh, hcs_s, hcs_m, hrel, hr'.symm⟩

/-! ### 13. Typing premises (`check-value`, `check-typed-value`, `check-kind`) -/

private theorem eval_check_value_inv {p : Prog} {s ty val r : Val}
    (h : Eval p [("s", s), ("type", ty), ("value", val)]
      fn_check_value.body (Result.val r)) :
    ∃ v : Val,
      val = Val.con "Some" [v] ∧
      Eval p [("s", s), ("type", ty), ("v", v)]
        (Expr.global "check-expr" [Expr.var "s", Expr.var "v", Expr.var "type"])
        (Result.val r) := by
  unfold fn_check_value at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vv, hvv, hmv⟩
  cases eval_var_eq hvv rfl
  cases hmv with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rcases vargs_1_of_len1 hlen with ⟨v, rfl⟩
    subst heq
    rcases eval_global_inv hb with ⟨cvs, cd, hcvs, hclook, hclen, hcbody⟩
    rcases evalList_3_inv hcvs with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
    cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl; cases eval_var_eq hc3 rfl
    refine ⟨v, rfl, ?_⟩
    apply Eval.global _ _ _ [s, v, ty] cd _ _ hclook hclen hcbody
    apply EvalList.cons _ _ _ s [v, ty] (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ v [ty] (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ ty [] (Eval.var _ _ _ rfl)
    exact EvalList.nil _
  | conMiss _ _ _ _ _ _ _ _ hmv2 =>
    cases hmv2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hb => exact absurd hb eval_abort_val_false
    | conMiss _ _ _ _ _ _ _ _ hmv3 => exact absurd hmv3 matchClause_nil_false

private theorem eval_check_typed_value_inv {p : Prog} (hp : DeclProg p) {s ty val r : Val}
    (h : Eval p [("s", s), ("type", ty), ("value", val)]
      fn_check_typed_value.body (Result.val r)) :
    (∃ u : Val,
      Eval p [("s", s), ("type", ty)]
        (Expr.global "ensure-sort" [Expr.var "s", Expr.global "infer" [Expr.var "s", Expr.var "type"]])
        (Result.val u)) ∧
    (∃ v : Val,
      val = Val.con "Some" [v] ∧
      Eval p [("s", s), ("type", ty), ("v", v)]
        (Expr.global "check-expr" [Expr.var "s", Expr.var "v", Expr.var "type"])
        (Result.val r)) := by
  unfold fn_check_typed_value at h; dsimp only at h
  rcases eval_letE_inv h with ⟨u, hu, hcv⟩
  -- Re-package `hu` in the minimal env `[("s", s), ("type", ty)]`
  rcases eval_global_inv hu with ⟨esvs, esd, hesvs, heslook, heslen, hesbody⟩
  rcases evalList_2_inv hesvs with ⟨es1, es2, rfl, hes1, hes2⟩
  cases eval_var_eq hes1 rfl
  rcases eval_global_inv hes2 with ⟨ivs, id, hivs, hilook, hilen, hibody⟩
  rcases evalList_2_inv hivs with ⟨i1, i2, rfl, hi1, hi2⟩
  cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl
  have hsort : Eval p [("s", s), ("type", ty)]
      (Expr.global "ensure-sort" [Expr.var "s", Expr.global "infer" [Expr.var "s", Expr.var "type"]])
      (Result.val u) := by
    apply Eval.global _ _ _ [s, es2] esd _ _ heslook heslen hesbody
    apply EvalList.cons _ _ _ s [es2] (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ es2 [] _ (EvalList.nil _)
    apply Eval.global _ _ _ [s, ty] id _ _ hilook hilen hibody
    apply EvalList.cons _ _ _ s [ty] (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ ty [] (Eval.var _ _ _ rfl)
    exact EvalList.nil _
  rcases eval_global_inv hcv with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
  rw [hp.l_check_value] at hclook; injection hclook with hcd; subst hcd
  rcases evalList_3_inv hcvs with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
  cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl; cases eval_var_eq hc3 rfl
  exact ⟨⟨u, hsort⟩, eval_check_value_inv hcbody⟩

theorem eval_check_kind_inv {p : Prog} (hp : DeclProg p)
    (s ty val r : Val) (k : MPlainKind)
    (h : Eval p [("s", s), ("kind", encodePlainKind k), ("type", ty), ("value", val)]
      fn_check_kind.body (Result.val r)) :
    CheckKindPremises p s ty val k := by
  unfold fn_check_kind at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vk, hvk, hmk⟩
  cases eval_var_eq hvk rfl
  cases k with
  | axiomK =>
    have hb := matchClause_con_hit rfl hmk
    rcases eval_global_inv hb with ⟨esvs, esd, hesvs, heslook, heslen, hesbody⟩
    rcases evalList_2_inv hesvs with ⟨es1, es2, rfl, hes1, hes2⟩
    cases eval_var_eq hes1 rfl
    rcases eval_global_inv hes2 with ⟨ivs, id, hivs, hilook, hilen, hibody⟩
    rcases evalList_2_inv hivs with ⟨i1, i2, rfl, hi1, hi2⟩
    cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl
    refine ⟨r, ?_⟩
    apply Eval.global _ _ _ [s, es2] esd _ _ heslook heslen hesbody
    apply EvalList.cons _ _ _ s [es2] (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ es2 [] _ (EvalList.nil _)
    apply Eval.global _ _ _ [s, ty] id _ _ hilook hilen hibody
    apply EvalList.cons _ _ _ s [ty] (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ ty [] (Eval.var _ _ _ rfl)
    exact EvalList.nil _
  | defK =>
    have hm2 := matchClause_con_miss (by decide) hmk
    have hb := matchClause_con_hit rfl hm2
    rcases eval_global_inv hb with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
    rw [hp.l_check_typed_value] at hclook; injection hclook with hcd; subst hcd
    rcases evalList_3_inv hcvs with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
    cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl; cases eval_var_eq hc3 rfl
    rcases eval_check_typed_value_inv hp hcbody with ⟨hsort, ⟨v, hv, hce⟩⟩
    exact ⟨hsort, ⟨v, r, hv, hce⟩⟩
  | opaqueK =>
    have hm2 := matchClause_con_miss (by decide) hmk
    have hm3 := matchClause_con_miss (by decide) hm2
    have hb := matchClause_con_hit rfl hm3
    rcases eval_global_inv hb with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
    rw [hp.l_check_typed_value] at hclook; injection hclook with hcd; subst hcd
    rcases evalList_3_inv hcvs with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
    cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl; cases eval_var_eq hc3 rfl
    rcases eval_check_typed_value_inv hp hcbody with ⟨hsort, ⟨v, hv, hce⟩⟩
    exact ⟨hsort, ⟨v, r, hv, hce⟩⟩
  | thmK =>
    have hm2 := matchClause_con_miss (by decide) hmk
    have hm3 := matchClause_con_miss (by decide) hm2
    have hm4 := matchClause_con_miss (by decide) hm3
    have hb := matchClause_con_hit rfl hm4
    rcases eval_letE_inv hb with ⟨u, hu, hif⟩
    rcases eval_global_inv hu with ⟨esvs, esd, hesvs, heslook, heslen, hesbody⟩
    rcases evalList_2_inv hesvs with ⟨es1, es2, rfl, hes1, hes2⟩
    cases eval_var_eq hes1 rfl
    rcases eval_global_inv hes2 with ⟨ivs, id, hivs, hilook, hilen, hibody⟩
    rcases evalList_2_inv hivs with ⟨i1, i2, rfl, hi1, hi2⟩
    cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl
    have hsort : Eval p [("s", s), ("type", ty)]
        (Expr.global "ensure-sort" [Expr.var "s", Expr.global "infer" [Expr.var "s", Expr.var "type"]])
        (Result.val u) := by
      apply Eval.global _ _ _ [s, es2] esd _ _ heslook heslen hesbody
      apply EvalList.cons _ _ _ s [es2] (Eval.var _ _ _ rfl)
      apply EvalList.cons _ _ _ es2 [] _ (EvalList.nil _)
      apply Eval.global _ _ _ [s, ty] id _ _ hilook hilen hibody
      apply EvalList.cons _ _ _ s [ty] (Eval.var _ _ _ rfl)
      apply EvalList.cons _ _ _ ty [] (Eval.var _ _ _ rfl)
      exact EvalList.nil _
    rcases eval_matchE_inv hif with ⟨veq, hveq, hmeq⟩
    rcases eval_global_inv hveq with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_level_equiv] at hllook; injection hllook with hld; subst hld
    rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
    cases eval_var_eq hl1 rfl
    rcases eval_con_inv hl2 with ⟨zvs, hzvs, hz⟩
    rw [evalList_nil_inv hzvs] at hz; injection hz with hz'; subst hz'
    cases hmeq with
    | conHit _ _ _ _ _ _ vargs _ heq hlen htrue =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_global_inv htrue with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
      rw [hp.l_check_value] at hclook; injection hclook with hcd; subst hcd
      rcases evalList_3_inv hcvs with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
      cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl; cases eval_var_eq hc3 rfl
      rcases eval_check_value_inv hcbody with ⟨v, hv, hce⟩
      refine ⟨⟨u, hsort, hlbody, ?_⟩, ⟨v, r, hv, hce⟩⟩
      intro ul hul V
      subst hul
      exact hp.levelEquivZeroSound ul hlbody V
    | conMiss _ _ _ _ _ _ _ _ hmeq2 =>
      cases hmeq2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab eval_abort_val_false
      | conMiss _ _ _ _ _ _ _ _ hmeq3 => exact absurd hmeq3 matchClause_nil_false

/-! ### 14. Constant construction (`decl-axioms`, `make-constant`) -/

/-- Exact specification of `decl-axioms` (SPEC §9.5, ENC-7) parameterized by the
    modular `expr-dependencies` and `allowed-assumptions` evaluations in `p`. -/
theorem eval_decl_axioms_inv {p : Prog} (hp : DeclProg p)
    (t : MTree) (m ty val r : Val) (k : MPlainKind) (name : MName)
    (henc7 : EnvAxiomsEnc7 t)
    (hdeps_names : ∀ (env e acc v : Val),
      Eval p [("env", env), ("e", e), ("acc", acc)]
        (Expr.global "expr-dependencies-in" [Expr.var "env", Expr.var "e", Expr.var "acc"]) (Result.val v) →
      ∃ ns : List MName, v = encodeNameList ns)
    (hallowed_enc7 : ∀ (ax0 : List MName) (v : Val),
      StrictlySorted ax0 →
      Eval p [("env", encodeEnv t m), ("acc", encodeNameList ax0)]
        (Expr.global "allowed-assumptions" [Expr.var "env", Expr.var "acc"]) (Result.val v) →
      ∃ ax1 : List MName, v = encodeNameList ax1 ∧ StrictlySorted ax1 ∧
        ∀ z, z ∈ ax0 → z ∈ ax1)
    (h : Eval p [("env", encodeEnv t m), ("kind", encodePlainKind k),
                 ("name", encodeName name), ("type", ty), ("value", val)]
      fn_decl_axioms.body (Result.val r)) :
    ∃ (names ax0 ax1 out : List MName),
      (∀ n ∈ names, (t.lookup n).isSome) ∧
      StrictlySorted ax0 ∧
      (∀ z, z ∈ ax0 ↔ ∃ n ∈ names, ∃ ax, ConstantHasAxioms t n ax ∧ z ∈ ax) ∧
      StrictlySorted ax1 ∧
      (∀ z, z ∈ ax0 → z ∈ ax1) ∧
      r = encodeNameList out ∧
      StrictlySorted out ∧
      (match k with
       | .axiomK => ∀ z, z ∈ out ↔ z = name ∨ z ∈ ax1
       | _       => out = ax1) := by
  unfold fn_decl_axioms at h; dsimp only at h
  rcases eval_letE_inv h with ⟨vnames, hvnames, hlet2⟩
  -- vnames is an encoded MName list from expr-dependencies
  have hnames_list : ∃ names : List MName, vnames = encodeNameList names := by
    rcases eval_matchE_inv hvnames with ⟨vv, hvv, hmv⟩
    cases eval_var_eq hvv rfl
    cases hmv with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases eval_global_inv hb with ⟨evs, ed, hevs, helook, helen, hebody⟩
      rcases evalList_3_inv hevs with ⟨e0, e1, e2, rfl, he0, he1, he2⟩
      cases eval_var_eq he0 rfl
      cases eval_var_eq he1 rfl
      rcases eval_con_inv he2 with ⟨nvs, hnvs, hn⟩
      rw [evalList_nil_inv hnvs] at hn; injection hn with hn'; subst hn'
      apply hdeps_names (encodeEnv t m) ty (Val.con "Nil" []) vnames
      apply Eval.global _ _ _ [encodeEnv t m, ty, Val.con "Nil" []] ed _ _ helook helen hebody
      apply EvalList.cons _ _ _ (encodeEnv t m) [ty, Val.con "Nil" []] (Eval.var _ _ _ rfl)
      apply EvalList.cons _ _ _ ty [Val.con "Nil" []] (Eval.var _ _ _ rfl)
      apply EvalList.cons _ _ _ (Val.con "Nil" []) [] (Eval.var _ _ _ rfl)
      exact EvalList.nil _
    | conMiss _ _ _ _ _ _ _ _ hmv2 =>
      cases hmv2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_1_of_len1 hlen with ⟨v, rfl⟩
        rcases eval_global_inv hb with ⟨evs, ed, hevs, helook, helen, hebody⟩
        rcases evalList_3_inv hevs with ⟨e0, e1, e2, rfl, he0, he1, he2⟩
        cases eval_var_eq he0 rfl
        cases eval_var_eq he1 rfl
        apply hdeps_names (encodeEnv t m) v e2 vnames
        apply Eval.global _ _ _ [encodeEnv t m, v, e2] ed _ _ helook helen hebody
        apply EvalList.cons _ _ _ (encodeEnv t m) [v, e2] (Eval.var _ _ _ rfl)
        apply EvalList.cons _ _ _ v [e2] (Eval.var _ _ _ rfl)
        apply EvalList.cons _ _ _ e2 [] (Eval.var _ _ _ rfl)
        exact EvalList.nil _
      | conMiss _ _ _ _ _ _ _ _ hmv3 => exact absurd hmv3 matchClause_nil_false
  rcases hnames_list with ⟨names, rfl⟩
  rcases eval_letE_inv hlet2 with ⟨vdeps, hvdeps, hkind_m⟩
  rcases eval_global_inv hvdeps with ⟨alvs, ald, halvs, hallook, hallen, halbody⟩
  rcases evalList_2_inv halvs with ⟨al1, al2, rfl, hal1, hal2⟩
  cases eval_var_eq hal1 rfl
  rcases eval_global_inv hal2 with ⟨avs, ad, havs, halook, _, habody⟩
  rw [hp.l_axioms_of_names] at halook; injection halook with had; subst had
  rcases evalList_3_inv havs with ⟨a1, a2, a3, rfl, ha1, ha2, ha3⟩
  cases eval_var_eq ha1 rfl; cases eval_var_eq ha2 rfl
  rcases eval_con_inv ha3 with ⟨nvs, hnvs, hn⟩
  rw [evalList_nil_inv hnvs] at hn; injection hn with hn'; subst hn'
  rcases eval_axioms_of_names_sound hp t m henc7 names [] .nil habody with
    ⟨hnames_in, ax0, rfl, hax0_s, hax0_m⟩
  have hax0_m' : ∀ z, z ∈ ax0 ↔ ∃ n ∈ names, ∃ ax, ConstantHasAxioms t n ax ∧ z ∈ ax := by
    intro z; simpa using hax0_m z
  have hall_eval : Eval p [("env", encodeEnv t m), ("acc", encodeNameList ax0)]
      (Expr.global "allowed-assumptions" [Expr.var "env", Expr.var "acc"]) (Result.val vdeps) := by
    apply Eval.global _ _ _ [encodeEnv t m, encodeNameList ax0] ald _ _ hallook hallen halbody
    apply EvalList.cons _ _ _ (encodeEnv t m) [encodeNameList ax0] (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ (encodeNameList ax0) [] (Eval.var _ _ _ rfl)
    exact EvalList.nil _
  rcases hallowed_enc7 ax0 vdeps hax0_s hall_eval with ⟨ax1, rfl, hax1_s, hax1_sub⟩
  rcases eval_matchE_inv hkind_m with ⟨vk, hvk, hmk⟩
  cases eval_var_eq hvk rfl
  cases k with
  | axiomK =>
    have hb := matchClause_con_hit rfl hmk
    rcases eval_global_inv hb with ⟨ivs, id, hivs, hilook, _, hibody⟩
    rw [hp.l_name_insert] at hilook; injection hilook with hid; subst hid
    rcases evalList_2_inv hivs with ⟨i1, i2, rfl, hi1, hi2⟩
    cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl
    rcases eval_name_insert_sound hp name ax1 hax1_s hibody with ⟨out, rfl, hout_s, hout_m⟩
    exact ⟨names, ax0, ax1, out, hnames_in, hax0_s, hax0_m', hax1_s, hax1_sub, rfl, hout_s, hout_m⟩
  | defK =>
    have hm2 := matchClause_con_miss (by decide) hmk
    have hb := matchClause_default_inv hm2
    cases eval_var_eq hb rfl
    exact ⟨names, ax0, ax1, ax1, hnames_in, hax0_s, hax0_m', hax1_s, hax1_sub, rfl, hax1_s, rfl⟩
  | thmK =>
    have hm2 := matchClause_con_miss (by decide) hmk
    have hb := matchClause_default_inv hm2
    cases eval_var_eq hb rfl
    exact ⟨names, ax0, ax1, ax1, hnames_in, hax0_s, hax0_m', hax1_s, hax1_sub, rfl, hax1_s, rfl⟩
  | opaqueK =>
    have hm2 := matchClause_con_miss (by decide) hmk
    have hb := matchClause_default_inv hm2
    cases eval_var_eq hb rfl
    exact ⟨names, ax0, ax1, ax1, hnames_in, hax0_s, hax0_m', hax1_s, hax1_sub, rfl, hax1_s, rfl⟩

/-- Exact specification of `make-constant` (SPEC §7.3, §9.5, NATOP-VALID). -/
theorem eval_make_constant_inv {p : Prog} (hp : DeclProg p)
    (t : MTree) (m us ty val hint r : Val) (k : MPlainKind) (name : MName)
    (h : Eval p
      [("env", encodeEnv t m),
       ("decl", Val.con "Declaration" [encodePlainKind k, encodeName name, us, ty, val, hint])]
      fn_make_constant.body (Result.val r)) :
    ∃ (hval axval okval : Val),
      r = Val.con "Constant"
        [encodeName name, encodePlainKind k, us, ty, val, hval, hint, axval, okval] ∧
      Eval p [("env", encodeEnv t m), ("kind", encodePlainKind k), ("value", val)]
        fn_decl_height.body (Result.val hval) ∧
      Eval p [("env", encodeEnv t m), ("kind", encodePlainKind k),
              ("name", encodeName name), ("type", ty), ("value", val)]
        fn_decl_axioms.body (Result.val axval) ∧
      ((k ≠ .defK ∧ okval = Val.con "False" []) ∨
       (k = .defK ∧ m = Val.con "NatOff" [] ∧ okval = Val.con "False" []) ∨
       (k = .defK ∧ m ≠ Val.con "NatOff" [] ∧
        ∃ plain : Val,
          Eval p [("env", encodeEnv t m), ("plain", plain)]
            (Expr.global "natop-valid?" [Expr.var "env", Expr.var "plain"])
            (Result.val okval))) := by
  unfold fn_make_constant at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vd, hvd, hmd⟩
  cases eval_var_eq hvd rfl
  have hdecl := matchClause_con_hit rfl hmd
  rcases eval_letE_inv hdecl with ⟨plain, hplain, hkm⟩
  rcases eval_con_inv hplain with ⟨cvs, hcvs, hplain_eq⟩
  rcases evalList_9_inv hcvs with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, rfl,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩
  cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl; cases eval_var_eq hc3 rfl
  cases eval_var_eq hc4 rfl; cases eval_var_eq hc5 rfl; cases eval_var_eq hc7 rfl
  rcases eval_con_inv hc9 with ⟨fvs, hfvs, hf⟩
  rw [evalList_nil_inv hfvs] at hf; injection hf with hf'; subst hf'
  rcases eval_global_inv hc6 with ⟨hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_decl_height] at hhlook; injection hhlook with hhd; subst hhd
  rcases evalList_3_inv hhvs with ⟨h1, h2, h3, rfl, hh1, hh2, hh3⟩
  cases eval_var_eq hh1 rfl; cases eval_var_eq hh2 rfl; cases eval_var_eq hh3 rfl
  rcases eval_global_inv hc8 with ⟨avs, ad, havs, halook, _, habody⟩
  rw [hp.l_decl_axioms] at halook; injection halook with had; subst had
  rcases evalList_5_inv havs with ⟨a1, a2, a3, a4, a5, rfl, ha1, ha2, ha3, ha4, ha5⟩
  cases eval_var_eq ha1 rfl; cases eval_var_eq ha2 rfl; cases eval_var_eq ha3 rfl
  cases eval_var_eq ha4 rfl; cases eval_var_eq ha5 rfl
  injection hplain_eq with hplain_eq'; subst hplain_eq'
  rcases eval_matchE_inv hkm with ⟨vk, hvk, hmk⟩
  cases eval_var_eq hvk rfl
  cases k with
  | axiomK =>
    have hm2 := matchClause_con_miss (by decide) hmk
    have hb := matchClause_default_inv hm2
    cases eval_var_eq hb rfl
    exact ⟨c6, c8, Val.con "False" [], rfl, hhbody, habody, Or.inl ⟨by decide, rfl⟩⟩
  | thmK =>
    have hm2 := matchClause_con_miss (by decide) hmk
    have hb := matchClause_default_inv hm2
    cases eval_var_eq hb rfl
    exact ⟨c6, c8, Val.con "False" [], rfl, hhbody, habody, Or.inl ⟨by decide, rfl⟩⟩
  | opaqueK =>
    have hm2 := matchClause_con_miss (by decide) hmk
    have hb := matchClause_default_inv hm2
    cases eval_var_eq hb rfl
    exact ⟨c6, c8, Val.con "False" [], rfl, hhbody, habody, Or.inl ⟨by decide, rfl⟩⟩
  | defK =>
    have hdef := matchClause_con_hit rfl hmk
    rcases eval_matchE_inv hdef with ⟨vm, hvm, hmm⟩
    rcases eval_global_inv hvm with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
    rw [hp.l_env_mode] at hmlook; injection hmlook with hmd; subst hmd
    rcases evalList_1_inv hmvs with ⟨m1, rfl, hm1⟩
    cases eval_var_eq hm1 rfl
    have hmeq := eval_env_mode_inv hmbody
    rw [hmeq] at hmm
    cases hmm with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      cases eval_var_eq hb rfl
      exact ⟨c6, c8, Val.con "False" [], rfl, hhbody, habody, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    | conMiss _ _ _ _ _ _ _ hmiss hmm2 =>
      have hmne : m ≠ Val.con "NatOff" [] := fun heq => hmiss [] heq rfl
      have hb := matchClause_default_inv hmm2
      rcases eval_con_inv hb with ⟨dvs, hdvs, hr⟩
      rcases evalList_9_inv hdvs with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, rfl,
        hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9⟩
      cases eval_var_eq hd1 rfl; cases eval_var_eq hd2 rfl; cases eval_var_eq hd3 rfl
      cases eval_var_eq hd4 rfl; cases eval_var_eq hd5 rfl; cases eval_var_eq hd7 rfl
      rcases eval_global_inv hd6 with ⟨hvs2, hd2, hhvs2, hhlook2, _, hhbody2⟩
      rw [hp.l_decl_height] at hhlook2; injection hhlook2 with hhd2; subst hhd2
      rcases evalList_3_inv hhvs2 with ⟨h21, h22, h23, rfl, hh21, hh22, hh23⟩
      cases eval_var_eq hh21 rfl; cases eval_var_eq hh22 rfl; cases eval_var_eq hh23 rfl
      rcases eval_global_inv hd8 with ⟨avs2, ad2, havs2, halook2, _, habody2⟩
      rw [hp.l_decl_axioms] at halook2; injection halook2 with had2; subst had2
      rcases evalList_5_inv havs2 with ⟨a21, a22, a23, a24, a25, rfl, ha21, ha22, ha23, ha24, ha25⟩
      cases eval_var_eq ha21 rfl; cases eval_var_eq ha22 rfl; cases eval_var_eq ha23 rfl
      cases eval_var_eq ha24 rfl; cases eval_var_eq ha25 rfl
      rcases eval_global_inv hd9 with ⟨nvs, nd, hnvs, hnlook, hnlen, hnbody⟩
      rcases evalList_2_inv hnvs with ⟨n1, n2, rfl, hn1, hn2⟩
      cases eval_var_eq hn1 rfl; cases eval_var_eq hn2 rfl
      injection hr with hr'; subst hr'
      let plainV := Val.con "Constant"
        [encodeName name, encodePlainKind .defK, us, ty, val, c6, hint, c8, Val.con "False" []]
      refine ⟨d6, d8, d9, rfl, hhbody2, habody2, Or.inr (Or.inr ⟨rfl, hmne, plainV, ?_⟩)⟩
      apply Eval.global _ _ _ [encodeEnv t m, plainV] nd _ _ hnlook hnlen hnbody
      apply EvalList.cons _ _ _ (encodeEnv t m) [plainV] (Eval.var _ _ _ rfl)
      apply EvalList.cons _ _ _ plainV [] (Eval.var _ _ _ rfl)
      exact EvalList.nil _

/-! ### 15. Top-level O-DECL-1 theorems (exported for self-verification) -/

/-- **O-DECL-1 (`check-fresh`, D-FRESH):** `check-fresh` returns a value only when
    `name ∉ dom(t)`. -/
theorem O_DECL_1_check_fresh_sound (t : MTree) (m : Val) (name : MName) {r : Val}
    (h : Eval prog [("env", encodeEnv t m), ("name", encodeName name)]
      fn_check_fresh.body (Result.val r)) :
    t.lookup name = none :=
  (eval_check_fresh_inv declProg_KCSlice t m name h).1

/-- **O-DECL-1 (`check-uparams`, D-UPARAMS):** `check-uparams` returns a value
    only when `us` is a list of ENC-1 names with no duplicates. -/
theorem O_DECL_1_check_uparams_sound (us r : Val)
    (h : Eval prog [("us", us)] fn_check_uparams.body (Result.val r)) :
    UParamsOk us :=
  eval_check_uparams_inv declProg_KCSlice h

/-- **O-DECL-1 (`check-closed`, D-CLOSED):** `check-closed` returns a value on
    `encodeExpr e` only when `e` has no loose bound variable and no free variable. -/
theorem O_DECL_1_check_closed_sound (e : MExpr) (r : Val)
    (h : Eval prog [("e", encodeExpr e)] fn_check_closed.body (Result.val r)) :
    ExprClosed e :=
  eval_check_closed_inv declProg_KCSlice h

/-- **O-DECL-1 (`check-hint`, SPEC §7.3):** `check-hint` returns a value only when
    `hint` has a valid reducibility hint shape and any non-`NoHint` hint is on `DefK`. -/
theorem O_DECL_1_check_hint_sound (kind hint r : Val)
    (h : Eval prog [("kind", kind), ("hint", hint)] fn_check_hint.body (Result.val r)) :
    ValidHint kind hint :=
  eval_check_hint_inv declProg_KCSlice h

/-- **O-DECL-1 (`name-insert` & `name-union`, ENC-7 / SPEC §9.5):** both operations
    preserve strict `nameCmp` ordering and compute exact set insertion and union. -/
theorem O_DECL_1_name_insert_union_sound (n : MName) (xs ys : List MName) (r1 r2 : Val)
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys) :
    (Eval prog [("n", encodeName n), ("xs", encodeNameList xs)]
      fn_name_insert.body (Result.val r1) →
      ∃ out : List MName, r1 = encodeNameList out ∧ StrictlySorted out ∧
        ∀ z, z ∈ out ↔ z = n ∨ z ∈ xs) ∧
    (Eval prog [("xs", encodeNameList xs), ("ys", encodeNameList ys)]
      fn_name_union.body (Result.val r2) →
      ∃ out : List MName, r2 = encodeNameList out ∧ StrictlySorted out ∧
        ∀ z, z ∈ out ↔ z ∈ xs ∨ z ∈ ys) :=
  ⟨eval_name_insert_sound declProg_KCSlice n xs hxs,
   eval_name_union_sound declProg_KCSlice xs ys hxs hys⟩

/-- **O-DECL-1 (`axioms-of-names`, ENC-7 / SPEC §9.5):** preserves `StrictlySorted`,
    requires every name to exist in `env`, and computes the exact transitive union
    of `constant-axioms`. -/
theorem O_DECL_1_axioms_of_names_sound (t : MTree) (m : Val) (henc7 : EnvAxiomsEnc7 t)
    (names acc : List MName) (r : Val) (hacc : StrictlySorted acc)
    (h : Eval prog [("env", encodeEnv t m), ("names", encodeNameList names), ("acc", encodeNameList acc)]
      fn_axioms_of_names.body (Result.val r)) :
    (∀ n ∈ names, (t.lookup n).isSome) ∧
    ∃ out : List MName,
      r = encodeNameList out ∧
      StrictlySorted out ∧
      (∀ z, z ∈ out ↔ z ∈ acc ∨ ∃ n ∈ names, ∃ ax, ConstantHasAxioms t n ax ∧ z ∈ ax) :=
  eval_axioms_of_names_sound declProg_KCSlice t m henc7 names acc hacc h

/-- **O-DECL-1 (`decl-height`, SPEC §7.3):** returns `0` for `AxiomK`/`ThmK`/`OpaqueK`,
    and `1 + maxHeight` over all `DefK` constants in `v` for `DefK` with `(Some v)`. -/
theorem O_DECL_1_decl_height_sound (t : MTree) (m : Val) :
    (∀ (k : MPlainKind) (val r : Val), k ≠ .defK →
      Eval prog [("env", encodeEnv t m), ("kind", encodePlainKind k), ("value", val)]
        fn_decl_height.body (Result.val r) →
      r = Val.int 0) ∧
    (∀ (v : MExpr) (r : Val), ExprAllConstNames v →
      Eval prog [("env", encodeEnv t m), ("kind", Val.con "DefK" []),
                 ("value", Val.con "Some" [encodeExpr v])]
        fn_decl_height.body (Result.val r) →
      ∃ (cs : List MName) (mh : Int),
        StrictlySorted cs ∧ (∀ n, n ∈ cs ↔ ExprHasConst n v) ∧
        MaxHeightRel t cs 0 mh ∧ r = Val.int (1 + mh)) :=
  ⟨fun k val r hne h => eval_decl_height_non_def t m k hne val r h,
   fun v _ hnames h => eval_decl_height_def declProg_KCSlice t m v hnames h⟩

/-- **O-DECL-1 (`check-kind`, D-AXIOM / D-DEF / D-THM / D-OPAQUE):**
    For any kernel program `p` extending `KCSlice` (`DeclProg p`), `check-kind`
    enforces the exact typing premises of every plain declaration kind (including
    `∀ V, u.eval V = 0`, i.e. `Prop`, for `ThmK` via O-LVL-1), and `unfolds?` is
    `(False)` for `AxiomK` and `OpaqueK`. -/
theorem O_DECL_1_check_kind_sound {p : Prog} (hp : DeclProg p)
    (s ty val r : Val) (k : MPlainKind)
    (h : Eval p [("s", s), ("kind", encodePlainKind k), ("type", ty), ("value", val)]
      fn_check_kind.body (Result.val r)) :
    CheckKindPremises p s ty val k ∧
    (∀ (cn cus cty cv ch chint cax cok ru : Val),
      (k = .axiomK ∨ k = .opaqueK) →
      Eval p [("c", Val.con "Constant"
        [cn, encodePlainKind k, cus, cty, cv, ch, chint, cax, cok])]
        fn_unfolds_p.body (Result.val ru) →
      ru = Val.con "False" []) := by
  refine ⟨eval_check_kind_inv hp s ty val r k h, ?_⟩
  intro cn cus cty cv ch chint cax cok ru hk hu
  rcases hk with rfl | rfl
  · exact eval_unfolds_p_false_of_non_unfold hp (fun h => by simp [encodePlainKind] at h) (fun h => by simp [encodePlainKind] at h) hu
  · exact eval_unfolds_p_false_of_non_unfold hp (fun h => by simp [encodePlainKind] at h) (fun h => by simp [encodePlainKind] at h) hu

/-- **O-DECL-1 (`make-constant`, SPEC §7.3, §9.5, NATOP-VALID):**
    Constructs `(Constant name kind us type value h hint ax ok)` with exact
    `decl-height`, exact strictly-sorted `decl-axioms` (inserting `name` iff `AxiomK`),
    and `ok = (False)` for non-`DefK` or `(NatOff)` mode, else `natop-valid?`. -/
theorem O_DECL_1_make_constant_sound {p : Prog} (hp : DeclProg p)
    (t : MTree) (m us ty val hint r : Val) (k : MPlainKind) (name : MName)
    (henc7 : EnvAxiomsEnc7 t)
    (hdeps_names : ∀ (env e acc v : Val),
      Eval p [("env", env), ("e", e), ("acc", acc)]
        (Expr.global "expr-dependencies-in" [Expr.var "env", Expr.var "e", Expr.var "acc"]) (Result.val v) →
      ∃ ns : List MName, v = encodeNameList ns)
    (hallowed_enc7 : ∀ (ax0 : List MName) (v : Val),
      StrictlySorted ax0 →
      Eval p [("env", encodeEnv t m), ("acc", encodeNameList ax0)]
        (Expr.global "allowed-assumptions" [Expr.var "env", Expr.var "acc"]) (Result.val v) →
      ∃ ax1 : List MName, v = encodeNameList ax1 ∧ StrictlySorted ax1 ∧
        ∀ z, z ∈ ax0 → z ∈ ax1)
    (h : Eval p
      [("env", encodeEnv t m),
       ("decl", Val.con "Declaration" [encodePlainKind k, encodeName name, us, ty, val, hint])]
      fn_make_constant.body (Result.val r)) :
    ∃ (hval okval : Val) (names ax0 ax1 out : List MName),
      r = Val.con "Constant"
        [encodeName name, encodePlainKind k, us, ty, val, hval, hint, encodeNameList out, okval] ∧
      Eval p [("env", encodeEnv t m), ("kind", encodePlainKind k), ("value", val)]
        fn_decl_height.body (Result.val hval) ∧
      (∀ n ∈ names, (t.lookup n).isSome) ∧
      StrictlySorted ax0 ∧
      (∀ z, z ∈ ax0 ↔ ∃ n ∈ names, ∃ ax, ConstantHasAxioms t n ax ∧ z ∈ ax) ∧
      StrictlySorted ax1 ∧
      (∀ z, z ∈ ax0 → z ∈ ax1) ∧
      StrictlySorted out ∧
      (match k with
       | .axiomK => ∀ z, z ∈ out ↔ z = name ∨ z ∈ ax1
       | _       => out = ax1) ∧
      ((k ≠ .defK ∧ okval = Val.con "False" []) ∨
       (k = .defK ∧ m = Val.con "NatOff" [] ∧ okval = Val.con "False" []) ∨
       (k = .defK ∧ m ≠ Val.con "NatOff" [] ∧
        ∃ plain : Val,
          Eval p [("env", encodeEnv t m), ("plain", plain)]
            (Expr.global "natop-valid?" [Expr.var "env", Expr.var "plain"])
            (Result.val okval))) := by
  rcases eval_make_constant_inv hp t m us ty val hint r k name h with
    ⟨hval, axval, okval, rfl, hh, hax, hok⟩
  rcases eval_decl_axioms_inv hp t m ty val axval k name henc7 hdeps_names hallowed_enc7 hax with
    ⟨names, ax0, ax1, out, hnin, hs0, hm0, hs1, hsub, rfl, hsout, hmout⟩
  cases k <;>
    exact ⟨hval, okval, names, ax0, ax1, out, rfl, hh, hnin, hs0, hm0, hs1, hsub, hsout, hmout, hok⟩

/-- **O-DECL-1 (`check-declaration`, SPEC §7.1–§7.7, §9.5):**
    Top-level soundness of `check-declaration` for any kernel program `p` extending
    `KCSlice` (`DeclProg p`). On an ENC-5 environment `t`:
    - `(InductiveDecl us p types claims)`: delegates directly to `check-inductive`.
    - `(QuotDecl name us type q)`: delegates directly to `check-quot`.
    - `(Declaration kind name us type value hint)` with `kind ∈ {AxiomK, DefK, ThmK, OpaqueK}`:
      returns `(Ok env')` only when:
      1. D-FRESH: `t.lookup name = none`;
      2. D-UPARAMS: `UParamsOk us` (list of ENC-1 names, pairwise distinct);
      3. D-CLOSED: `ty` is closed (`ty.Closed`) and if `val = Some v` then `v.Closed`;
      4. Hint: `ValidHint (encodePlainKind k) hint`;
      5. Typing premises: `CheckKindPremises p (Scope env us ectx) (encodeExpr ty) val k`
         (D-AXIOM, D-DEF, D-THM with `Prop` level 0, D-OPAQUE);
      6. Constant construction + ENC-5 extension: `env' = encodeEnv t' m` with `t'.AVL`,
         `t'.lookup name = some c` where `c` is the exact `make-constant` result, and
         all other keys in `t` are unchanged. -/
theorem O_DECL_1_check_declaration_sound {p : Prog} (hp : DeclProg p)
    (t : MTree) (m env' : Val) (havl : t.AVL) :
    (∀ (us np types claims : Val),
      Eval p [("env", encodeEnv t m),
              ("decl", Val.con "InductiveDecl" [us, np, types, claims])]
        fn_check_declaration.body (Result.val (Val.con "Ok" [env'])) →
      Eval p [("env", encodeEnv t m), ("us", us), ("p", np), ("types", types), ("claims", claims)]
        (Expr.global "check-inductive"
          [Expr.var "env", Expr.var "us", Expr.var "p", Expr.var "types", Expr.var "claims"])
        (Result.val (Val.con "Ok" [env']))) ∧
    (∀ (name us ty q : Val),
      Eval p [("env", encodeEnv t m),
              ("decl", Val.con "QuotDecl" [name, us, ty, q])]
        fn_check_declaration.body (Result.val (Val.con "Ok" [env'])) →
      Eval p [("env", encodeEnv t m), ("name", name), ("us", us), ("type", ty), ("q", q)]
        (Expr.global "check-quot"
          [Expr.var "env", Expr.var "name", Expr.var "us", Expr.var "type", Expr.var "q"])
        (Result.val (Val.con "Ok" [env']))) ∧
    (∀ (k : MPlainKind) (name : MName) (us hint : Val) (ty : MExpr) (val : Option MExpr),
      let valV := match val with | none => Val.con "None" [] | some v => Val.con "Some" [encodeExpr v]
      Eval p [("env", encodeEnv t m),
              ("decl", Val.con "Declaration"
                [encodePlainKind k, encodeName name, us, encodeExpr ty, valV, hint])]
        fn_check_declaration.body (Result.val (Val.con "Ok" [env'])) →
      t.lookup name = none ∧
      UParamsOk us ∧
      ExprClosed ty ∧
      (∀ v, val = some v → ExprClosed v) ∧
      ValidHint (encodePlainKind k) hint ∧
      (∃ ectx : Val,
        CheckKindPremises p (Val.con "Scope" [encodeEnv t m, us, ectx]) (encodeExpr ty) valV k) ∧
      (∃ (t' : MTree) (hval axval okval : Val),
        let c := Val.con "Constant"
          [encodeName name, encodePlainKind k, us, encodeExpr ty, valV, hval, hint, axval, okval]
        env' = encodeEnv t' m ∧
        t'.AVL ∧
        t'.lookup name = some c ∧
        (∀ other, other ≠ name → t'.lookup other = t.lookup other) ∧
        Eval p [("env", encodeEnv t m), ("kind", encodePlainKind k), ("value", valV)]
          fn_decl_height.body (Result.val hval) ∧
        Eval p [("env", encodeEnv t m), ("kind", encodePlainKind k),
                ("name", encodeName name), ("type", encodeExpr ty), ("value", valV)]
          fn_decl_axioms.body (Result.val axval) ∧
        ((k ≠ .defK ∧ okval = Val.con "False" []) ∨
         (k = .defK ∧ m = Val.con "NatOff" [] ∧ okval = Val.con "False" []) ∨
         (k = .defK ∧ m ≠ Val.con "NatOff" [] ∧
          ∃ plain : Val,
            Eval p [("env", encodeEnv t m), ("plain", plain)]
              (Expr.global "natop-valid?" [Expr.var "env", Expr.var "plain"])
              (Result.val okval))))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Branch 1: InductiveDecl
    intro us np types claims h
    unfold fn_check_declaration at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vd, hvd, hmd⟩
    cases eval_var_eq hvd rfl
    have hb := matchClause_con_hit rfl hmd
    rcases eval_global_inv hb with ⟨ivs, id, hivs, hilook, hilen, hibody⟩
    rcases evalList_5_inv hivs with ⟨i1, i2, i3, i4, i5, rfl, hi1, hi2, hi3, hi4, hi5⟩
    cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl; cases eval_var_eq hi3 rfl
    cases eval_var_eq hi4 rfl; cases eval_var_eq hi5 rfl
    apply Eval.global _ _ _ [encodeEnv t m, us, np, types, claims] id _ _ hilook hilen hibody
    apply EvalList.cons _ _ _ (encodeEnv t m) _ (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ us _ (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ np _ (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ types _ (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ claims [] (Eval.var _ _ _ rfl)
    exact EvalList.nil _
  · -- Branch 2: QuotDecl
    intro name us ty q h
    unfold fn_check_declaration at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vd, hvd, hmd⟩
    cases eval_var_eq hvd rfl
    have hm2 := matchClause_con_miss (by decide) hmd
    have hb := matchClause_con_hit rfl hm2
    rcases eval_global_inv hb with ⟨qvs, qd, hqvs, hqlook, hqlen, hqbody⟩
    rcases evalList_5_inv hqvs with ⟨q1, q2, q3, q4, q5, rfl, hq1, hq2, hq3, hq4, hq5⟩
    cases eval_var_eq hq1 rfl; cases eval_var_eq hq2 rfl; cases eval_var_eq hq3 rfl
    cases eval_var_eq hq4 rfl; cases eval_var_eq hq5 rfl
    apply Eval.global _ _ _ [encodeEnv t m, name, us, ty, q] qd _ _ hqlook hqlen hqbody
    apply EvalList.cons _ _ _ (encodeEnv t m) _ (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ name _ (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ us _ (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ ty _ (Eval.var _ _ _ rfl)
    apply EvalList.cons _ _ _ q [] (Eval.var _ _ _ rfl)
    exact EvalList.nil _
  · -- Branch 3: Declaration
    intro k name us hint ty val valV h
    unfold fn_check_declaration at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vd, hvd, hmd⟩
    cases eval_var_eq hvd rfl
    have hm2 := matchClause_con_miss (by decide) hmd
    have hm3 := matchClause_con_miss (by decide) hm2
    have hdecl := matchClause_con_hit rfl hm3
    -- 1. let fresh = check-fresh env name
    rcases eval_letE_inv hdecl with ⟨vfresh, hvfresh, hlet2⟩
    rcases eval_global_inv hvfresh with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
    rw [hp.l_check_fresh] at hflook; injection hflook with hfd; subst hfd
    rcases evalList_2_inv hfvs with ⟨f1, f2, rfl, hf1, hf2⟩
    cases eval_var_eq hf1 rfl; cases eval_var_eq hf2 rfl
    have hfresh : t.lookup name = none := (eval_check_fresh_inv hp t m name hfbody).1
    -- 2. let params = check-uparams us
    rcases eval_letE_inv hlet2 with ⟨vparams, hvparams, hlet3⟩
    rcases eval_global_inv hvparams with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
    rw [hp.l_check_uparams] at hplook; injection hplook with hpd; subst hpd
    rcases evalList_1_inv hpvs with ⟨p1, rfl, hp1⟩
    cases eval_var_eq hp1 rfl
    have huparams : UParamsOk us := eval_check_uparams_inv hp hpbody
    -- 3. let closed-type = check-closed type
    rcases eval_letE_inv hlet3 with ⟨vct, hvct, hlet4⟩
    rcases eval_global_inv hvct with ⟨ctvs, ctd, hctvs, hctlook, _, hctbody⟩
    rw [hp.l_check_closed] at hctlook; injection hctlook with hctd; subst hctd
    rcases evalList_1_inv hctvs with ⟨ct1, rfl, hct1⟩
    cases eval_var_eq hct1 rfl
    have hty_closed : ExprClosed ty := eval_check_closed_inv hp hctbody
    -- 4. let closed-value = match value ...
    rcases eval_letE_inv hlet4 with ⟨vcv, hvcv, hlet5⟩
    have hval_closed : ∀ v, val = some v → ExprClosed v := by
      intro v hval_eq
      subst hval_eq
      rcases eval_matchE_inv hvcv with ⟨vv, hvv, hmv⟩
      cases eval_var_eq hvv rfl
      have hmv2 := matchClause_con_miss (by decide) hmv
      have hb := matchClause_con_hit rfl hmv2
      rcases eval_global_inv hb with ⟨cvvs, cvd, hcvvs, hcvlook, _, hcvbody⟩
      rw [hp.l_check_closed] at hcvlook; injection hcvlook with hcvd; subst hcvd
      rcases evalList_1_inv hcvvs with ⟨cv1, rfl, hcv1⟩
      cases eval_var_eq hcv1 rfl
      exact eval_check_closed_inv hp hcvbody
    -- 5. let good-hint = check-hint kind hint
    rcases eval_letE_inv hlet5 with ⟨vhint, hvhint, hlet6⟩
    rcases eval_global_inv hvhint with ⟨hvs, hd, hhvs, hhlook, _, hhbody⟩
    rw [hp.l_check_hint] at hhlook; injection hhlook with hhd; subst hhd
    rcases evalList_2_inv hhvs with ⟨h1, h2, rfl, hh1, hh2⟩
    cases eval_var_eq hh1 rfl; cases eval_var_eq hh2 rfl
    have hhint_ok : ValidHint (encodePlainKind k) hint := eval_check_hint_inv hp hhbody
    -- 6. let s = Scope env us (empty-context)
    rcases eval_letE_inv hlet6 with ⟨vs_scope, hvs_scope, hlet7⟩
    rcases eval_con_inv hvs_scope with ⟨svs, hsvs, hs_eq⟩
    rcases evalList_3_inv hsvs with ⟨s1, s2, sectx, rfl, hs1, hs2, _⟩
    cases eval_var_eq hs1 rfl; cases eval_var_eq hs2 rfl
    injection hs_eq with hs_eq'; subst hs_eq'
    -- 7. let checked = check-kind s kind type value
    rcases eval_letE_inv hlet7 with ⟨vchk, hvchk, hok⟩
    rcases eval_global_inv hvchk with ⟨kvs, kd, hkvs, hklook, _, hkbody⟩
    rw [hp.l_check_kind] at hklook; injection hklook with hkd; subst hkd
    rcases evalList_4_inv hkvs with ⟨k1, k2, k3, k4, rfl, hk1, hk2, hk3, hk4⟩
    cases eval_var_eq hk1 rfl; cases eval_var_eq hk2 rfl
    cases eval_var_eq hk3 rfl; cases eval_var_eq hk4 rfl
    have hkind_ok : CheckKindPremises p (Val.con "Scope" [encodeEnv t m, us, sectx])
        (encodeExpr ty) valV k := eval_check_kind_inv hp _ _ _ _ k hkbody
    -- 8. Ok (env-insert env name (make-constant env decl))
    rcases eval_con_inv hok with ⟨okvs, hokvs, hok_eq⟩
    rcases evalList_1_inv hokvs with ⟨v_env', rfl, hv_env'⟩
    injection hok_eq with hok_eq'; injection hok_eq' with _ hok_eq''
    injection hok_eq'' with h_env'_eq; subst h_env'_eq
    rcases eval_global_inv hv_env' with ⟨ivs, id, hivs, hilook, _, hibody⟩
    rw [hp.l_env_insert] at hilook; injection hilook with hid; subst hid
    rcases evalList_3_inv hivs with ⟨i1, i2, i3, rfl, hi1, hi2, hi3⟩
    cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl
    rcases eval_global_inv hi3 with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
    rw [hp.l_make_constant] at hmlook; injection hmlook with hmd; subst hmd
    rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2⟩
    cases eval_var_eq hm1 rfl; cases eval_var_eq hm2 rfl
    rcases eval_make_constant_inv hp t m us (encodeExpr ty) valV hint i3 k name hmbody with
      ⟨hval, axval, okval, rfl, hdh, hda, hdok⟩
    rcases hp.envInsertSound t m _ env' name havl hfresh hibody with
      ⟨t', ht'eq, ht'avl, ht'look, ht'other⟩
    exact ⟨hfresh, huparams, hty_closed, hval_closed, hhint_ok,
           ⟨sectx, hkind_ok⟩,
           ⟨t', hval, axval, okval, ht'eq, ht'avl, ht'look, ht'other, hdh, hda, hdok⟩⟩

end Lean4Lisp.Proofs.O_DECL_1
