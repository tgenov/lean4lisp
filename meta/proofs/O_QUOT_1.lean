-- meta/proofs/O_QUOT_1.lean -- Mechanised Lean 4 proof of obligation O-QUOT-1
-- directly over the auto-exported KC AST of kernel/quot.kc (and kernel/decl.kc).
--
-- Proves (sorry-free, checked against Lean4Lisp.Kernel.prog):
--   1. O_QUOT_1_quot_uparams_ok_iff (kernel/quot.kc, Q-INIT / D-UPARAMS):
--        quot-uparams-ok? returns (True) iff us has the exact required universe
--        parameter count (1 for QType/QCtor/QInd, 2 for QLift), every element
--        is an ENC-1 name, and the names are pairwise distinct.
--   2. O_QUOT_1_eq_shape_ok_sound (kernel/quot.kc, Q-INIT):
--        eq-shape-ok? returns (True) only when Eq and Eq.refl exist in the
--        environment with their exact canonical InductiveK / CtorK shapes,
--        universe parameter counts, and de Bruijn types.
--   3. O_QUOT_1_quot_prereqs_ok_sound (kernel/quot.kc, Q-INIT / R-QUOT-1):
--        quot-prereqs-ok? returns (True) only when all prerequisite quotient
--        constants have genuine (QuotK _) provenance in the environment
--        (Quot : QType for QCtor/QLift/QInd, and Quot.mk : QCtor for QInd).
--   4. O_QUOT_1_quot_type_exact (kernel/quot.kc, SPEC §7.6):
--        quot-type evaluates to the exact canonical Lean 4 de Bruijn type for
--        each of QType, QCtor, QLift, and QInd.
--   5. O_QUOT_1_check_quot_sound (kernel/quot.kc, D-FRESH & Q-INIT):
--        for any kernel program extending KCSlice (satisfying O-ENV-1),
--        check-quot returning (Ok env') implies freshness, fixed name, exact
--        universe parameters, Eq/Eq.refl shape, prerequisite QuotK provenance,
--        canonical type, ensure-sort(infer s type) success, and ENC-5-preserving
--        environment extension with the new (QuotK q) constant.

import KCSlice
import O_LVL_1
import O_ENV_1

namespace Lean4Lisp.Proofs.O_QUOT_1

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.Slice Lean4Lisp.Proofs.O_LVL_1 Lean4Lisp.Proofs.O_ENV_1

/-! ### 1. Program lookup lemmas (by reflection on `Lean4Lisp.Kernel.prog`) -/

section Lookups
set_option maxRecDepth 4096

theorem lookup_length : lookupProg prog "length" = some fn_length := rfl
theorem lookup_member_p : lookupProg prog "member?" = some fn_member_p := rfl
theorem lookup_codepoints_p : lookupProg prog "codepoints?" = some fn_codepoints_p := rfl
theorem lookup_name_p : lookupProg prog "name?" = some fn_name_p := rfl
theorem lookup_distinct_p : lookupProg prog "distinct?" = some fn_distinct_p := rfl
theorem lookup_name_list_p : lookupProg prog "name-list?" = some fn_name_list_p := rfl
theorem lookup_check_fresh : lookupProg prog "check-fresh" = some fn_check_fresh := rfl
theorem lookup_constant_kind : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
theorem lookup_constant_uparams : lookupProg prog "constant-uparams" = some fn_constant_uparams := rfl
theorem lookup_constant_type : lookupProg prog "constant-type" = some fn_constant_type := rfl
theorem lookup_nm2 : lookupProg prog "nm2" = some fn_nm2 := rfl
theorem lookup_quot_name : lookupProg prog "quot-name" = some fn_quot_name := rfl
theorem lookup_quot_uparams_ok_p : lookupProg prog "quot-uparams-ok?" = some fn_quot_uparams_ok_p := rfl
theorem lookup_quot_has_kind_p : lookupProg prog "quot-has-kind?" = some fn_quot_has_kind_p := rfl
theorem lookup_quot_prereqs_ok_p : lookupProg prog "quot-prereqs-ok?" = some fn_quot_prereqs_ok_p := rfl
theorem lookup_eq_type : lookupProg prog "eq-type" = some fn_eq_type := rfl
theorem lookup_eq_refl_type : lookupProg prog "eq-refl-type" = some fn_eq_refl_type := rfl
theorem lookup_eq_shape_ok_p : lookupProg prog "eq-shape-ok?" = some fn_eq_shape_ok_p := rfl
theorem lookup_rel_type : lookupProg prog "rel-type" = some fn_rel_type := rfl
theorem lookup_quot_app : lookupProg prog "quot-app" = some fn_quot_app := rfl
theorem lookup_quot_type_for : lookupProg prog "quot-type-for" = some fn_quot_type_for := rfl
theorem lookup_quot_type : lookupProg prog "quot-type" = some fn_quot_type := rfl
theorem lookup_check_quot : lookupProg prog "check-quot" = some fn_check_quot := rfl

end Lookups

/-! ### 2. Big-step `Eval` & `MatchClause` inversion helpers (parameterized by `p : Prog`) -/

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
  rcases evalList_cons_inv hr4 with ⟨v5, r5, rfl, h5, hr5⟩
  rcases evalList_cons_inv hr5 with ⟨v6, r6, rfl, h6, hr6⟩
  rcases evalList_3_inv hr6 with ⟨v7, v8, v9, rfl, h7, h8, h9⟩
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

private theorem vargs_4_of_len4 {a b c d : String} {vargs : List Val}
    (h : ([a, b, c, d] : List String).length = vargs.length) :
    ∃ v1 v2 v3 v4, vargs = [v1, v2, v3, v4] := by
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
          | nil => exact ⟨v1, v2, v3, v4, rfl⟩
          | cons _ _ => simp at h

private theorem vargs_7_of_len7 {a b c d e f g : String} {vargs : List Val}
    (h : ([a, b, c, d, e, f, g] : List String).length = vargs.length) :
    ∃ v1 v2 v3 v4 v5 v6 v7, vargs = [v1, v2, v3, v4, v5, v6, v7] := by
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
                | nil => exact ⟨v1, v2, v3, v4, v5, v6, v7, rfl⟩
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

/-- Helper for inverting `(and e1 e2) ⇓ (True)` which desugars to
    `(match e1 ((True) e2) ((False) (False)))`. -/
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

/-- Helper for inverting `equal a b ⇓ (True)`. -/
private theorem eval_equal_true_inv {p : Prog} {env : Env} {e1 e2 : Expr}
    (h : Eval p env (Expr.prim "equal" [e1, e2]) (Result.val (Val.con "True" []))) :
    ∃ v1 v2, Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧ v1 = v2 := by
  rcases eval_prim_inv h with ⟨vs, hvs, hp⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  simp only [evalPrim] at hp
  cases heq : valEq v1 v2 with
  | none => rw [heq] at hp; simp [typeError] at hp
  | some b =>
    rw [heq] at hp
    cases b with
    | false => simp [boolVal] at hp
    | true => exact ⟨v1, v2, h1, h2, valEq_eq_some_true v1 v2 heq⟩

/-- Helper for inverting `= e1 e2 ⇓ (True)`. -/
private theorem eval_int_eq_true_inv {p : Prog} {env : Env} {e1 e2 : Expr}
    (h : Eval p env (Expr.prim "=" [e1, e2]) (Result.val (Val.con "True" []))) :
    ∃ a b : Int, Eval p env e1 (Result.val (Val.int a)) ∧
      Eval p env e2 (Result.val (Val.int b)) ∧ a = b := by
  rcases eval_prim_inv h with ⟨vs, hvs, hp⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases v1 with
  | con _ _ => simp [evalPrim, typeError] at hp
  | closure _ _ _ => simp [evalPrim, typeError] at hp
  | int a =>
    cases v2 with
    | con _ _ => simp [evalPrim, typeError] at hp
    | closure _ _ _ => simp [evalPrim, typeError] at hp
    | int b =>
      simp only [evalPrim] at hp
      cases hab : (a == b) with
      | false => rw [hab] at hp; simp [boolVal] at hp
      | true => exact ⟨a, b, h1, h2, eq_of_beq hab⟩

/-! ### 3. Mathematical domain, canonical names, and canonical de Bruijn types -/

/-- The four quotient constant kinds (`kernel/quot.kc`). -/
inductive MQuotKind where
  | qType
  | qCtor
  | qLift
  | qInd
  deriving DecidableEq

def encodeQuotKind : MQuotKind → Val
  | .qType => Val.con "QType" []
  | .qCtor => Val.con "QCtor" []
  | .qLift => Val.con "QLift" []
  | .qInd  => Val.con "QInd" []

def encodeValList : List Val → Val
  | [] => Val.con "Nil" []
  | x :: xs => Val.con "Cons" [x, encodeValList xs]

/-- Fixed names in `kernel/quot.kc`. -/
def csEq   : List Int := [69, 113]
def csRefl : List Int := [114, 101, 102, 108]
def csQuot : List Int := [81, 117, 111, 116]
def csMk   : List Int := [109, 107]
def csLift : List Int := [108, 105, 102, 116]
def csInd  : List Int := [105, 110, 100]

def nameEq       : MName := .str .anon csEq
def nameEqRefl   : MName := .str (.str .anon csEq) csRefl
def nameQuot     : MName := .str .anon csQuot
def nameQuotMk   : MName := .str (.str .anon csQuot) csMk
def nameQuotLift : MName := .str (.str .anon csQuot) csLift
def nameQuotInd  : MName := .str (.str .anon csQuot) csInd

def quotName : MQuotKind → MName
  | .qType => nameQuot
  | .qCtor => nameQuotMk
  | .qLift => nameQuotLift
  | .qInd  => nameQuotInd

/-- ENC-1 well-formed names (accepted by `name?` in `kernel/name.kc`). -/
inductive IsEnc1Name : Val → Prop where
  | anon : IsEnc1Name (Val.con "Anon" [])
  | str {p : Val} {cs : List Int} :
      IsEnc1Name p → IsEnc1Name (Val.con "Str" [p, encodeIntList cs])
  | num {p : Val} {k : Int} :
      0 ≤ k → IsEnc1Name p → IsEnc1Name (Val.con "Num" [p, Val.int k])

/-- Exact universe parameter condition for a quotient constant (SPEC §7.6, D-UPARAMS). -/
def QuotUParamsOk (us : Val) : MQuotKind → Prop
  | .qLift => ∃ u v : Val, us = encodeValList [u, v] ∧ IsEnc1Name u ∧ IsEnc1Name v ∧ u ≠ v
  | .qType => ∃ u : Val, us = encodeValList [u] ∧ IsEnc1Name u
  | .qCtor => ∃ u : Val, us = encodeValList [u] ∧ IsEnc1Name u
  | .qInd  => ∃ u : Val, us = encodeValList [u] ∧ IsEnc1Name u

/-- Canonical de Bruijn `Eq.{w}` type: `Π (α : Sort w) (a b : α), Prop`. -/
def eqTypeVal (w : Val) : Val :=
  Val.con "Pi" [Val.con "Sort" [w],
    Val.con "Pi" [Val.con "BVar" [Val.int 0],
      Val.con "Pi" [Val.con "BVar" [Val.int 1],
        Val.con "Sort" [Val.con "Zero" []]]]]

/-- Canonical de Bruijn `Eq.refl.{w}` type: `Π (α : Sort w) (a : α), Eq.{w} α a a`. -/
def eqReflTypeVal (w : Val) : Val :=
  Val.con "Pi" [Val.con "Sort" [w],
    Val.con "Pi" [Val.con "BVar" [Val.int 0],
      Val.con "App" [
        Val.con "App" [
          Val.con "App" [
            Val.con "Const" [encodeName nameEq, encodeValList [w]],
            Val.con "BVar" [Val.int 1]],
          Val.con "BVar" [Val.int 0]],
        Val.con "BVar" [Val.int 0]]]]

/-- Canonical de Bruijn relation type `α → α → Prop` where `α` is `(BVar k)`. -/
def relTypeVal (k : Int) : Val :=
  Val.con "Pi" [Val.con "BVar" [Val.int k],
    Val.con "Pi" [Val.con "BVar" [Val.int (k + 1)],
      Val.con "Sort" [Val.con "Zero" []]]]

/-- Canonical de Bruijn `Quot.{u} a r`. -/
def quotAppVal (u a r : Val) : Val :=
  Val.con "App" [
    Val.con "App" [
      Val.con "Const" [encodeName nameQuot, encodeValList [u]],
      a],
    r]

/-- Canonical `Quot.{u}` type (SPEC §7.6, format 3.1.0). -/
def quotTypeQType (un : Val) : Val :=
  let u := Val.con "Param" [un]
  Val.con "Pi" [Val.con "Sort" [u],
    Val.con "Pi" [relTypeVal 0,
      Val.con "Sort" [u]]]

/-- Canonical `Quot.{u}` type in format 3.2.0 (`Sort (max 1 u)`). -/
def quotTypeQTypeV32 (un : Val) : Val :=
  let u := Val.con "Param" [un]
  Val.con "Pi" [Val.con "Sort" [u],
    Val.con "Pi" [relTypeVal 0,
      Val.con "Sort" [Val.con "Max" [Val.con "Succ" [Val.con "Zero" []], u]]]]

/-- Canonical `Quot.mk.{u}` type (SPEC §7.6). -/
def quotTypeQCtor (un : Val) : Val :=
  let u := Val.con "Param" [un]
  Val.con "Pi" [Val.con "Sort" [u],
    Val.con "Pi" [relTypeVal 0,
      Val.con "Pi" [Val.con "BVar" [Val.int 1],
        quotAppVal u (Val.con "BVar" [Val.int 2]) (Val.con "BVar" [Val.int 1])]]]

/-- Canonical `Quot.lift.{u, v}` type (SPEC §7.6). -/
def quotTypeQLift (un vn : Val) : Val :=
  let u := Val.con "Param" [un]
  let v := Val.con "Param" [vn]
  Val.con "Pi" [Val.con "Sort" [u],
    Val.con "Pi" [relTypeVal 0,
      Val.con "Pi" [Val.con "Sort" [v],
        Val.con "Pi" [Val.con "Pi" [Val.con "BVar" [Val.int 2], Val.con "BVar" [Val.int 1]],
          Val.con "Pi" [
            Val.con "Pi" [Val.con "BVar" [Val.int 3],
              Val.con "Pi" [Val.con "BVar" [Val.int 4],
                Val.con "Pi" [
                  Val.con "App" [
                    Val.con "App" [Val.con "BVar" [Val.int 4], Val.con "BVar" [Val.int 1]],
                    Val.con "BVar" [Val.int 0]],
                  Val.con "App" [
                    Val.con "App" [
                      Val.con "App" [
                        Val.con "Const" [encodeName nameEq, encodeValList [v]],
                        Val.con "BVar" [Val.int 4]],
                      Val.con "App" [Val.con "BVar" [Val.int 3], Val.con "BVar" [Val.int 2]]],
                    Val.con "App" [Val.con "BVar" [Val.int 3], Val.con "BVar" [Val.int 1]]]]]],
            Val.con "Pi" [
              quotAppVal u (Val.con "BVar" [Val.int 4]) (Val.con "BVar" [Val.int 3]),
              Val.con "BVar" [Val.int 3]]]]]]]

/-- Canonical `Quot.ind.{u}` type (SPEC §7.6). -/
def quotTypeQInd (un : Val) : Val :=
  let u := Val.con "Param" [un]
  Val.con "Pi" [Val.con "Sort" [u],
    Val.con "Pi" [relTypeVal 0,
      Val.con "Pi" [
        Val.con "Pi" [
          quotAppVal u (Val.con "BVar" [Val.int 1]) (Val.con "BVar" [Val.int 0]),
          Val.con "Sort" [Val.con "Zero" []]],
        Val.con "Pi" [
          Val.con "Pi" [Val.con "BVar" [Val.int 2],
            Val.con "App" [Val.con "BVar" [Val.int 1],
              Val.con "App" [
                Val.con "App" [
                  Val.con "App" [
                    Val.con "Const" [encodeName nameQuotMk, encodeValList [u]],
                    Val.con "BVar" [Val.int 3]],
                  Val.con "BVar" [Val.int 2]],
                Val.con "BVar" [Val.int 0]]]],
          Val.con "Pi" [
            quotAppVal u (Val.con "BVar" [Val.int 3]) (Val.con "BVar" [Val.int 2]),
            Val.con "App" [Val.con "BVar" [Val.int 2], Val.con "BVar" [Val.int 0]]]]]]]

/-- Canonical quotient type indexed by `q` and universe parameter list `us`. -/
def HasCanonicalQuotType (q : MQuotKind) (us ty : Val) : Prop :=
  match q with
  | .qType => ∃ u, us = encodeValList [u] ∧ (ty = quotTypeQType u ∨ ty = quotTypeQTypeV32 u)
  | .qCtor => ∃ u, us = encodeValList [u] ∧ ty = quotTypeQCtor u
  | .qLift => ∃ u v, us = encodeValList [u, v] ∧ ty = quotTypeQLift u v
  | .qInd  => ∃ u, us = encodeValList [u] ∧ ty = quotTypeQInd u

/-- Exact canonical shape of `Eq` and `Eq.refl` in the environment (SPEC §7.6 Q-INIT). -/
def EqShapeOk (t : MTree) : Prop :=
  ∃ (eq_n eq_v eq_h eq_hint eq_ax eq_ok : Val)
    (isRec isRefl lvl w : Val)
    (refl_n refl_v refl_h refl_hint refl_ax refl_ok : Val)
    (induct cidx np nf w2 : Val),
    t.lookup nameEq = some (Val.con "Constant"
      [eq_n,
       Val.con "InductiveK" [Val.int 2, Val.int 1,
         encodeValList [encodeName nameEq],
         encodeValList [encodeName nameEqRefl],
         isRec, isRefl, lvl],
       encodeValList [w],
       eqTypeVal (Val.con "Param" [w]),
       eq_v, eq_h, eq_hint, eq_ax, eq_ok]) ∧
    t.lookup nameEqRefl = some (Val.con "Constant"
      [refl_n,
       Val.con "CtorK" [induct, cidx, np, nf],
       encodeValList [w2],
       eqReflTypeVal (Val.con "Param" [w2]),
       refl_v, refl_h, refl_hint, refl_ax, refl_ok])

/-- Genuine `(QuotK q)` provenance for `name` in `t`. -/
def HasQuotKind (t : MTree) (name : MName) (q : MQuotKind) : Prop :=
  ∃ (cn cus cty cv ch chint cax cok : Val),
    t.lookup name = some (Val.con "Constant"
      [cn, Val.con "QuotK" [encodeQuotKind q], cus, cty, cv, ch, chint, cax, cok])

/-- Prerequisite quotient provenance invariant (Q-INIT / R-QUOT-1). -/
def QuotPrereqsOk (t : MTree) : MQuotKind → Prop
  | .qType => True
  | .qCtor => HasQuotKind t nameQuot .qType
  | .qLift => HasQuotKind t nameQuot .qType
  | .qInd  => HasQuotKind t nameQuot .qType ∧ HasQuotKind t nameQuotMk .qCtor

/-! ### 4. Program interface (`QuotProg p`) and `KCSlice` instantiation -/

/-- Any KC program extending the `KCSlice` quotient/decl/env/name/level fragment
    and satisfying the O-ENV-1 lookup contract. -/
structure QuotProg (p : Prog) : Prop where
  l_not              : lookupProg p "not" = some fn_not
  l_length           : lookupProg p "length" = some fn_length
  l_member_p         : lookupProg p "member?" = some fn_member_p
  l_codepoints_p     : lookupProg p "codepoints?" = some fn_codepoints_p
  l_name_p           : lookupProg p "name?" = some fn_name_p
  l_distinct_p       : lookupProg p "distinct?" = some fn_distinct_p
  l_name_list_p      : lookupProg p "name-list?" = some fn_name_list_p
  l_check_fresh      : lookupProg p "check-fresh" = some fn_check_fresh
  l_constant_kind    : lookupProg p "constant-kind" = some fn_constant_kind
  l_constant_uparams : lookupProg p "constant-uparams" = some fn_constant_uparams
  l_constant_type    : lookupProg p "constant-type" = some fn_constant_type
  l_nm2              : lookupProg p "nm2" = some fn_nm2
  l_quot_name        : lookupProg p "quot-name" = some fn_quot_name
  l_quot_uparams_ok  : lookupProg p "quot-uparams-ok?" = some fn_quot_uparams_ok_p
  l_quot_has_kind    : lookupProg p "quot-has-kind?" = some fn_quot_has_kind_p
  l_quot_prereqs_ok  : lookupProg p "quot-prereqs-ok?" = some fn_quot_prereqs_ok_p
  l_eq_type          : lookupProg p "eq-type" = some fn_eq_type
  l_eq_refl_type     : lookupProg p "eq-refl-type" = some fn_eq_refl_type
  l_eq_shape_ok      : lookupProg p "eq-shape-ok?" = some fn_eq_shape_ok_p
  l_rel_type         : lookupProg p "rel-type" = some fn_rel_type
  l_quot_app         : lookupProg p "quot-app" = some fn_quot_app
  l_quot_type_for    : lookupProg p "quot-type-for" = some fn_quot_type_for
  l_quot_type        : lookupProg p "quot-type" = some fn_quot_type
  l_env_lookup       : lookupProg p "env-lookup" = some fn_env_lookup
  envLookupSound     : ∀ (t : MTree) (m : Val) (name : MName) (r : Val),
      Eval p [("env", encodeEnv t m), ("name", encodeName name)]
        fn_env_lookup.body (Result.val r) →
      r = encodeOption (t.lookup name)

/-- `O-ENV-1` `env-lookup` soundness on `Lean4Lisp.Kernel.prog`. -/
private theorem env_lookup_sound_KCSlice (t : MTree) (m : Val) (name : MName) (r : Val)
    (hl : Eval prog [("env", encodeEnv t m), ("name", encodeName name)]
      fn_env_lookup.body (Result.val r)) :
    r = encodeOption (t.lookup name) := by
  unfold fn_env_lookup at hl; dsimp only at hl
  rcases eval_matchE_inv hl with ⟨ve, hve, hme⟩
  cases eval_var_eq hve rfl
  have hb := matchClause_con_hit rfl hme
  rcases eval_global_inv hb with ⟨tvs, td, htvs, htlook, _, htbody⟩
  rw [lookup_tree_lookup] at htlook; injection htlook with htd; subst htd
  rcases evalList_2_inv htvs with ⟨t1, t2, rfl, ht1, ht2⟩
  cases eval_var_eq ht1 rfl; cases eval_var_eq ht2 rfl
  exact tree_lookup_sound t name htbody

theorem quotProg_KCSlice : QuotProg prog where
  l_not              := lookup_not
  l_length           := lookup_length
  l_member_p         := lookup_member_p
  l_codepoints_p     := lookup_codepoints_p
  l_name_p           := lookup_name_p
  l_distinct_p       := lookup_distinct_p
  l_name_list_p      := lookup_name_list_p
  l_check_fresh      := lookup_check_fresh
  l_constant_kind    := lookup_constant_kind
  l_constant_uparams := lookup_constant_uparams
  l_constant_type    := lookup_constant_type
  l_nm2              := lookup_nm2
  l_quot_name        := lookup_quot_name
  l_quot_uparams_ok  := lookup_quot_uparams_ok_p
  l_quot_has_kind    := lookup_quot_has_kind_p
  l_quot_prereqs_ok  := lookup_quot_prereqs_ok_p
  l_eq_type          := lookup_eq_type
  l_eq_refl_type     := lookup_eq_refl_type
  l_eq_shape_ok      := lookup_eq_shape_ok_p
  l_rel_type         := lookup_rel_type
  l_quot_app         := lookup_quot_app
  l_quot_type_for    := lookup_quot_type_for
  l_quot_type        := lookup_quot_type
  l_env_lookup       := lookup_env_lookup
  envLookupSound     := env_lookup_sound_KCSlice

/-! ### 5. Helper injectivity, `valSize`, and `valEq` totality on ENC-1 names -/

mutual
  def valSize : Val → Nat
    | Val.int _ => 1
    | Val.closure _ _ _ => 1
    | Val.con _ args => 1 + valListSize args

  def valListSize : List Val → Nat
    | [] => 0
    | x :: xs => valSize x + valListSize xs
end

private theorem encodeIntList_injective : ∀ {xs ys : List Int},
    encodeIntList xs = encodeIntList ys → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp [encodeIntList] at h
      rw [h.1, encodeIntList_injective h.2]
  | [], _ :: _, h => by simp [encodeIntList] at h
  | _ :: _, [], h => by simp [encodeIntList] at h

private theorem encodeName_injective : ∀ {a b : MName},
    encodeName a = encodeName b → a = b
  | .anon, .anon, _ => rfl
  | .str p cs, .str q ds, h => by
      simp [encodeName] at h
      rw [encodeName_injective h.1, encodeIntList_injective h.2]
  | .num p k, .num q m, h => by
      simp [encodeName] at h
      rw [encodeName_injective h.1, h.2]
  | .ext a, .ext b, h => by
      simp [encodeName] at h
      rw [encodeName_injective h]
  | .anon, .str _ _, h | .anon, .num _ _, h | .anon, .ext _, h
  | .str _ _, .anon, h | .str _ _, .num _ _, h | .str _ _, .ext _, h
  | .num _ _, .anon, h | .num _ _, .str _ _, h | .num _ _, .ext _, h
  | .ext _, .anon, h | .ext _, .str _ _, h | .ext _, .num _ _, h => by
      simp [encodeName] at h

private theorem encodeIntList_valEq_isSome : ∀ (xs ys : List Int),
    ∃ b : Bool, valEq (encodeIntList xs) (encodeIntList ys) = some b
  | [], [] => ⟨true, by simp [encodeIntList, valEq, valListEq]⟩
  | [], _ :: _ => ⟨false, by simp [encodeIntList, valEq]⟩
  | _ :: _, [] => ⟨false, by simp [encodeIntList, valEq]⟩
  | x :: xs, y :: ys => by
      rcases encodeIntList_valEq_isSome xs ys with ⟨b, hb⟩
      simp only [encodeIntList, valEq, bne_self_eq_false, List.length_cons, List.length_nil,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, valListEq]
      cases hxy : (x == y) with
      | false => exact ⟨false, rfl⟩
      | true =>
        simp only [hb]
        cases b with
        | true => exact ⟨true, rfl⟩
        | false => exact ⟨false, rfl⟩

private theorem isEnc1Name_valEq_isSome {a b : Val} (ha : IsEnc1Name a) (hb : IsEnc1Name b) :
    ∃ eq : Bool, valEq a b = some eq := by
  induction ha generalizing b with
  | anon =>
    cases hb with
    | anon => exact ⟨true, by simp [valEq, valListEq]⟩
    | str _ => exact ⟨false, by simp [valEq]⟩
    | num _ _ => exact ⟨false, by simp [valEq]⟩
  | str hp ih =>
    cases hb with
    | anon => exact ⟨false, by simp [valEq]⟩
    | num _ _ => exact ⟨false, by simp [valEq]⟩
    | @str q ds hq =>
      rcases ih hq with ⟨bp, hbp⟩
      rcases encodeIntList_valEq_isSome _ ds with ⟨bc, hbc⟩
      simp only [valEq, bne_self_eq_false, List.length_cons, List.length_nil,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, valListEq, hbp]
      cases bp with
      | false => exact ⟨false, rfl⟩
      | true =>
        rw [hbc]
        cases bc with
        | false => exact ⟨false, rfl⟩
        | true => exact ⟨true, rfl⟩
  | num _ hp ih =>
    cases hb with
    | anon => exact ⟨false, by simp [valEq]⟩
    | str _ => exact ⟨false, by simp [valEq]⟩
    | @num q m _ hq =>
      rcases ih hq with ⟨bp, hbp⟩
      simp only [valEq, bne_self_eq_false, List.length_cons, List.length_nil,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, valListEq, hbp]
      cases bp with
      | false => exact ⟨false, rfl⟩
      | true =>
        cases hkm : (_ == m) with
        | false => exact ⟨false, rfl⟩
        | true => exact ⟨true, rfl⟩

private theorem isEnc1Name_valEq_false_of_ne {a b : Val}
    (ha : IsEnc1Name a) (hb : IsEnc1Name b) (hne : a ≠ b) :
    valEq a b = some false := by
  rcases isEnc1Name_valEq_isSome ha hb with ⟨eq, heq⟩
  cases eq with
  | false => exact heq
  | true => exact absurd (valEq_eq_some_true a b heq) hne

/-! ### 6. Helper function inversions (`not`, `nm2`, `quot-name`, accessors) -/

private theorem eval_not_inv_p {p : Prog} {v r : Val}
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

private theorem eval_not_false_complete {p : Prog} :
    Eval p [("b", Val.con "False" [])] fn_not.body (Result.val (Val.con "True" [])) := by
  unfold fn_not; dsimp only
  apply Eval.matchE _ _ _ (Val.con "False" []) _ (Eval.var _ _ _ rfl)
  apply MatchClause.conMiss
  · intro _ h; injection h with ht; exact absurd ht (by decide)
  · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
    exact Eval.con _ _ _ [] (EvalList.nil _)

private theorem eval_nm2_inv {p : Prog} {a b r : Val}
    (h : Eval p [("a", a), ("b", b)] fn_nm2.body (Result.val r)) :
    r = Val.con "Str" [Val.con "Str" [Val.con "Anon" [], a], b] := by
  unfold fn_nm2 at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_con_inv hv1 with ⟨vs1, hvs1, hv1'⟩
  rcases evalList_2_inv hvs1 with ⟨va0, va, rfl, hva0, hva⟩
  rcases eval_con_inv hva0 with ⟨vs0, hvs0, hva0'⟩
  rw [evalList_nil_inv hvs0] at hva0'; injection hva0' with hva0''; subst hva0''
  cases eval_var_eq hva rfl
  cases eval_var_eq hv2 rfl
  injection hv1' with hv1''; subst hv1''
  injection hr

private theorem eval_str_lit_2 {p : Prog} {env : Env} {c1 c2 : Int} {r : Val}
    (h : Eval p env
      (Expr.con "Cons" [Expr.int c1, Expr.con "Cons" [Expr.int c2, Expr.con "Nil" []]])
      (Result.val r)) :
    r = encodeIntList [c1, c2] := by
  rcases eval_con_inv h with ⟨vs1, hvs1, hr1⟩
  rcases evalList_2_inv hvs1 with ⟨v1, t1, rfl, hv1, ht1⟩
  have := eval_int_inv hv1; injection this with h1; subst h1
  rcases eval_con_inv ht1 with ⟨vs2, hvs2, hr2⟩
  rcases evalList_2_inv hvs2 with ⟨v2, t2, rfl, hv2, ht2⟩
  have := eval_int_inv hv2; injection this with h2; subst h2
  rcases eval_con_inv ht2 with ⟨vs3, hvs3, hr3⟩
  rw [evalList_nil_inv hvs3] at hr3; injection hr3 with h3; subst h3
  injection hr2 with hr2'; subst hr2'; injection hr1

private theorem eval_str_lit_3 {p : Prog} {env : Env} {c1 c2 c3 : Int} {r : Val}
    (h : Eval p env
      (Expr.con "Cons" [Expr.int c1,
        Expr.con "Cons" [Expr.int c2,
          Expr.con "Cons" [Expr.int c3, Expr.con "Nil" []]]])
      (Result.val r)) :
    r = encodeIntList [c1, c2, c3] := by
  rcases eval_con_inv h with ⟨vs1, hvs1, hr1⟩
  rcases evalList_2_inv hvs1 with ⟨v1, t1, rfl, hv1, ht1⟩
  have := eval_int_inv hv1; injection this with h1; subst h1
  have := eval_str_lit_2 ht1; subst this; injection hr1

private theorem eval_str_lit_4 {p : Prog} {env : Env} {c1 c2 c3 c4 : Int} {r : Val}
    (h : Eval p env
      (Expr.con "Cons" [Expr.int c1,
        Expr.con "Cons" [Expr.int c2,
          Expr.con "Cons" [Expr.int c3,
            Expr.con "Cons" [Expr.int c4, Expr.con "Nil" []]]]])
      (Result.val r)) :
    r = encodeIntList [c1, c2, c3, c4] := by
  rcases eval_con_inv h with ⟨vs1, hvs1, hr1⟩
  rcases evalList_2_inv hvs1 with ⟨v1, t1, rfl, hv1, ht1⟩
  have := eval_int_inv hv1; injection this with h1; subst h1
  have := eval_str_lit_3 ht1; subst this; injection hr1

private theorem eval_quot_name_inv {p : Prog} (hp : QuotProg p) (q : MQuotKind) {r : Val}
    (h : Eval p [("q", encodeQuotKind q)] fn_quot_name.body (Result.val r)) :
    r = encodeName (quotName q) := by
  unfold fn_quot_name at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vq, hvq, hmq⟩
  cases eval_var_eq hvq rfl
  cases q with
  | qType =>
    have hb := matchClause_con_hit rfl hmq
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
    rcases eval_con_inv hv1 with ⟨vs0, hvs0, hv1'⟩
    rw [evalList_nil_inv hvs0] at hv1'; injection hv1' with hv1''; subst hv1''
    have := eval_str_lit_4 hv2; subst this
    injection hr
  | qCtor =>
    have hmq := matchClause_con_miss (by decide) hmq
    have hb := matchClause_con_hit rfl hmq
    rcases eval_global_inv hb with ⟨vs, d, hvs, hlook, _, hbody⟩
    rw [hp.l_nm2] at hlook; injection hlook with hd; subst hd
    rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
    have := eval_str_lit_4 hv1; subst this
    have := eval_str_lit_2 hv2; subst this
    exact eval_nm2_inv hbody
  | qLift =>
    have hmq := matchClause_con_miss (by decide) hmq
    have hmq := matchClause_con_miss (by decide) hmq
    have hb := matchClause_con_hit rfl hmq
    rcases eval_global_inv hb with ⟨vs, d, hvs, hlook, _, hbody⟩
    rw [hp.l_nm2] at hlook; injection hlook with hd; subst hd
    rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
    have := eval_str_lit_4 hv1; subst this
    have := eval_str_lit_4 hv2; subst this
    exact eval_nm2_inv hbody
  | qInd =>
    have hmq := matchClause_con_miss (by decide) hmq
    have hmq := matchClause_con_miss (by decide) hmq
    have hmq := matchClause_con_miss (by decide) hmq
    have hb := matchClause_con_hit rfl hmq
    rcases eval_global_inv hb with ⟨vs, d, hvs, hlook, _, hbody⟩
    rw [hp.l_nm2] at hlook; injection hlook with hd; subst hd
    rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
    have := eval_str_lit_4 hv1; subst this
    have := eval_str_lit_3 hv2; subst this
    exact eval_nm2_inv hbody

private theorem eval_constant_kind_inv {p : Prog} {c r : Val}
    (h : Eval p [("c", c)] fn_constant_kind.body (Result.val r)) :
    ∃ cn cus cty cv ch chint cax cok,
      c = Val.con "Constant" [cn, r, cus, cty, cv, ch, chint, cax, cok] := by
  unfold fn_constant_kind at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
  cases eval_var_eq hvc rfl
  cases hmc with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rcases vargs_9_of_len9 hlen with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, rfl⟩
    subst heq
    have := eval_var_eq hb rfl; subst this
    exact ⟨v1, v3, v4, v5, v6, v7, v8, v9, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hmc2 => exact absurd hmc2 matchClause_nil_false

private theorem eval_constant_uparams_inv {p : Prog} {cn ck cus cty cv ch chint cax cok r : Val}
    (h : Eval p [("c", Val.con "Constant" [cn, ck, cus, cty, cv, ch, chint, cax, cok])]
      fn_constant_uparams.body (Result.val r)) :
    r = cus := by
  unfold fn_constant_uparams at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
  cases eval_var_eq hvc rfl
  have hb := matchClause_con_hit rfl hmc
  exact eval_var_eq hb rfl

private theorem eval_constant_type_inv {p : Prog} {cn ck cus cty cv ch chint cax cok r : Val}
    (h : Eval p [("c", Val.con "Constant" [cn, ck, cus, cty, cv, ch, chint, cax, cok])]
      fn_constant_type.body (Result.val r)) :
    r = cty := by
  unfold fn_constant_type at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
  cases eval_var_eq hvc rfl
  have hb := matchClause_con_hit rfl hmc
  exact eval_var_eq hb rfl

/-! ### 7. Soundness and completeness of `quot-uparams-ok?` -/

private theorem eval_codepoints_p_true_inv_aux {p : Prog} (hp : QuotProg p) :
    ∀ (n : Nat) {v : Val}, valSize v ≤ n →
      Eval p [("v", v)] fn_codepoints_p.body (Result.val (Val.con "True" [])) →
      ∃ cs : List Int, v = encodeIntList cs := by
  intro n
  induction n with
  | zero =>
    intro v hsz _
    cases v <;> simp [valSize] at hsz
  | succ k ih =>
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
        rcases evalList_1_inv hivs with ⟨ic, rfl, hic⟩
        cases eval_var_eq hic rfl
        cases vc with
        | con _ _ => simp [evalPrim, boolVal] at hip
        | closure _ _ _ => simp [evalPrim, boolVal] at hip
        | int ci =>
          rcases eval_global_inv hrest with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [hp.l_codepoints_p] at hrlook; injection hrlook with hrd; subst hrd
          rcases evalList_1_inv hrvs with ⟨vr, rfl, hvr⟩
          cases eval_var_eq hvr rfl
          have hsz' : valSize vrest ≤ k := by
            simp only [valSize, valListSize] at hsz; omega
          rcases ih hsz' hrbody with ⟨cs, rfl⟩
          exact ⟨ci :: cs, rfl⟩
      | conMiss _ _ _ _ _ _ _ _ hmv3 =>
        have hdef := matchClause_default_inv hmv3
        rcases eval_con_inv hdef with ⟨vs, hvs, hr⟩
        rw [evalList_nil_inv hvs] at hr; simp at hr

private theorem eval_codepoints_p_complete {p : Prog} (hp : QuotProg p) :
    ∀ (cs : List Int),
      Eval p [("v", encodeIntList cs)] fn_codepoints_p.body (Result.val (Val.con "True" []))
  | [] => by
      unfold fn_codepoints_p; dsimp only
      apply Eval.matchE _ _ _ (Val.con "Nil" []) _ (Eval.var _ _ _ rfl)
      apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
      exact Eval.con _ _ _ [] (EvalList.nil _)
  | c :: cs => by
      unfold fn_codepoints_p; dsimp only
      apply Eval.matchE _ _ _ (Val.con "Cons" [Val.int c, encodeIntList cs]) _ (Eval.var _ _ _ rfl)
      apply MatchClause.conMiss
      · intro _ h; injection h with ht; exact absurd ht (by decide)
      · apply MatchClause.conHit _ _ _ _ _ _ [Val.int c, encodeIntList cs] _ rfl rfl
        apply Eval.matchE _ _ _ (Val.con "True" []) _
        · apply Eval.prim _ _ _ [Val.int c] _
          · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
          · rfl
        · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
          apply Eval.global _ _ _ [encodeIntList cs] fn_codepoints_p _
          · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
          · exact hp.l_codepoints_p
          · rfl
          · exact eval_codepoints_p_complete hp cs

private theorem eval_name_p_true_inv_aux {p : Prog} (hp : QuotProg p) :
    ∀ (n : Nat) {v : Val}, valSize v ≤ n →
      Eval p [("v", v)] fn_name_p.body (Result.val (Val.con "True" [])) →
      IsEnc1Name v := by
  intro n
  induction n with
  | zero =>
    intro v hsz _
    cases v <;> simp [valSize] at hsz
  | succ k ih =>
    intro v hsz h
    unfold fn_name_p at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vv, hvv, hmv⟩
    cases eval_var_eq hvv rfl
    cases hmv with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact IsEnc1Name.anon
    | conMiss _ _ _ _ _ _ _ _ hmv2 =>
      cases hmv2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vp, vcs, rfl⟩
        subst heq
        rcases eval_and_true_inv hb with ⟨hcs, hpar⟩
        rcases eval_global_inv hcs with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
        rw [hp.l_codepoints_p] at hclook; injection hclook with hcd; subst hcd
        rcases evalList_1_inv hcvs with ⟨vc, rfl, hvc⟩
        cases eval_var_eq hvc rfl
        rcases eval_codepoints_p_true_inv_aux hp (valSize vcs) (Nat.le_refl _) hcbody with ⟨cs, rfl⟩
        rcases eval_global_inv hpar with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
        rw [hp.l_name_p] at hplook; injection hplook with hpd; subst hpd
        rcases evalList_1_inv hpvs with ⟨vp', rfl, hvp'⟩
        cases eval_var_eq hvp' rfl
        have hsz' : valSize vp ≤ k := by
          simp only [valSize, valListSize] at hsz; omega
        exact IsEnc1Name.str (ih hsz' hpbody)
      | conMiss _ _ _ _ _ _ _ _ hmv3 =>
        cases hmv3 with
        | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_2_of_len2 hlen with ⟨vp, vk, rfl⟩
          subst heq
          rcases eval_and_true_inv hb with ⟨hint, hrest⟩
          rcases eval_prim_inv hint with ⟨ivs, hivs, hip⟩
          rcases evalList_1_inv hivs with ⟨ik, rfl, hik⟩
          cases eval_var_eq hik rfl
          cases vk with
          | con _ _ => simp [evalPrim, boolVal] at hip
          | closure _ _ _ => simp [evalPrim, boolVal] at hip
          | int ki =>
            rcases eval_and_true_inv hrest with ⟨hnonneg, hpar⟩
            rcases eval_global_inv hnonneg with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
            rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
            rcases evalList_1_inv hnvs with ⟨nv, rfl, hnv⟩
            rcases eval_prim_inv hnv with ⟨lvs, hlvs, hlp⟩
            rcases evalList_2_inv hlvs with ⟨lk, lz, rfl, hlk, hlz⟩
            cases eval_var_eq hlk rfl
            have := eval_int_inv hlz; injection this with hz; subst hz
            simp only [evalPrim] at hlp; injection hlp with hlp'; subst hlp'
            have hki : 0 ≤ ki := by
              rcases eval_not_inv_p hnbody with ⟨_, hf⟩ | ⟨hbf, _⟩
              · simp at hf
              · cases hlt : decide (ki < 0) with
                | true => simp [hlt, boolVal] at hbf
                | false =>
                  have : ¬ (ki < 0) := of_decide_eq_false hlt
                  omega
            rcases eval_global_inv hpar with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
            rw [hp.l_name_p] at hplook; injection hplook with hpd; subst hpd
            rcases evalList_1_inv hpvs with ⟨vp', rfl, hvp'⟩
            cases eval_var_eq hvp' rfl
            have hsz' : valSize vp ≤ k := by
              simp only [valSize, valListSize] at hsz; omega
            exact IsEnc1Name.num hki (ih hsz' hpbody)
        | conMiss _ _ _ _ _ _ _ _ hmv4 =>
          have hdef := matchClause_default_inv hmv4
          rcases eval_con_inv hdef with ⟨vs, hvs, hr⟩
          rw [evalList_nil_inv hvs] at hr; simp at hr

private theorem eval_name_p_complete {p : Prog} (hp : QuotProg p) {v : Val} (hv : IsEnc1Name v) :
    Eval p [("v", v)] fn_name_p.body (Result.val (Val.con "True" [])) := by
  induction hv with
  | anon =>
    unfold fn_name_p; dsimp only
    apply Eval.matchE _ _ _ (Val.con "Anon" []) _ (Eval.var _ _ _ rfl)
    apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
    exact Eval.con _ _ _ [] (EvalList.nil _)
  | @str par cs hpar ih =>
    unfold fn_name_p; dsimp only
    apply Eval.matchE _ _ _ (Val.con "Str" [par, encodeIntList cs]) _ (Eval.var _ _ _ rfl)
    apply MatchClause.conMiss
    · intro _ h; injection h with ht; exact absurd ht (by decide)
    · apply MatchClause.conHit _ _ _ _ _ _ [par, encodeIntList cs] _ rfl rfl
      apply Eval.matchE _ _ _ (Val.con "True" []) _
      · apply Eval.global _ _ _ [encodeIntList cs] fn_codepoints_p _
        · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
        · exact hp.l_codepoints_p
        · rfl
        · exact eval_codepoints_p_complete hp cs
      · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
        apply Eval.global _ _ _ [par] fn_name_p _
        · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
        · exact hp.l_name_p
        · rfl
        · exact ih
  | @num par k hk hpar ih =>
    unfold fn_name_p; dsimp only
    apply Eval.matchE _ _ _ (Val.con "Num" [par, Val.int k]) _ (Eval.var _ _ _ rfl)
    apply MatchClause.conMiss
    · intro _ h; injection h with ht; exact absurd ht (by decide)
    · apply MatchClause.conMiss
      · intro _ h; injection h with ht; exact absurd ht (by decide)
      · apply MatchClause.conHit _ _ _ _ _ _ [par, Val.int k] _ rfl rfl
        apply Eval.matchE _ _ _ (Val.con "True" []) _
        · apply Eval.prim _ _ _ [Val.int k] _
          · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
          · rfl
        · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
          apply Eval.matchE _ _ _ (Val.con "True" []) _
          · apply Eval.global _ _ _ [Val.con "False" []] fn_not _
            · apply EvalList.cons _ _ _ _ _ _ (EvalList.nil _)
              apply Eval.prim _ _ _ [Val.int k, Val.int 0] _
              · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl)
                  (EvalList.cons _ _ _ _ _ (Eval.int _ 0) (EvalList.nil _))
              · have hnotlt : decide (k < 0) = false := decide_eq_false (by omega)
                simp [evalPrim, boolVal, hnotlt]
            · exact hp.l_not
            · rfl
            · exact eval_not_false_complete
          · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
            apply Eval.global _ _ _ [par] fn_name_p _
            · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
            · exact hp.l_name_p
            · rfl
            · exact ih

private theorem eval_name_list_p_true_inv_aux {p : Prog} (hp : QuotProg p) :
    ∀ (n : Nat) {v : Val}, valSize v ≤ n →
      Eval p [("v", v)] fn_name_list_p.body (Result.val (Val.con "True" [])) →
      ∃ ns : List Val, v = encodeValList ns ∧ ∀ x ∈ ns, IsEnc1Name x := by
  intro n
  induction n with
  | zero =>
    intro v hsz _
    cases v <;> simp [valSize] at hsz
  | succ k ih =>
    intro v hsz h
    unfold fn_name_list_p at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vv, hvv, hmv⟩
    cases eval_var_eq hvv rfl
    cases hmv with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact ⟨[], rfl, fun _ hx => by cases hx⟩
    | conMiss _ _ _ _ _ _ _ _ hmv2 =>
      cases hmv2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vn, vrest, rfl⟩
        subst heq
        rcases eval_and_true_inv hb with ⟨hn, hrest⟩
        rcases eval_global_inv hn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
        rw [hp.l_name_p] at hnlook; injection hnlook with hnd; subst hnd
        rcases evalList_1_inv hnvs with ⟨vn', rfl, hvn'⟩
        cases eval_var_eq hvn' rfl
        have hname := eval_name_p_true_inv_aux hp (valSize vn) (Nat.le_refl _) hnbody
        rcases eval_global_inv hrest with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [hp.l_name_list_p] at hrlook; injection hrlook with hrd; subst hrd
        rcases evalList_1_inv hrvs with ⟨vr, rfl, hvr⟩
        cases eval_var_eq hvr rfl
        have hsz' : valSize vrest ≤ k := by
          simp only [valSize, valListSize] at hsz; omega
        rcases ih hsz' hrbody with ⟨ns, rfl, hns⟩
        refine ⟨vn :: ns, rfl, fun x hx => ?_⟩
        cases hx with
        | head => exact hname
        | tail _ hmem => exact hns x hmem
      | conMiss _ _ _ _ _ _ _ _ hmv3 =>
        have hdef := matchClause_default_inv hmv3
        rcases eval_con_inv hdef with ⟨vs, hvs, hr⟩
        rw [evalList_nil_inv hvs] at hr; simp at hr

private theorem eval_name_list_p_complete {p : Prog} (hp : QuotProg p) :
    ∀ (ns : List Val), (∀ x ∈ ns, IsEnc1Name x) →
      Eval p [("v", encodeValList ns)] fn_name_list_p.body (Result.val (Val.con "True" []))
  | [], _ => by
      unfold fn_name_list_p; dsimp only
      apply Eval.matchE _ _ _ (Val.con "Nil" []) _ (Eval.var _ _ _ rfl)
      apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
      exact Eval.con _ _ _ [] (EvalList.nil _)
  | x :: xs, hall => by
      unfold fn_name_list_p; dsimp only
      apply Eval.matchE _ _ _ (Val.con "Cons" [x, encodeValList xs]) _ (Eval.var _ _ _ rfl)
      apply MatchClause.conMiss
      · intro _ h; injection h with ht; exact absurd ht (by decide)
      · apply MatchClause.conHit _ _ _ _ _ _ [x, encodeValList xs] _ rfl rfl
        apply Eval.matchE _ _ _ (Val.con "True" []) _
        · apply Eval.global _ _ _ [x] fn_name_p _
          · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
          · exact hp.l_name_p
          · rfl
          · exact eval_name_p_complete hp (hall x (List.Mem.head xs))
        · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
          apply Eval.global _ _ _ [encodeValList xs] fn_name_list_p _
          · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
          · exact hp.l_name_list_p
          · rfl
          · exact eval_name_list_p_complete hp xs (fun y hy => hall y (List.Mem.tail x hy))

private theorem eval_member_p_false_inv {p : Prog} (hp : QuotProg p) (x : Val) :
    ∀ (xs : List Val),
      Eval p [("x", x), ("xs", encodeValList xs)] fn_member_p.body (Result.val (Val.con "False" [])) →
      ∀ y ∈ xs, x ≠ y
  | [], _, _, hy => by cases hy
  | h :: t, hev, y, hy => by
      unfold fn_member_p at hev; dsimp only at hev
      rcases eval_matchE_inv hev with ⟨vxs, hvxs, hmxs⟩
      cases eval_var_eq hvxs rfl
      have hmxs := matchClause_con_miss (by decide) hmxs
      have hb := matchClause_con_hit rfl hmxs
      rcases eval_matchE_inv hb with ⟨veq, hveq, hmeq⟩
      rcases eval_prim_inv hveq with ⟨evs, hevs, hep⟩
      rcases evalList_2_inv hevs with ⟨ex, eh, rfl, hex, heh⟩
      cases eval_var_eq hex rfl; cases eval_var_eq heh rfl
      simp only [evalPrim] at hep
      cases hval : valEq x h with
      | none => rw [hval] at hep; simp [typeError] at hep
      | some b =>
        rw [hval] at hep; injection hep with hep'; subst hep'
        cases b with
        | true =>
          have hbt := matchClause_con_hit rfl hmeq
          rcases eval_con_inv hbt with ⟨vs, hvs, hr⟩
          rw [evalList_nil_inv hvs] at hr; simp at hr
        | false =>
          have hne : x ≠ h := valEq_ne_of_some_false hval
          have hmeq2 := matchClause_con_miss (by decide) hmeq
          have hbf := matchClause_con_hit rfl hmeq2
          rcases eval_global_inv hbf with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
          rw [hp.l_member_p] at hmlook; injection hmlook with hmd; subst hmd
          rcases evalList_2_inv hmvs with ⟨mx, mt, rfl, hmx, hmt⟩
          cases eval_var_eq hmx rfl; cases eval_var_eq hmt rfl
          cases hy with
          | head => exact hne
          | tail _ hmem => exact eval_member_p_false_inv hp x t hmbody y hmem

private theorem eval_member_p_nil_complete {p : Prog} (x : Val) :
    Eval p [("x", x), ("xs", encodeValList [])] fn_member_p.body (Result.val (Val.con "False" [])) := by
  unfold fn_member_p; dsimp only
  apply Eval.matchE _ _ _ (Val.con "Nil" []) _ (Eval.var _ _ _ rfl)
  apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
  exact Eval.con _ _ _ [] (EvalList.nil _)

private theorem eval_member_p_singleton_complete {p : Prog} (hp : QuotProg p) {x y : Val}
    (hneq : valEq x y = some false) :
    Eval p [("x", x), ("xs", encodeValList [y])] fn_member_p.body (Result.val (Val.con "False" [])) := by
  unfold fn_member_p; dsimp only
  apply Eval.matchE _ _ _ (Val.con "Cons" [y, Val.con "Nil" []]) _ (Eval.var _ _ _ rfl)
  apply MatchClause.conMiss
  · intro _ h; injection h with ht; exact absurd ht (by decide)
  · apply MatchClause.conHit _ _ _ _ _ _ [y, Val.con "Nil" []] _ rfl rfl
    apply Eval.matchE _ _ _ (Val.con "False" []) _
    · apply Eval.prim _ _ _ [x, y] _
      · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl)
          (EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _))
      · simp [evalPrim, hneq, boolVal]
    · apply MatchClause.conMiss
      · intro _ h; injection h with ht; exact absurd ht (by decide)
      · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
        apply Eval.global _ _ _ [x, encodeValList []] fn_member_p _
        · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl)
            (EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _))
        · exact hp.l_member_p
        · rfl
        · exact eval_member_p_nil_complete x

private theorem eval_distinct_p_true_inv {p : Prog} (hp : QuotProg p) :
    ∀ (xs : List Val),
      Eval p [("xs", encodeValList xs)] fn_distinct_p.body (Result.val (Val.con "True" [])) →
      List.Pairwise (· ≠ ·) xs
  | [], _ => List.Pairwise.nil
  | x :: rest, h => by
      unfold fn_distinct_p at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vxs, hvxs, hmxs⟩
      cases eval_var_eq hvxs rfl
      have hmxs := matchClause_con_miss (by decide) hmxs
      have hb := matchClause_con_hit rfl hmxs
      rcases eval_and_true_inv hb with ⟨hnotmem, hrest⟩
      rcases eval_global_inv hnotmem with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_1_inv hnvs with ⟨nv, rfl, hnv⟩
      rcases eval_not_inv_p hnbody with ⟨_, hf⟩ | ⟨rfl, _⟩
      · simp at hf
      · rcases eval_global_inv hnv with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
        rw [hp.l_member_p] at hmlook; injection hmlook with hmd; subst hmd
        rcases evalList_2_inv hmvs with ⟨mx, mr, rfl, hmx, hmr⟩
        cases eval_var_eq hmx rfl; cases eval_var_eq hmr rfl
        have hmem := eval_member_p_false_inv hp x rest hmbody
        rcases eval_global_inv hrest with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
        rw [hp.l_distinct_p] at hdlook; injection hdlook with hdd; subst hdd
        rcases evalList_1_inv hdvs with ⟨dr, rfl, hdr⟩
        cases eval_var_eq hdr rfl
        exact List.Pairwise.cons hmem (eval_distinct_p_true_inv hp rest hdbody)

private theorem eval_distinct_p_nil_complete {p : Prog} :
    Eval p [("xs", encodeValList [])] fn_distinct_p.body (Result.val (Val.con "True" [])) := by
  unfold fn_distinct_p; dsimp only
  apply Eval.matchE _ _ _ (Val.con "Nil" []) _ (Eval.var _ _ _ rfl)
  apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
  exact Eval.con _ _ _ [] (EvalList.nil _)

private theorem eval_distinct_p_1_complete {p : Prog} (hp : QuotProg p) (u : Val) :
    Eval p [("xs", encodeValList [u])] fn_distinct_p.body (Result.val (Val.con "True" [])) := by
  unfold fn_distinct_p; dsimp only
  apply Eval.matchE _ _ _ (Val.con "Cons" [u, Val.con "Nil" []]) _ (Eval.var _ _ _ rfl)
  apply MatchClause.conMiss
  · intro _ h; injection h with ht; exact absurd ht (by decide)
  · apply MatchClause.conHit _ _ _ _ _ _ [u, Val.con "Nil" []] _ rfl rfl
    apply Eval.matchE _ _ _ (Val.con "True" []) _
    · apply Eval.global _ _ _ [Val.con "False" []] fn_not _
      · apply EvalList.cons _ _ _ _ _ _ (EvalList.nil _)
        apply Eval.global _ _ _ [u, encodeValList []] fn_member_p _
        · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl)
            (EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _))
        · exact hp.l_member_p
        · rfl
        · exact eval_member_p_nil_complete u
      · exact hp.l_not
      · rfl
      · exact eval_not_false_complete
    · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
      apply Eval.global _ _ _ [encodeValList []] fn_distinct_p _
      · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
      · exact hp.l_distinct_p
      · rfl
      · exact eval_distinct_p_nil_complete

private theorem eval_distinct_p_2_complete {p : Prog} (hp : QuotProg p) {u v : Val}
    (hneq : valEq u v = some false) :
    Eval p [("xs", encodeValList [u, v])] fn_distinct_p.body (Result.val (Val.con "True" [])) := by
  unfold fn_distinct_p; dsimp only
  apply Eval.matchE _ _ _ (Val.con "Cons" [u, encodeValList [v]]) _ (Eval.var _ _ _ rfl)
  apply MatchClause.conMiss
  · intro _ h; injection h with ht; exact absurd ht (by decide)
  · apply MatchClause.conHit _ _ _ _ _ _ [u, encodeValList [v]] _ rfl rfl
    apply Eval.matchE _ _ _ (Val.con "True" []) _
    · apply Eval.global _ _ _ [Val.con "False" []] fn_not _
      · apply EvalList.cons _ _ _ _ _ _ (EvalList.nil _)
        apply Eval.global _ _ _ [u, encodeValList [v]] fn_member_p _
        · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl)
            (EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _))
        · exact hp.l_member_p
        · rfl
        · exact eval_member_p_singleton_complete hp hneq
      · exact hp.l_not
      · rfl
      · exact eval_not_false_complete
    · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
      apply Eval.global _ _ _ [encodeValList [v]] fn_distinct_p _
      · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
      · exact hp.l_distinct_p
      · rfl
      · exact eval_distinct_p_1_complete hp v

private theorem eval_length_inv {p : Prog} (hp : QuotProg p) :
    ∀ (xs : List Val) {r : Val},
      Eval p [("xs", encodeValList xs)] fn_length.body (Result.val r) →
      r = Val.int (xs.length : Int)
  | [], r, h => by
      unfold fn_length at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vxs, hvxs, hmxs⟩
      cases eval_var_eq hvxs rfl
      have hb := matchClause_con_hit rfl hmxs
      have := eval_int_inv hb; injection this
  | x :: t, r, h => by
      unfold fn_length at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vxs, hvxs, hmxs⟩
      cases eval_var_eq hvxs rfl
      have hmxs := matchClause_con_miss (by decide) hmxs
      have hb := matchClause_con_hit rfl hmxs
      rcases eval_prim_inv hb with ⟨pvs, hpvs, hpr⟩
      rcases evalList_2_inv hpvs with ⟨v1, v2, rfl, hv1, hv2⟩
      have := eval_int_inv hv1; injection this with h1; subst h1
      rcases eval_global_inv hv2 with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [hp.l_length] at hllook; injection hllook with hld; subst hld
      rcases evalList_1_inv hlvs with ⟨lt, rfl, hlt⟩
      cases eval_var_eq hlt rfl
      have ih := eval_length_inv hp t hlbody
      subst ih
      simp only [evalPrim] at hpr; injection hpr with hr; subst hr
      simp only [List.length_cons]; congr 1; omega

private theorem eval_length_complete {p : Prog} (hp : QuotProg p) :
    ∀ (xs : List Val),
      Eval p [("xs", encodeValList xs)] fn_length.body (Result.val (Val.int (xs.length : Int)))
  | [] => by
      unfold fn_length; dsimp only
      apply Eval.matchE _ _ _ (Val.con "Nil" []) _ (Eval.var _ _ _ rfl)
      apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
      exact Eval.int _ 0
  | x :: t => by
      unfold fn_length; dsimp only
      apply Eval.matchE _ _ _ (Val.con "Cons" [x, encodeValList t]) _ (Eval.var _ _ _ rfl)
      apply MatchClause.conMiss
      · intro _ h; injection h with ht; exact absurd ht (by decide)
      · apply MatchClause.conHit _ _ _ _ _ _ [x, encodeValList t] _ rfl rfl
        apply Eval.prim _ _ _ [Val.int 1, Val.int (t.length : Int)] _
        · apply EvalList.cons _ _ _ _ _ (Eval.int _ 1)
          apply EvalList.cons _ _ _ _ _ _ (EvalList.nil _)
          apply Eval.global _ _ _ [encodeValList t] fn_length _
          · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
          · exact hp.l_length
          · rfl
          · exact eval_length_complete hp t
        · simp only [evalPrim, List.length_cons]; congr 2; omega

theorem eval_quot_uparams_ok_sound {p : Prog} (hp : QuotProg p) (us : Val) (q : MQuotKind)
    (h : Eval p [("us", us), ("q", encodeQuotKind q)]
      fn_quot_uparams_ok_p.body (Result.val (Val.con "True" []))) :
    QuotUParamsOk us q := by
  unfold fn_quot_uparams_ok_p at h; dsimp only at h
  rcases eval_and_true_inv h with ⟨hnl, hrest⟩
  rcases eval_and_true_inv hrest with ⟨hdist, hlen⟩
  rcases eval_global_inv hnl with ⟨nlvs, nld, hnlvs, hnllook, _, hnlbody⟩
  rw [hp.l_name_list_p] at hnllook; injection hnllook with hnld; subst hnld
  rcases evalList_1_inv hnlvs with ⟨vus, rfl, hvus⟩
  cases eval_var_eq hvus rfl
  rcases eval_name_list_p_true_inv_aux hp (valSize us) (Nat.le_refl _) hnlbody with ⟨ns, rfl, hns⟩
  rcases eval_global_inv hdist with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_distinct_p] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_1_inv hdvs with ⟨dus, rfl, hdus⟩
  cases eval_var_eq hdus rfl
  have hpw := eval_distinct_p_true_inv hp ns hdbody
  rcases eval_int_eq_true_inv hlen with ⟨a, b, ha, hb, hab⟩
  rcases eval_global_inv ha with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [hp.l_length] at hllook; injection hllook with hld; subst hld
  rcases evalList_1_inv hlvs with ⟨lus, rfl, hlus⟩
  cases eval_var_eq hlus rfl
  have hlena := eval_length_inv hp ns hlbody
  injection hlena with ha'; subst ha'
  rcases eval_matchE_inv hb with ⟨vq, hvq, hmq⟩
  cases eval_var_eq hvq rfl
  cases q with
  | qLift =>
    have hbq := matchClause_con_hit rfl hmq
    have hbi := eval_int_inv hbq; injection hbi with hb'; injection hb' with hb''; subst hb''
    cases ns with
    | nil => simp at hab
    | cons u r1 =>
      cases r1 with
      | nil => simp at hab
      | cons v r2 =>
        cases r2 with
        | nil =>
          have hu : IsEnc1Name u := hns u (List.Mem.head [v])
          have hv : IsEnc1Name v := hns v (List.Mem.tail u (List.Mem.head []))
          have hne : u ≠ v := by
            cases hpw with
            | cons h1 _ => exact h1 v (List.Mem.head [])
          exact ⟨u, v, rfl, hu, hv, hne⟩
        | cons _ _ => simp at hab; omega
  | qType =>
    have hmq := matchClause_con_miss (by decide) hmq
    have hbq := matchClause_default_inv hmq
    have hbi := eval_int_inv hbq; injection hbi with hb'; injection hb' with hb''; subst hb''
    cases ns with
    | nil => simp at hab
    | cons u r1 =>
      cases r1 with
      | nil => exact ⟨u, rfl, hns u (List.Mem.head [])⟩
      | cons _ _ => simp at hab; omega
  | qCtor =>
    have hmq := matchClause_con_miss (by decide) hmq
    have hbq := matchClause_default_inv hmq
    have hbi := eval_int_inv hbq; injection hbi with hb'; injection hb' with hb''; subst hb''
    cases ns with
    | nil => simp at hab
    | cons u r1 =>
      cases r1 with
      | nil => exact ⟨u, rfl, hns u (List.Mem.head [])⟩
      | cons _ _ => simp at hab; omega
  | qInd =>
    have hmq := matchClause_con_miss (by decide) hmq
    have hbq := matchClause_default_inv hmq
    have hbi := eval_int_inv hbq; injection hbi with hb'; injection hb' with hb''; subst hb''
    cases ns with
    | nil => simp at hab
    | cons u r1 =>
      cases r1 with
      | nil => exact ⟨u, rfl, hns u (List.Mem.head [])⟩
      | cons _ _ => simp at hab; omega

theorem eval_quot_uparams_ok_complete {p : Prog} (hp : QuotProg p) (us : Val) (q : MQuotKind)
    (hok : QuotUParamsOk us q) :
    Eval p [("us", us), ("q", encodeQuotKind q)]
      fn_quot_uparams_ok_p.body (Result.val (Val.con "True" [])) := by
  unfold fn_quot_uparams_ok_p; dsimp only
  cases q with
  | qLift =>
    rcases hok with ⟨u, v, rfl, hu, hv, hne⟩
    have hneq := isEnc1Name_valEq_false_of_ne hu hv hne
    apply Eval.matchE _ _ _ (Val.con "True" []) _
    · apply Eval.global _ _ _ [encodeValList [u, v]] fn_name_list_p _
      · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
      · exact hp.l_name_list_p
      · rfl
      · apply eval_name_list_p_complete hp [u, v]
        intro x hx; cases hx with
        | head => exact hu
        | tail _ hx' => cases hx' with | head => exact hv | tail _ hx'' => cases hx''
    · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
      apply Eval.matchE _ _ _ (Val.con "True" []) _
      · apply Eval.global _ _ _ [encodeValList [u, v]] fn_distinct_p _
        · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
        · exact hp.l_distinct_p
        · rfl
        · exact eval_distinct_p_2_complete hp hneq
      · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
        apply Eval.prim _ _ _ [Val.int 2, Val.int 2] _
        · apply EvalList.cons _ _ _ _ _
          · apply Eval.global _ _ _ [encodeValList [u, v]] fn_length _
            · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
            · exact hp.l_length
            · rfl
            · exact eval_length_complete hp [u, v]
          · apply EvalList.cons _ _ _ _ _ _ (EvalList.nil _)
            apply Eval.matchE _ _ _ (Val.con "QLift" []) _ (Eval.var _ _ _ rfl)
            apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
            exact Eval.int _ 2
        · rfl
  | qType =>
    rcases hok with ⟨u, rfl, hu⟩
    apply Eval.matchE _ _ _ (Val.con "True" []) _
    · apply Eval.global _ _ _ [encodeValList [u]] fn_name_list_p _
      · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
      · exact hp.l_name_list_p
      · rfl
      · apply eval_name_list_p_complete hp [u]
        intro x hx; cases hx with | head => exact hu | tail _ hx' => cases hx'
    · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
      apply Eval.matchE _ _ _ (Val.con "True" []) _
      · apply Eval.global _ _ _ [encodeValList [u]] fn_distinct_p _
        · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
        · exact hp.l_distinct_p
        · rfl
        · exact eval_distinct_p_1_complete hp u
      · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
        apply Eval.prim _ _ _ [Val.int 1, Val.int 1] _
        · apply EvalList.cons _ _ _ _ _
          · apply Eval.global _ _ _ [encodeValList [u]] fn_length _
            · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
            · exact hp.l_length
            · rfl
            · exact eval_length_complete hp [u]
          · apply EvalList.cons _ _ _ _ _ _ (EvalList.nil _)
            apply Eval.matchE _ _ _ (Val.con "QType" []) _ (Eval.var _ _ _ rfl)
            apply MatchClause.conMiss
            · intro _ h; injection h with ht; exact absurd ht (by decide)
            · apply MatchClause.default; exact Eval.int _ 1
        · rfl
  | qCtor =>
    rcases hok with ⟨u, rfl, hu⟩
    apply Eval.matchE _ _ _ (Val.con "True" []) _
    · apply Eval.global _ _ _ [encodeValList [u]] fn_name_list_p _
      · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
      · exact hp.l_name_list_p
      · rfl
      · apply eval_name_list_p_complete hp [u]
        intro x hx; cases hx with | head => exact hu | tail _ hx' => cases hx'
    · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
      apply Eval.matchE _ _ _ (Val.con "True" []) _
      · apply Eval.global _ _ _ [encodeValList [u]] fn_distinct_p _
        · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
        · exact hp.l_distinct_p
        · rfl
        · exact eval_distinct_p_1_complete hp u
      · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
        apply Eval.prim _ _ _ [Val.int 1, Val.int 1] _
        · apply EvalList.cons _ _ _ _ _
          · apply Eval.global _ _ _ [encodeValList [u]] fn_length _
            · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
            · exact hp.l_length
            · rfl
            · exact eval_length_complete hp [u]
          · apply EvalList.cons _ _ _ _ _ _ (EvalList.nil _)
            apply Eval.matchE _ _ _ (Val.con "QCtor" []) _ (Eval.var _ _ _ rfl)
            apply MatchClause.conMiss
            · intro _ h; injection h with ht; exact absurd ht (by decide)
            · apply MatchClause.default; exact Eval.int _ 1
        · rfl
  | qInd =>
    rcases hok with ⟨u, rfl, hu⟩
    apply Eval.matchE _ _ _ (Val.con "True" []) _
    · apply Eval.global _ _ _ [encodeValList [u]] fn_name_list_p _
      · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
      · exact hp.l_name_list_p
      · rfl
      · apply eval_name_list_p_complete hp [u]
        intro x hx; cases hx with | head => exact hu | tail _ hx' => cases hx'
    · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
      apply Eval.matchE _ _ _ (Val.con "True" []) _
      · apply Eval.global _ _ _ [encodeValList [u]] fn_distinct_p _
        · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
        · exact hp.l_distinct_p
        · rfl
        · exact eval_distinct_p_1_complete hp u
      · apply MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
        apply Eval.prim _ _ _ [Val.int 1, Val.int 1] _
        · apply EvalList.cons _ _ _ _ _
          · apply Eval.global _ _ _ [encodeValList [u]] fn_length _
            · exact EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _)
            · exact hp.l_length
            · rfl
            · exact eval_length_complete hp [u]
          · apply EvalList.cons _ _ _ _ _ _ (EvalList.nil _)
            apply Eval.matchE _ _ _ (Val.con "QInd" []) _ (Eval.var _ _ _ rfl)
            apply MatchClause.conMiss
            · intro _ h; injection h with ht; exact absurd ht (by decide)
            · apply MatchClause.default; exact Eval.int _ 1
        · rfl

/-! ### 8. Canonical de Bruijn type evaluation (`eq-type`, `eq-refl-type`, `rel-type`, `quot-app`, `quot-type`) -/

private theorem eval_eq_type_inv {p : Prog} {w r : Val}
    (h : Eval p [("w", w)] fn_eq_type.body (Result.val r)) :
    r = eqTypeVal w := by
  unfold fn_eq_type at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs1, hvs1, hr1⟩
  rcases evalList_2_inv hvs1 with ⟨a1, b1, rfl, ha1, hb1⟩
  rcases eval_con_inv ha1 with ⟨vs2, hvs2, ha1'⟩
  rcases evalList_1_inv hvs2 with ⟨vw, rfl, hvw⟩
  cases eval_var_eq hvw rfl; injection ha1' with ha1''; subst ha1''
  rcases eval_con_inv hb1 with ⟨vs3, hvs3, hb1'⟩
  rcases evalList_2_inv hvs3 with ⟨a2, b2, rfl, ha2, hb2⟩
  rcases eval_con_inv ha2 with ⟨vs4, hvs4, ha2'⟩
  rcases evalList_1_inv hvs4 with ⟨i0, rfl, hi0⟩
  have := eval_int_inv hi0; injection this with hi0'; subst hi0'
  injection ha2' with ha2''; subst ha2''
  rcases eval_con_inv hb2 with ⟨vs5, hvs5, hb2'⟩
  rcases evalList_2_inv hvs5 with ⟨a3, b3, rfl, ha3, hb3⟩
  rcases eval_con_inv ha3 with ⟨vs6, hvs6, ha3'⟩
  rcases evalList_1_inv hvs6 with ⟨i1, rfl, hi1⟩
  have := eval_int_inv hi1; injection this with hi1'; subst hi1'
  injection ha3' with ha3''; subst ha3''
  rcases eval_con_inv hb3 with ⟨vs7, hvs7, hb3'⟩
  rcases evalList_1_inv hvs7 with ⟨vz, rfl, hvz⟩
  rcases eval_con_inv hvz with ⟨vs8, hvs8, hvz'⟩
  rw [evalList_nil_inv hvs8] at hvz'; injection hvz' with hvz''; subst hvz''
  injection hb3' with hb3''; subst hb3''
  injection hb2' with hb2''; subst hb2''
  injection hb1' with hb1''; subst hb1''
  injection hr1

private theorem eval_eq_refl_type_inv {p : Prog} {w r : Val}
    (h : Eval p [("w", w)] fn_eq_refl_type.body (Result.val r)) :
    r = eqReflTypeVal w := by
  unfold fn_eq_refl_type at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs1, hvs1, hr1⟩
  rcases evalList_2_inv hvs1 with ⟨a1, b1, rfl, ha1, hb1⟩
  rcases eval_con_inv ha1 with ⟨vs2, hvs2, ha1'⟩
  rcases evalList_1_inv hvs2 with ⟨vw, rfl, hvw⟩
  cases eval_var_eq hvw rfl; injection ha1' with ha1''; subst ha1''
  rcases eval_con_inv hb1 with ⟨vs3, hvs3, hb1'⟩
  rcases evalList_2_inv hvs3 with ⟨a2, b2, rfl, ha2, hb2⟩
  rcases eval_con_inv ha2 with ⟨vs4, hvs4, ha2'⟩
  rcases evalList_1_inv hvs4 with ⟨i0, rfl, hi0⟩
  have := eval_int_inv hi0; injection this with hi0'; subst hi0'
  injection ha2' with ha2''; subst ha2''
  rcases eval_con_inv hb2 with ⟨vs5, hvs5, hb2'⟩
  rcases evalList_2_inv hvs5 with ⟨app2, bv0b, rfl, happ2, hbv0b⟩
  rcases eval_con_inv hbv0b with ⟨vs6, hvs6, hbv0b'⟩
  rcases evalList_1_inv hvs6 with ⟨i0b, rfl, hi0b⟩
  have := eval_int_inv hi0b; injection this with hi0b'; subst hi0b'
  injection hbv0b' with hbv0b''; subst hbv0b''
  rcases eval_con_inv happ2 with ⟨vs7, hvs7, happ2'⟩
  rcases evalList_2_inv hvs7 with ⟨app1, bv0a, rfl, happ1, hbv0a⟩
  rcases eval_con_inv hbv0a with ⟨vs8, hvs8, hbv0a'⟩
  rcases evalList_1_inv hvs8 with ⟨i0a, rfl, hi0a⟩
  have := eval_int_inv hi0a; injection this with hi0a'; subst hi0a'
  injection hbv0a' with hbv0a''; subst hbv0a''
  rcases eval_con_inv happ1 with ⟨vs9, hvs9, happ1'⟩
  rcases evalList_2_inv hvs9 with ⟨cst, bv1, rfl, hcst, hbv1⟩
  rcases eval_con_inv hbv1 with ⟨vs10, hvs10, hbv1'⟩
  rcases evalList_1_inv hvs10 with ⟨i1, rfl, hi1⟩
  have := eval_int_inv hi1; injection this with hi1'; subst hi1'
  injection hbv1' with hbv1''; subst hbv1''
  rcases eval_con_inv hcst with ⟨vs11, hvs11, hcst'⟩
  rcases evalList_2_inv hvs11 with ⟨neq, lw, rfl, hneq, hlw⟩
  rcases eval_con_inv hneq with ⟨vs12, hvs12, hneq'⟩
  rcases evalList_2_inv hvs12 with ⟨an, cs, rfl, han, hcs⟩
  rcases eval_con_inv han with ⟨vs13, hvs13, han'⟩
  rw [evalList_nil_inv hvs13] at han'; injection han' with han''; subst han''
  have := eval_str_lit_2 hcs; subst this
  injection hneq' with hneq''; subst hneq''
  rcases eval_con_inv hlw with ⟨vs14, hvs14, hlw'⟩
  rcases evalList_2_inv hvs14 with ⟨vw2, vnil, rfl, hvw2, hvnil⟩
  cases eval_var_eq hvw2 rfl
  rcases eval_con_inv hvnil with ⟨vs15, hvs15, hvnil'⟩
  rw [evalList_nil_inv hvs15] at hvnil'; injection hvnil' with hvnil''; subst hvnil''
  injection hlw' with hlw''; subst hlw''
  injection hcst' with hcst''; subst hcst''
  injection happ1' with happ1''; subst happ1''
  injection happ2' with happ2''; subst happ2''
  injection hb2' with hb2''; subst hb2''
  injection hb1' with hb1''; subst hb1''
  injection hr1

private theorem eval_rel_type_inv {p : Prog} {k : Int} {r : Val}
    (h : Eval p [("k", Val.int k)] fn_rel_type.body (Result.val r)) :
    r = relTypeVal k := by
  unfold fn_rel_type at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs1, hvs1, hr1⟩
  rcases evalList_2_inv hvs1 with ⟨a1, b1, rfl, ha1, hb1⟩
  rcases eval_con_inv ha1 with ⟨vs2, hvs2, ha1'⟩
  rcases evalList_1_inv hvs2 with ⟨vk, rfl, hvk⟩
  cases eval_var_eq hvk rfl; injection ha1' with ha1''; subst ha1''
  rcases eval_con_inv hb1 with ⟨vs3, hvs3, hb1'⟩
  rcases evalList_2_inv hvs3 with ⟨a2, b2, rfl, ha2, hb2⟩
  rcases eval_con_inv ha2 with ⟨vs4, hvs4, ha2'⟩
  rcases evalList_1_inv hvs4 with ⟨vk1, rfl, hvk1⟩
  rcases eval_prim_inv hvk1 with ⟨pvs, hpvs, hpr⟩
  rcases evalList_2_inv hpvs with ⟨pk, p1, rfl, hpk, hp1⟩
  cases eval_var_eq hpk rfl
  have := eval_int_inv hp1; injection this with hp1'; subst hp1'
  simp only [evalPrim] at hpr; injection hpr with hpr'; subst hpr'
  injection ha2' with ha2''; subst ha2''
  rcases eval_con_inv hb2 with ⟨vs5, hvs5, hb2'⟩
  rcases evalList_1_inv hvs5 with ⟨vz, rfl, hvz⟩
  rcases eval_con_inv hvz with ⟨vs6, hvs6, hvz'⟩
  rw [evalList_nil_inv hvs6] at hvz'; injection hvz' with hvz''; subst hvz''
  injection hb2' with hb2''; subst hb2''
  injection hb1' with hb1''; subst hb1''
  injection hr1

private theorem eval_quot_app_inv {p : Prog} {u a r res : Val}
    (h : Eval p [("u", u), ("a", a), ("r", r)] fn_quot_app.body (Result.val res)) :
    res = quotAppVal u a r := by
  unfold fn_quot_app at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs1, hvs1, hr1⟩
  rcases evalList_2_inv hvs1 with ⟨app1, vr, rfl, happ1, hvr⟩
  cases eval_var_eq hvr rfl
  rcases eval_con_inv happ1 with ⟨vs2, hvs2, happ1'⟩
  rcases evalList_2_inv hvs2 with ⟨cst, va, rfl, hcst, hva⟩
  cases eval_var_eq hva rfl
  rcases eval_con_inv hcst with ⟨vs3, hvs3, hcst'⟩
  rcases evalList_2_inv hvs3 with ⟨nq, lu, rfl, hnq, hlu⟩
  rcases eval_con_inv hnq with ⟨vs4, hvs4, hnq'⟩
  rcases evalList_2_inv hvs4 with ⟨an, cs, rfl, han, hcs⟩
  rcases eval_con_inv han with ⟨vs5, hvs5, han'⟩
  rw [evalList_nil_inv hvs5] at han'; injection han' with han''; subst han''
  have := eval_str_lit_4 hcs; subst this
  injection hnq' with hnq''; subst hnq''
  rcases eval_con_inv hlu with ⟨vs6, hvs6, hlu'⟩
  rcases evalList_2_inv hvs6 with ⟨vu, vnil, rfl, hvu, hvnil⟩
  cases eval_var_eq hvu rfl
  rcases eval_con_inv hvnil with ⟨vs7, hvs7, hvnil'⟩
  rw [evalList_nil_inv hvs7] at hvnil'; injection hvnil' with hvnil''; subst hvnil''
  injection hlu' with hlu''; subst hlu''
  injection hcst' with hcst''; subst hcst''
  injection happ1' with happ1''; subst happ1''
  injection hr1

private theorem eval_bvar_lit {p : Prog} {env : Env} {i : Int} {r : Val}
    (h : Eval p env (Expr.con "BVar" [Expr.int i]) (Result.val r)) :
    r = Val.con "BVar" [Val.int i] := by
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_1_inv hvs with ⟨v, rfl, hv⟩
  have := eval_int_inv hv; injection this with h'; subst h'; injection hr

private theorem eval_sort_zero_lit {p : Prog} {env : Env} {r : Val}
    (h : Eval p env (Expr.con "Sort" [Expr.con "Zero" []]) (Result.val r)) :
    r = Val.con "Sort" [Val.con "Zero" []] := by
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_1_inv hvs with ⟨v, rfl, hv⟩
  rcases eval_con_inv hv with ⟨vs2, hvs2, hv'⟩
  rw [evalList_nil_inv hvs2] at hv'; injection hv' with hv''; subst hv''; injection hr

private theorem eval_rel_type_0_call {p : Prog} (hp : QuotProg p) {env : Env} {r : Val}
    (h : Eval p env (Expr.global "rel-type" [Expr.int 0]) (Result.val r)) :
    r = relTypeVal 0 := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_rel_type] at hlook; injection hlook with hd; subst hd
  rcases evalList_1_inv hvs with ⟨v, rfl, hv⟩
  have := eval_int_inv hv; injection this with h'; subst h'
  exact eval_rel_type_inv hbody

private theorem eval_quot_app_bvar_call {p : Prog} (hp : QuotProg p) {env : Env}
    {u : Val} {i j : Int} {r : Val}
    (hu : lookupEnv env "u" = some u)
    (h : Eval p env
      (Expr.global "quot-app" [Expr.var "u", Expr.con "BVar" [Expr.int i], Expr.con "BVar" [Expr.int j]])
      (Result.val r)) :
    r = quotAppVal u (Val.con "BVar" [Val.int i]) (Val.con "BVar" [Val.int j]) := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_quot_app] at hlook; injection hlook with hd; subst hd
  rcases evalList_3_inv hvs with ⟨vu, va, vr, rfl, hvu, hva, hvr⟩
  cases eval_var_eq hvu hu
  have := eval_bvar_lit hva; subst this
  have := eval_bvar_lit hvr; subst this
  exact eval_quot_app_inv hbody

private theorem eval_sort_var {p : Prog} {env : Env} {x : String} {u r : Val}
    (hx : lookupEnv env x = some u)
    (h : Eval p env (Expr.con "Sort" [Expr.var x]) (Result.val r)) :
    r = Val.con "Sort" [u] := by
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_1_inv hvs with ⟨v, rfl, hv⟩
  cases eval_var_eq hv hx; injection hr

theorem eval_quot_type_for_inv {p : Prog} (hp : QuotProg p) (v32 : Val) (q : MQuotKind) (us : Val) {r : Val}
    (h : Eval p [("v32", v32), ("q", encodeQuotKind q), ("us", us)] fn_quot_type_for.body (Result.val r)) :
    match q with
    | .qType => ∃ u more, us = Val.con "Cons" [u, more] ∧
        ((v32 = Val.con "False" [] ∧ r = quotTypeQType u) ∨
         (v32 = Val.con "True" [] ∧ r = quotTypeQTypeV32 u))
    | .qCtor => ∃ u more, us = Val.con "Cons" [u, more] ∧ r = quotTypeQCtor u
    | .qLift => ∃ u v rest, us = Val.con "Cons" [u, Val.con "Cons" [v, rest]] ∧ r = quotTypeQLift u v
    | .qInd  => ∃ u more, us = Val.con "Cons" [u, more] ∧ r = quotTypeQInd u := by
  unfold fn_quot_type_for at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vus, hvus, hmus⟩
  cases eval_var_eq hvus rfl
  cases hmus with
  | conMiss _ _ _ _ _ _ _ _ hmus2 => exact absurd hmus2 matchClause_nil_false
  | conHit _ _ _ _ _ _ vargs _ heq hlen hlet =>
    rcases vargs_2_of_len2 hlen with ⟨un, more, rfl⟩
    subst heq
    rcases eval_letE_inv hlet with ⟨vu, hvu, hmqE⟩
    rcases eval_con_inv hvu with ⟨pvs, hpvs, hvu'⟩
    rcases evalList_1_inv hpvs with ⟨vun, rfl, hvun⟩
    cases eval_var_eq hvun rfl
    injection hvu' with hvu''; subst hvu''
    rcases eval_matchE_inv hmqE with ⟨vq, hvq, hmq⟩
    cases eval_var_eq hvq rfl
    cases q with
    | qType =>
      have hb := matchClause_con_hit rfl hmq
      rcases eval_con_inv hb with ⟨vs1, hvs1, hr1⟩
      rcases evalList_2_inv hvs1 with ⟨a1, b1, rfl, ha1, hb1⟩
      have := eval_sort_var rfl ha1; subst this
      rcases eval_con_inv hb1 with ⟨vs2, hvs2, hb1'⟩
      rcases evalList_2_inv hvs2 with ⟨a2, b2, rfl, ha2, hb2⟩
      have := eval_rel_type_0_call hp ha2; subst this
      rcases eval_matchE_inv hb2 with ⟨vv32, hvv32, hmv32⟩
      cases eval_var_eq hvv32 rfl
      cases hmv32 with
      | conHit _ _ _ _ _ _ va _ hveq hvlen hbt =>
        cases va with
        | cons _ _ => cases hvlen
        | nil =>
          subst hveq
          rcases eval_con_inv hbt with ⟨vs3, hvs3, hbt'⟩
          rcases evalList_1_inv hvs3 with ⟨vl, rfl, hvl⟩
          rcases eval_con_inv hvl with ⟨vs4, hvs4, hvl'⟩
          rcases evalList_2_inv hvs4 with ⟨m1, m2, rfl, hm1, hm2⟩
          rcases eval_con_inv hm1 with ⟨vs5, hvs5, hm1'⟩
          rcases evalList_1_inv hvs5 with ⟨z1, rfl, hz1⟩
          rcases eval_con_inv hz1 with ⟨vs6, hvs6, hz1'⟩
          rw [evalList_nil_inv hvs6] at hz1'; injection hz1' with hz1''; subst hz1''
          injection hm1' with hm1''; subst hm1''
          cases eval_var_eq hm2 rfl
          injection hvl' with hvl''; subst hvl''
          injection hbt' with hbt''; subst hbt''
          injection hb1' with hb1''; subst hb1''
          injection hr1 with hr1'; subst hr1'
          exact ⟨un, more, rfl, Or.inr ⟨rfl, rfl⟩⟩
      | conMiss _ _ _ _ _ _ _ _ hmv32' =>
        cases hmv32' with
        | conHit _ _ _ _ _ _ va _ hveq hvlen hbf =>
          cases va with
          | cons _ _ => cases hvlen
          | nil =>
            subst hveq
            have := eval_sort_var rfl hbf; subst this
            injection hb1' with hb1''; subst hb1''
            injection hr1 with hr1'; subst hr1'
            exact ⟨un, more, rfl, Or.inl ⟨rfl, rfl⟩⟩
        | conMiss _ _ _ _ _ _ _ _ hmv32'' => exact absurd hmv32'' matchClause_nil_false
    | qCtor =>
      have hmq := matchClause_con_miss (by decide) hmq
      have hb := matchClause_con_hit rfl hmq
      rcases eval_con_inv hb with ⟨vs1, hvs1, hr1⟩
      rcases evalList_2_inv hvs1 with ⟨a1, b1, rfl, ha1, hb1⟩
      have := eval_sort_var rfl ha1; subst this
      rcases eval_con_inv hb1 with ⟨vs2, hvs2, hb1'⟩
      rcases evalList_2_inv hvs2 with ⟨a2, b2, rfl, ha2, hb2⟩
      have := eval_rel_type_0_call hp ha2; subst this
      rcases eval_con_inv hb2 with ⟨vs3, hvs3, hb2'⟩
      rcases evalList_2_inv hvs3 with ⟨a3, b3, rfl, ha3, hb3⟩
      have := eval_bvar_lit ha3; subst this
      have := eval_quot_app_bvar_call hp rfl hb3; subst this
      injection hb2' with hb2''; subst hb2''
      injection hb1' with hb1''; subst hb1''
      injection hr1 with hr1'; subst hr1'
      exact ⟨un, more, rfl, rfl⟩
    | qLift =>
      have hmq := matchClause_con_miss (by decide) hmq
      have hmq := matchClause_con_miss (by decide) hmq
      have hb := matchClause_con_hit rfl hmq
      rcases eval_matchE_inv hb with ⟨vmore, hvmore, hmmore⟩
      cases eval_var_eq hvmore rfl
      cases hmmore with
      | conMiss _ _ _ _ _ _ _ _ hm2 => exact absurd hm2 matchClause_nil_false
      | conHit _ _ _ _ _ _ margs _ heqm hlenm hletv =>
        rcases vargs_2_of_len2 hlenm with ⟨vn, rest, rfl⟩
        subst heqm
        rcases eval_letE_inv hletv with ⟨vv, hvv, hpi⟩
        rcases eval_con_inv hvv with ⟨pvs2, hpvs2, hvv'⟩
        rcases evalList_1_inv hpvs2 with ⟨vvn, rfl, hvvn⟩
        cases eval_var_eq hvvn rfl
        injection hvv' with hvv''; subst hvv''
        -- Unwind the 6 nested Pis of Quot.lift
        rcases eval_con_inv hpi with ⟨vs1, hvs1, hr1⟩
        rcases evalList_2_inv hvs1 with ⟨a1, b1, rfl, ha1, hb1⟩
        have := eval_sort_var rfl ha1; subst this
        rcases eval_con_inv hb1 with ⟨vs2, hvs2, hb1'⟩
        rcases evalList_2_inv hvs2 with ⟨a2, b2, rfl, ha2, hb2⟩
        have := eval_rel_type_0_call hp ha2; subst this
        rcases eval_con_inv hb2 with ⟨vs3, hvs3, hb2'⟩
        rcases evalList_2_inv hvs3 with ⟨a3, b3, rfl, ha3, hb3⟩
        have := eval_sort_var rfl ha3; subst this
        rcases eval_con_inv hb3 with ⟨vs4, hvs4, hb3'⟩
        rcases evalList_2_inv hvs4 with ⟨a4, b4, rfl, ha4, hb4⟩
        -- f : α → β
        rcases eval_con_inv ha4 with ⟨vsf, hvsf, ha4'⟩
        rcases evalList_2_inv hvsf with ⟨fa, fb, rfl, hfa, hfb⟩
        have := eval_bvar_lit hfa; subst this
        have := eval_bvar_lit hfb; subst this
        injection ha4' with ha4''; subst ha4''
        -- h : Π a b, r a b → Eq.{v} β (f a) (f b)
        rcases eval_con_inv hb4 with ⟨vs5, hvs5, hb4'⟩
        rcases evalList_2_inv hvs5 with ⟨a5, b5, rfl, ha5, hb5⟩
        rcases eval_con_inv ha5 with ⟨vsh1, hvsh1, ha5'⟩
        rcases evalList_2_inv hvsh1 with ⟨h1a, h1b, rfl, hh1a, hh1b⟩
        have := eval_bvar_lit hh1a; subst this
        rcases eval_con_inv hh1b with ⟨vsh2, hvsh2, hh1b'⟩
        rcases evalList_2_inv hvsh2 with ⟨h2a, h2b, rfl, hh2a, hh2b⟩
        have := eval_bvar_lit hh2a; subst this
        rcases eval_con_inv hh2b with ⟨vsh3, hvsh3, hh2b'⟩
        rcases evalList_2_inv hvsh3 with ⟨h3a, h3b, rfl, hh3a, hh3b⟩
        -- r a b
        rcases eval_con_inv hh3a with ⟨vsrab, hvsrab, hh3a'⟩
        rcases evalList_2_inv hvsrab with ⟨ra, rb, rfl, hra, hrb⟩
        have := eval_bvar_lit hrb; subst this
        rcases eval_con_inv hra with ⟨vsra, hvsra, hra'⟩
        rcases evalList_2_inv hvsra with ⟨rr, ra0, rfl, hrr, hra0⟩
        have := eval_bvar_lit hrr; subst this
        have := eval_bvar_lit hra0; subst this
        injection hra' with hra''; subst hra''
        injection hh3a' with hh3a''; subst hh3a''
        -- Eq.{v} β (f a) (f b)
        rcases eval_con_inv hh3b with ⟨vseq3, hvseq3, hh3b'⟩
        rcases evalList_2_inv hvseq3 with ⟨eq2, fbt, rfl, heq2, hfbt⟩
        rcases eval_con_inv hfbt with ⟨vsfb, hvsfb, hfbt'⟩
        rcases evalList_2_inv hvsfb with ⟨f1, b0, rfl, hf1, hb0⟩
        have := eval_bvar_lit hf1; subst this
        have := eval_bvar_lit hb0; subst this
        injection hfbt' with hfbt''; subst hfbt''
        rcases eval_con_inv heq2 with ⟨vseq2, hvseq2, heq2'⟩
        rcases evalList_2_inv hvseq2 with ⟨eq1, fat, rfl, heq1, hfat⟩
        rcases eval_con_inv hfat with ⟨vsfa, hvsfa, hfat'⟩
        rcases evalList_2_inv hvsfa with ⟨f2, a0, rfl, hf2, ha0⟩
        have := eval_bvar_lit hf2; subst this
        have := eval_bvar_lit ha0; subst this
        injection hfat' with hfat''; subst hfat''
        rcases eval_con_inv heq1 with ⟨vseq1, hvseq1, heq1'⟩
        rcases evalList_2_inv hvseq1 with ⟨eqc, bet, rfl, heqc, hbet⟩
        have := eval_bvar_lit hbet; subst this
        rcases eval_con_inv heqc with ⟨vseqc, hvseqc, heqc'⟩
        rcases evalList_2_inv hvseqc with ⟨neq, lv, rfl, hneq, hlv⟩
        rcases eval_con_inv hneq with ⟨vsneq, hvsneq, hneq'⟩
        rcases evalList_2_inv hvsneq with ⟨an, cs, rfl, han, hcs⟩
        rcases eval_con_inv han with ⟨vsan, hvsan, han'⟩
        rw [evalList_nil_inv hvsan] at han'; injection han' with han''; subst han''
        have := eval_str_lit_2 hcs; subst this
        injection hneq' with hneq''; subst hneq''
        rcases eval_con_inv hlv with ⟨vslv, hvslv, hlv'⟩
        rcases evalList_2_inv hvslv with ⟨vv', vnil, rfl, hvv2, hvnil⟩
        cases eval_var_eq hvv2 rfl
        rcases eval_con_inv hvnil with ⟨vsnil, hvsnil, hvnil'⟩
        rw [evalList_nil_inv hvsnil] at hvnil'; injection hvnil' with hvnil''; subst hvnil''
        injection hlv' with hlv''; subst hlv''
        injection heqc' with heqc''; subst heqc''
        injection heq1' with heq1''; subst heq1''
        injection heq2' with heq2''; subst heq2''
        injection hh3b' with hh3b''; subst hh3b''
        injection hh2b' with hh2b''; subst hh2b''
        injection hh1b' with hh1b''; subst hh1b''
        injection ha5' with ha5''; subst ha5''
        -- q : Quot α r → β
        rcases eval_con_inv hb5 with ⟨vs6, hvs6, hb5'⟩
        rcases evalList_2_inv hvs6 with ⟨a6, b6, rfl, ha6, hb6⟩
        have := eval_quot_app_bvar_call hp rfl ha6; subst this
        have := eval_bvar_lit hb6; subst this
        injection hb5' with hb5''; subst hb5''
        injection hb4' with hb4''; subst hb4''
        injection hb3' with hb3''; subst hb3''
        injection hb2' with hb2''; subst hb2''
        injection hb1' with hb1''; subst hb1''
        injection hr1 with hr1'; subst hr1'
        exact ⟨un, vn, rest, rfl, rfl⟩
    | qInd =>
      have hmq := matchClause_con_miss (by decide) hmq
      have hmq := matchClause_con_miss (by decide) hmq
      have hmq := matchClause_con_miss (by decide) hmq
      have hb := matchClause_con_hit rfl hmq
      rcases eval_con_inv hb with ⟨vs1, hvs1, hr1⟩
      rcases evalList_2_inv hvs1 with ⟨a1, b1, rfl, ha1, hb1⟩
      have := eval_sort_var rfl ha1; subst this
      rcases eval_con_inv hb1 with ⟨vs2, hvs2, hb1'⟩
      rcases evalList_2_inv hvs2 with ⟨a2, b2, rfl, ha2, hb2⟩
      have := eval_rel_type_0_call hp ha2; subst this
      rcases eval_con_inv hb2 with ⟨vs3, hvs3, hb2'⟩
      rcases evalList_2_inv hvs3 with ⟨a3, b3, rfl, ha3, hb3⟩
      -- β : Quot α r → Prop
      rcases eval_con_inv ha3 with ⟨vsbet, hvsbet, ha3'⟩
      rcases evalList_2_inv hvsbet with ⟨ba, bb, rfl, hba, hbb⟩
      have := eval_quot_app_bvar_call hp rfl hba; subst this
      have := eval_sort_zero_lit hbb; subst this
      injection ha3' with ha3''; subst ha3''
      -- mk : Π a, β (Quot.mk α r a)
      rcases eval_con_inv hb3 with ⟨vs4, hvs4, hb3'⟩
      rcases evalList_2_inv hvs4 with ⟨a4, b4, rfl, ha4, hb4⟩
      rcases eval_con_inv ha4 with ⟨vsmk, hvsmk, ha4'⟩
      rcases evalList_2_inv hvsmk with ⟨mka, mkb, rfl, hmka, hmkb⟩
      have := eval_bvar_lit hmka; subst this
      rcases eval_con_inv hmkb with ⟨vsapp, hvsapp, hmkb'⟩
      rcases evalList_2_inv hvsapp with ⟨betv, qmka, rfl, hbetv, hqmka⟩
      have := eval_bvar_lit hbetv; subst this
      rcases eval_con_inv hqmka with ⟨vs3a, hvs3a, hqmka'⟩
      rcases evalList_2_inv hvs3a with ⟨qm2, a0, rfl, hqm2, ha0⟩
      have := eval_bvar_lit ha0; subst this
      rcases eval_con_inv hqm2 with ⟨vs2a, hvs2a, hqm2'⟩
      rcases evalList_2_inv hvs2a with ⟨qm1, r0, rfl, hqm1, hr0⟩
      have := eval_bvar_lit hr0; subst this
      rcases eval_con_inv hqm1 with ⟨vs1a, hvs1a, hqm1'⟩
      rcases evalList_2_inv hvs1a with ⟨qmc, al0, rfl, hqmc, hal0⟩
      have := eval_bvar_lit hal0; subst this
      rcases eval_con_inv hqmc with ⟨vsqmc, hvsqmc, hqmc'⟩
      rcases evalList_2_inv hvsqmc with ⟨nqm, lu, rfl, hnqm, hlu⟩
      rcases eval_global_inv hnqm with ⟨nmvs, nmd, hnmvs, hnmlook, _, hnmbody⟩
      rw [hp.l_nm2] at hnmlook; injection hnmlook with hnmd; subst hnmd
      rcases evalList_2_inv hnmvs with ⟨ns1, ns2, rfl, hns1, hns2⟩
      have := eval_str_lit_4 hns1; subst this
      have := eval_str_lit_2 hns2; subst this
      have := eval_nm2_inv hnmbody; subst this
      rcases eval_con_inv hlu with ⟨vslu, hvslu, hlu'⟩
      rcases evalList_2_inv hvslu with ⟨vu2, vnil, rfl, hvu2, hvnil⟩
      cases eval_var_eq hvu2 rfl
      rcases eval_con_inv hvnil with ⟨vsnil, hvsnil, hvnil'⟩
      rw [evalList_nil_inv hvsnil] at hvnil'; injection hvnil' with hvnil''; subst hvnil''
      injection hlu' with hlu''; subst hlu''
      injection hqmc' with hqmc''; subst hqmc''
      injection hqm1' with hqm1''; subst hqm1''
      injection hqm2' with hqm2''; subst hqm2''
      injection hqmka' with hqmka''; subst hqmka''
      injection hmkb' with hmkb''; subst hmkb''
      injection ha4' with ha4''; subst ha4''
      -- q : Quot α r → β q
      rcases eval_con_inv hb4 with ⟨vs5, hvs5, hb4'⟩
      rcases evalList_2_inv hvs5 with ⟨a5, b5, rfl, ha5, hb5⟩
      have := eval_quot_app_bvar_call hp rfl ha5; subst this
      rcases eval_con_inv hb5 with ⟨vsbq, hvsbq, hb5'⟩
      rcases evalList_2_inv hvsbq with ⟨bq1, bq2, rfl, hbq1, hbq2⟩
      have := eval_bvar_lit hbq1; subst this
      have := eval_bvar_lit hbq2; subst this
      injection hb5' with hb5''; subst hb5''
      injection hb4' with hb4''; subst hb4''
      injection hb3' with hb3''; subst hb3''
      injection hb2' with hb2''; subst hb2''
      injection hb1' with hb1''; subst hb1''
      injection hr1 with hr1'; subst hr1'
      exact ⟨un, more, rfl, rfl⟩

theorem eval_quot_type_inv {p : Prog} (hp : QuotProg p) (q : MQuotKind) (us : Val) {r : Val}
    (h : Eval p [("q", encodeQuotKind q), ("us", us)] fn_quot_type.body (Result.val r)) :
    match q with
    | .qType => ∃ u more, us = Val.con "Cons" [u, more] ∧ r = quotTypeQType u
    | .qCtor => ∃ u more, us = Val.con "Cons" [u, more] ∧ r = quotTypeQCtor u
    | .qLift => ∃ u v rest, us = Val.con "Cons" [u, Val.con "Cons" [v, rest]] ∧ r = quotTypeQLift u v
    | .qInd  => ∃ u more, us = Val.con "Cons" [u, more] ∧ r = quotTypeQInd u := by
  unfold fn_quot_type at h; dsimp only at h
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_quot_type_for] at hlook; injection hlook with hd; subst hd
  rcases evalList_3_inv hvs with ⟨vf, vq, vus, rfl, hvf, hvq, hvus⟩
  rcases eval_con_inv hvf with ⟨vfs, hvfs, hvf'⟩
  rw [evalList_nil_inv hvfs] at hvf'; injection hvf' with hvf''; subst hvf''
  cases eval_var_eq hvq rfl; cases eval_var_eq hvus rfl
  have hres := eval_quot_type_for_inv hp (Val.con "False" []) q us hbody
  cases q with
  | qType =>
    rcases hres with ⟨u, more, heq, ⟨_, hr⟩ | ⟨hbad, _⟩⟩
    · exact ⟨u, more, heq, hr⟩
    · simp at hbad
  | qCtor => exact hres
  | qLift => exact hres
  | qInd  => exact hres

/-! ### 9. Soundness of `quot-has-kind?`, `quot-prereqs-ok?`, `eq-shape-ok?`, `check-fresh` -/

private theorem eval_quot_has_kind_sound {p : Prog} (hp : QuotProg p)
    (t : MTree) (m : Val) (name : MName) (expected : MQuotKind)
    (h : Eval p [("env", encodeEnv t m), ("name", encodeName name), ("expected", encodeQuotKind expected)]
      fn_quot_has_kind_p.body (Result.val (Val.con "True" []))) :
    HasQuotKind t name expected := by
  unfold fn_quot_has_kind_p at h; dsimp only at h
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
    have hml2 := matchClause_con_miss (by decide) hml
    have hb := matchClause_con_hit rfl hml2
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; simp at hr
  | some c =>
    rw [htl] at hml; simp only [encodeOption] at hml
    have hb := matchClause_con_hit rfl hml
    rcases eval_matchE_inv hb with ⟨vk, hvk, hmk⟩
    rcases eval_global_inv hvk with ⟨kvs, kd, hkvs, hklook, _, hkbody⟩
    rw [hp.l_constant_kind] at hklook; injection hklook with hkd; subst hkd
    rcases evalList_1_inv hkvs with ⟨kc, rfl, hkc⟩
    cases eval_var_eq hkc rfl
    rcases eval_constant_kind_inv hkbody with ⟨cn, cus, cty, cv, ch, chint, cax, cok, rfl⟩
    cases hmk with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hbeq =>
      rcases vargs_1_of_len1 hlen with ⟨vq, rfl⟩
      subst heq
      rcases eval_equal_true_inv hbeq with ⟨v1, v2, hv1, hv2, hveq⟩
      cases eval_var_eq hv1 rfl; cases eval_var_eq hv2 rfl
      subst hveq
      exact ⟨cn, cus, cty, cv, ch, chint, cax, cok, htl⟩
    | conMiss _ _ _ _ _ _ _ _ hmk2 =>
      have hdef := matchClause_default_inv hmk2
      rcases eval_con_inv hdef with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; simp at hr

theorem eval_quot_prereqs_ok_sound {p : Prog} (hp : QuotProg p)
    (t : MTree) (m : Val) (q : MQuotKind)
    (h : Eval p [("env", encodeEnv t m), ("q", encodeQuotKind q)]
      fn_quot_prereqs_ok_p.body (Result.val (Val.con "True" []))) :
    QuotPrereqsOk t q := by
  unfold fn_quot_prereqs_ok_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vq, hvq, hmq⟩
  cases eval_var_eq hvq rfl
  cases q with
  | qType => trivial
  | qCtor =>
    have hmq := matchClause_con_miss (by decide) hmq
    have hb := matchClause_con_hit rfl hmq
    rcases eval_global_inv hb with ⟨vs, d, hvs, hlook, _, hbody⟩
    rw [hp.l_quot_has_kind] at hlook; injection hlook with hd; subst hd
    rcases evalList_3_inv hvs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    cases eval_var_eq hv1 rfl
    rcases eval_con_inv hv2 with ⟨vs2, hvs2, hv2'⟩
    rcases evalList_2_inv hvs2 with ⟨an, cs, rfl, han, hcs⟩
    rcases eval_con_inv han with ⟨vsan, hvsan, han'⟩
    rw [evalList_nil_inv hvsan] at han'; injection han' with han''; subst han''
    have := eval_str_lit_4 hcs; subst this; injection hv2' with hv2''; subst hv2''
    rcases eval_con_inv hv3 with ⟨vs3, hvs3, hv3'⟩
    rw [evalList_nil_inv hvs3] at hv3'; injection hv3' with hv3''; subst hv3''
    exact eval_quot_has_kind_sound hp t m nameQuot .qType hbody
  | qLift =>
    have hmq := matchClause_con_miss (by decide) hmq
    have hmq := matchClause_con_miss (by decide) hmq
    have hb := matchClause_con_hit rfl hmq
    rcases eval_global_inv hb with ⟨vs, d, hvs, hlook, _, hbody⟩
    rw [hp.l_quot_has_kind] at hlook; injection hlook with hd; subst hd
    rcases evalList_3_inv hvs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    cases eval_var_eq hv1 rfl
    rcases eval_con_inv hv2 with ⟨vs2, hvs2, hv2'⟩
    rcases evalList_2_inv hvs2 with ⟨an, cs, rfl, han, hcs⟩
    rcases eval_con_inv han with ⟨vsan, hvsan, han'⟩
    rw [evalList_nil_inv hvsan] at han'; injection han' with han''; subst han''
    have := eval_str_lit_4 hcs; subst this; injection hv2' with hv2''; subst hv2''
    rcases eval_con_inv hv3 with ⟨vs3, hvs3, hv3'⟩
    rw [evalList_nil_inv hvs3] at hv3'; injection hv3' with hv3''; subst hv3''
    exact eval_quot_has_kind_sound hp t m nameQuot .qType hbody
  | qInd =>
    have hmq := matchClause_con_miss (by decide) hmq
    have hmq := matchClause_con_miss (by decide) hmq
    have hmq := matchClause_con_miss (by decide) hmq
    have hb := matchClause_con_hit rfl hmq
    rcases eval_and_true_inv hb with ⟨hq1, hq2⟩
    constructor
    · rcases eval_global_inv hq1 with ⟨vs, d, hvs, hlook, _, hbody⟩
      rw [hp.l_quot_has_kind] at hlook; injection hlook with hd; subst hd
      rcases evalList_3_inv hvs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
      cases eval_var_eq hv1 rfl
      rcases eval_con_inv hv2 with ⟨vs2, hvs2, hv2'⟩
      rcases evalList_2_inv hvs2 with ⟨an, cs, rfl, han, hcs⟩
      rcases eval_con_inv han with ⟨vsan, hvsan, han'⟩
      rw [evalList_nil_inv hvsan] at han'; injection han' with han''; subst han''
      have := eval_str_lit_4 hcs; subst this; injection hv2' with hv2''; subst hv2''
      rcases eval_con_inv hv3 with ⟨vs3, hvs3, hv3'⟩
      rw [evalList_nil_inv hvs3] at hv3'; injection hv3' with hv3''; subst hv3''
      exact eval_quot_has_kind_sound hp t m nameQuot .qType hbody
    · rcases eval_global_inv hq2 with ⟨vs, d, hvs, hlook, _, hbody⟩
      rw [hp.l_quot_has_kind] at hlook; injection hlook with hd; subst hd
      rcases evalList_3_inv hvs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
      cases eval_var_eq hv1 rfl
      rcases eval_global_inv hv2 with ⟨nmvs, nmd, hnmvs, hnmlook, _, hnmbody⟩
      rw [hp.l_nm2] at hnmlook; injection hnmlook with hnmd; subst hnmd
      rcases evalList_2_inv hnmvs with ⟨ns1, ns2, rfl, hns1, hns2⟩
      have := eval_str_lit_4 hns1; subst this
      have := eval_str_lit_2 hns2; subst this
      have := eval_nm2_inv hnmbody; subst this
      rcases eval_con_inv hv3 with ⟨vs3, hvs3, hv3'⟩
      rw [evalList_nil_inv hvs3] at hv3'; injection hv3' with hv3''; subst hv3''
      exact eval_quot_has_kind_sound hp t m nameQuotMk .qCtor hbody

theorem eval_eq_shape_ok_sound {p : Prog} (hp : QuotProg p) (t : MTree) (m : Val)
    (h : Eval p [("env", encodeEnv t m)] fn_eq_shape_ok_p.body (Result.val (Val.con "True" []))) :
    EqShapeOk t := by
  unfold fn_eq_shape_ok_p at h; dsimp only at h
  -- 1. Lookup Eq
  rcases eval_matchE_inv h with ⟨vl1, hvl1, hml1⟩
  rcases eval_global_inv hvl1 with ⟨lvs1, ld1, hlvs1, hllook1, _, hlbody1⟩
  rw [hp.l_env_lookup] at hllook1; injection hllook1 with hld1; subst hld1
  rcases evalList_2_inv hlvs1 with ⟨le1, ln1, rfl, hle1, hln1⟩
  cases eval_var_eq hle1 rfl
  rcases eval_con_inv hln1 with ⟨vsn1, hvsn1, hln1'⟩
  rcases evalList_2_inv hvsn1 with ⟨an1, cs1, rfl, han1, hcs1⟩
  rcases eval_con_inv han1 with ⟨vsan1, hvsan1, han1'⟩
  rw [evalList_nil_inv hvsan1] at han1'; injection han1' with han1''; subst han1''
  have := eval_str_lit_2 hcs1; subst this; injection hln1' with hln1''; subst hln1''
  have hlook1 := hp.envLookupSound t m nameEq vl1 hlbody1
  subst hlook1
  cases heql : t.lookup nameEq with
  | none =>
    rw [heql] at hml1; simp only [encodeOption] at hml1
    have hml1' := matchClause_con_miss (by decide) hml1
    have hb := matchClause_con_hit rfl hml1'
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; simp at hr
  | some eqc =>
    rw [heql] at hml1; simp only [encodeOption] at hml1
    have hb1 := matchClause_con_hit rfl hml1
    -- 2. Lookup Eq.refl
    rcases eval_matchE_inv hb1 with ⟨vl2, hvl2, hml2⟩
    rcases eval_global_inv hvl2 with ⟨lvs2, ld2, hlvs2, hllook2, _, hlbody2⟩
    rw [hp.l_env_lookup] at hllook2; injection hllook2 with hld2; subst hld2
    rcases evalList_2_inv hlvs2 with ⟨le2, ln2, rfl, hle2, hln2⟩
    cases eval_var_eq hle2 rfl
    rcases eval_global_inv hln2 with ⟨nmvs, nmd, hnmvs, hnmlook, _, hnmbody⟩
    rw [hp.l_nm2] at hnmlook; injection hnmlook with hnmd; subst hnmd
    rcases evalList_2_inv hnmvs with ⟨ns1, ns2, rfl, hns1, hns2⟩
    have := eval_str_lit_2 hns1; subst this
    have := eval_str_lit_4 hns2; subst this
    have := eval_nm2_inv hnmbody; subst this
    have hlook2 := hp.envLookupSound t m nameEqRefl vl2 hlbody2
    subst hlook2
    cases hrefll : t.lookup nameEqRefl with
    | none =>
      rw [hrefll] at hml2; simp only [encodeOption] at hml2
      have hml2' := matchClause_con_miss (by decide) hml2
      have hb := matchClause_con_hit rfl hml2'
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; simp at hr
    | some reflc =>
      rw [hrefll] at hml2; simp only [encodeOption] at hml2
      have hb2 := matchClause_con_hit rfl hml2
      -- 3. constant-kind eq = InductiveK p nidx all ctors is-rec is-refl lvl
      rcases eval_matchE_inv hb2 with ⟨vk1, hvk1, hmk1⟩
      rcases eval_global_inv hvk1 with ⟨kvs1, kd1, hkvs1, hklook1, _, hkbody1⟩
      rw [hp.l_constant_kind] at hklook1; injection hklook1 with hkd1; subst hkd1
      rcases evalList_1_inv hkvs1 with ⟨kc1, rfl, hkc1⟩
      cases eval_var_eq hkc1 rfl
      rcases eval_constant_kind_inv hkbody1 with ⟨eq_n, eq_us, eq_ty, eq_v, eq_h, eq_hint, eq_ax, eq_ok, rfl⟩
      cases hmk1 with
      | conMiss _ _ _ _ _ _ _ _ hmk1' =>
        have hdef := matchClause_default_inv hmk1'
        rcases eval_con_inv hdef with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; simp at hr
      | conHit _ _ _ _ _ _ indArgs _ heqind hlenind hb3 =>
        rcases vargs_7_of_len7 hlenind with ⟨vp, vnidx, vall, vctors, visRec, visRefl, vlvl, rfl⟩
        subst heqind
        -- 4. constant-kind refl = CtorK induct cidx np nf
        rcases eval_matchE_inv hb3 with ⟨vk2, hvk2, hmk2⟩
        rcases eval_global_inv hvk2 with ⟨kvs2, kd2, hkvs2, hklook2, _, hkbody2⟩
        rw [hp.l_constant_kind] at hklook2; injection hklook2 with hkd2; subst hkd2
        rcases evalList_1_inv hkvs2 with ⟨kc2, rfl, hkc2⟩
        cases eval_var_eq hkc2 rfl
        rcases eval_constant_kind_inv hkbody2 with ⟨refl_n, refl_us, refl_ty, refl_v, refl_h, refl_hint, refl_ax, refl_ok, rfl⟩
        cases hmk2 with
        | conMiss _ _ _ _ _ _ _ _ hmk2' =>
          have hdef := matchClause_default_inv hmk2'
          rcases eval_con_inv hdef with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; simp at hr
        | conHit _ _ _ _ _ _ ctorArgs _ heqctor hlenctor hb4 =>
          rcases vargs_4_of_len4 hlenctor with ⟨vinduct, vcidx, vnp, vnf, rfl⟩
          subst heqctor
          -- 5. constant-uparams eq = Cons w ws
          rcases eval_matchE_inv hb4 with ⟨vu1, hvu1, hmu1⟩
          rcases eval_global_inv hvu1 with ⟨uvs1, ud1, huvs1, hulook1, _, hubody1⟩
          rw [hp.l_constant_uparams] at hulook1; injection hulook1 with hud1; subst hud1
          rcases evalList_1_inv huvs1 with ⟨uc1, rfl, huc1⟩
          cases eval_var_eq huc1 rfl
          have := eval_constant_uparams_inv hubody1; subst this
          cases hmu1 with
          | conMiss _ _ _ _ _ _ _ _ hmu1' =>
            cases hmu1' with
            | conHit _ _ _ _ _ _ _ _ _ _ hb =>
              rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; simp at hr
            | conMiss _ _ _ _ _ _ _ _ hmu1'' => exact absurd hmu1'' matchClause_nil_false
          | conHit _ _ _ _ _ _ u1args _ hequ1 hlenu1 hb5 =>
            rcases vargs_2_of_len2 hlenu1 with ⟨w, ws, rfl⟩
            subst hequ1
            -- 6. constant-uparams refl = Cons w2 ws2
            rcases eval_matchE_inv hb5 with ⟨vu2, hvu2, hmu2⟩
            rcases eval_global_inv hvu2 with ⟨uvs2, ud2, huvs2, hulook2, _, hubody2⟩
            rw [hp.l_constant_uparams] at hulook2; injection hulook2 with hud2; subst hud2
            rcases evalList_1_inv huvs2 with ⟨uc2, rfl, huc2⟩
            cases eval_var_eq huc2 rfl
            have := eval_constant_uparams_inv hubody2; subst this
            cases hmu2 with
            | conMiss _ _ _ _ _ _ _ _ hmu2' =>
              cases hmu2' with
              | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; simp at hr
              | conMiss _ _ _ _ _ _ _ _ hmu2'' => exact absurd hmu2'' matchClause_nil_false
            | conHit _ _ _ _ _ _ u2args _ hequ2 hlenu2 hb6 =>
              rcases vargs_2_of_len2 hlenu2 with ⟨w2, ws2, rfl⟩
              subst hequ2
              -- 7. Conjunction of 8 checks
              rcases eval_and_true_inv hb6 with ⟨c1, r1⟩
              rcases eval_and_true_inv r1 with ⟨c2, r2⟩
              rcases eval_and_true_inv r2 with ⟨c3, r3⟩
              rcases eval_and_true_inv r3 with ⟨c4, r4⟩
              rcases eval_and_true_inv r4 with ⟨c5, r5⟩
              rcases eval_and_true_inv r5 with ⟨c6, r6⟩
              rcases eval_and_true_inv r6 with ⟨c7, c8⟩
              -- c1: ws = Nil
              rcases eval_equal_true_inv c1 with ⟨a, b, ha, hb, hab⟩
              cases eval_var_eq ha rfl
              rcases eval_con_inv hb with ⟨vs, hvs, hb'⟩
              rw [evalList_nil_inv hvs] at hb'; injection hb' with hb''; subst hb''; subst hab
              -- c2: ws2 = Nil
              rcases eval_equal_true_inv c2 with ⟨a, b, ha, hb, hab⟩
              cases eval_var_eq ha rfl
              rcases eval_con_inv hb with ⟨vs, hvs, hb'⟩
              rw [evalList_nil_inv hvs] at hb'; injection hb' with hb''; subst hb''; subst hab
              -- c3: p = 2
              rcases eval_int_eq_true_inv c3 with ⟨a, b, ha, hb, hab⟩
              have hpa := eval_var_eq ha rfl
              have hpb := eval_int_inv hb; injection hpb with hpb'; injection hpb' with hb2
              subst hb2; subst hab; subst hpa
              -- c4: nidx = 1
              rcases eval_int_eq_true_inv c4 with ⟨a, b, ha, hb, hab⟩
              have hna := eval_var_eq ha rfl
              have hnb := eval_int_inv hb; injection hnb with hnb'; injection hnb' with hb1
              subst hb1; subst hab; subst hna
              -- c5: all = [Eq]
              rcases eval_equal_true_inv c5 with ⟨a, b, ha, hb, hab⟩
              cases eval_var_eq ha rfl
              rcases eval_con_inv hb with ⟨vs, hvs, hb'⟩
              rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
              rcases eval_con_inv hv1 with ⟨vs1, hvs1, hv1'⟩
              rcases evalList_2_inv hvs1 with ⟨an, cs, rfl, han, hcs⟩
              rcases eval_con_inv han with ⟨vsan, hvsan, han'⟩
              rw [evalList_nil_inv hvsan] at han'; injection han' with han''; subst han''
              have := eval_str_lit_2 hcs; subst this; injection hv1' with hv1''; subst hv1''
              rcases eval_con_inv hv2 with ⟨vs2, hvs2, hv2'⟩
              rw [evalList_nil_inv hvs2] at hv2'; injection hv2' with hv2''; subst hv2''
              injection hb' with hb''; subst hb''; subst hab
              -- c6: ctors = [Eq.refl]
              rcases eval_equal_true_inv c6 with ⟨a, b, ha, hb, hab⟩
              cases eval_var_eq ha rfl
              rcases eval_con_inv hb with ⟨vs, hvs, hb'⟩
              rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
              rcases eval_global_inv hv1 with ⟨nmvs, nmd, hnmvs, hnmlook, _, hnmbody⟩
              rw [hp.l_nm2] at hnmlook; injection hnmlook with hnmd; subst hnmd
              rcases evalList_2_inv hnmvs with ⟨ns1, ns2, rfl, hns1, hns2⟩
              have := eval_str_lit_2 hns1; subst this
              have := eval_str_lit_4 hns2; subst this
              have := eval_nm2_inv hnmbody; subst this
              rcases eval_con_inv hv2 with ⟨vs2, hvs2, hv2'⟩
              rw [evalList_nil_inv hvs2] at hv2'; injection hv2' with hv2''; subst hv2''
              injection hb' with hb''; subst hb''; subst hab
              -- c7: constant-type eq = eq-type (Param w)
              rcases eval_equal_true_inv c7 with ⟨a, b, ha, hb, hab⟩
              rcases eval_global_inv ha with ⟨tvs, td, htvs, htlook, _, htbody⟩
              rw [hp.l_constant_type] at htlook; injection htlook with htd; subst htd
              rcases evalList_1_inv htvs with ⟨tc, rfl, htc⟩
              cases eval_var_eq htc rfl
              have := eval_constant_type_inv htbody; subst this
              rcases eval_global_inv hb with ⟨evs, ed, hevs, helook, _, hebody⟩
              rw [hp.l_eq_type] at helook; injection helook with hed; subst hed
              rcases evalList_1_inv hevs with ⟨ew, rfl, hew⟩
              rcases eval_con_inv hew with ⟨pvs, hpvs, hew'⟩
              rcases evalList_1_inv hpvs with ⟨pw, rfl, hpw⟩
              cases eval_var_eq hpw rfl; injection hew' with hew''; subst hew''
              have := eval_eq_type_inv hebody; subst this; subst hab
              -- c8: constant-type refl = eq-refl-type (Param w2)
              rcases eval_equal_true_inv c8 with ⟨a, b, ha, hb, hab⟩
              rcases eval_global_inv ha with ⟨tvs, td, htvs, htlook, _, htbody⟩
              rw [hp.l_constant_type] at htlook; injection htlook with htd; subst htd
              rcases evalList_1_inv htvs with ⟨tc, rfl, htc⟩
              cases eval_var_eq htc rfl
              have := eval_constant_type_inv htbody; subst this
              rcases eval_global_inv hb with ⟨evs, ed, hevs, helook, _, hebody⟩
              rw [hp.l_eq_refl_type] at helook; injection helook with hed; subst hed
              rcases evalList_1_inv hevs with ⟨ew, rfl, hew⟩
              rcases eval_con_inv hew with ⟨pvs, hpvs, hew'⟩
              rcases evalList_1_inv hpvs with ⟨pw, rfl, hpw⟩
              cases eval_var_eq hpw rfl; injection hew' with hew''; subst hew''
              have := eval_eq_refl_type_inv hebody; subst this; subst hab
              exact ⟨eq_n, eq_v, eq_h, eq_hint, eq_ax, eq_ok, visRec, visRefl, vlvl, w,
                     refl_n, refl_v, refl_h, refl_hint, refl_ax, refl_ok,
                     vinduct, vcidx, vnp, vnf, w2, heql, hrefll⟩

private theorem eval_check_fresh_inv {p : Prog} (hp : QuotProg p)
    (t : MTree) (m : Val) (name : MName) {r : Val}
    (h : Eval p [("env", encodeEnv t m), ("name", encodeName name)]
      fn_check_fresh.body (Result.val r)) :
    t.lookup name = none := by
  unfold fn_check_fresh at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vl, hvl, hml⟩
  rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [hp.l_env_lookup] at hllook; injection hllook with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨le, ln, rfl, hle, hln⟩
  cases eval_var_eq hle rfl; cases eval_var_eq hln rfl
  have hlook := hp.envLookupSound t m name vl hlbody
  subst hlook
  cases htl : t.lookup name with
  | none => rfl
  | some c =>
    rw [htl] at hml; simp only [encodeOption] at hml
    have hml2 := matchClause_con_miss (by decide) hml
    have hb := matchClause_con_hit rfl hml2
    exact absurd hb eval_abort_val_false

/-! ### 10. Helper for inverting `(cond ((not cond_e) (abort ...)) (else rest))` -/

private theorem eval_guard_not_abort_inv {p : Prog} (hp : QuotProg p)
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
  rcases eval_not_inv_p hnbody with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hmn2 := matchClause_con_miss (by decide) hmn
    exact ⟨hvc, matchClause_con_hit rfl hmn2⟩
  · have hb := matchClause_con_hit rfl hmn
    exact absurd hb eval_abort_val_false

/-! ### 11. Top-level O-QUOT-1 theorems (exported for self-verification) -/

/-- **O-QUOT-1 (`quot-uparams-ok?`):** `quot-uparams-ok?` returns `(True)` iff `us`
    has the exact required universe parameter count (1 for `QType`/`QCtor`/`QInd`,
    2 for `QLift`), every element is an ENC-1 name, and the names are distinct. -/
theorem O_QUOT_1_quot_uparams_ok_iff (us : Val) (q : MQuotKind) :
    Eval prog [("us", us), ("q", encodeQuotKind q)]
      fn_quot_uparams_ok_p.body (Result.val (Val.con "True" [])) ↔
    QuotUParamsOk us q :=
  ⟨eval_quot_uparams_ok_sound quotProg_KCSlice us q,
   eval_quot_uparams_ok_complete quotProg_KCSlice us q⟩

/-- **O-QUOT-1 (`eq-shape-ok?`):** `eq-shape-ok?` returns `(True)` only when
    `Eq` and `Eq.refl` are declared in `env` with their exact canonical
    `InductiveK` / `CtorK` shapes, universe parameters, and de Bruijn types. -/
theorem O_QUOT_1_eq_shape_ok_sound (t : MTree) (m : Val)
    (h : Eval prog [("env", encodeEnv t m)]
      fn_eq_shape_ok_p.body (Result.val (Val.con "True" []))) :
    EqShapeOk t :=
  eval_eq_shape_ok_sound quotProg_KCSlice t m h

/-- **O-QUOT-1 (`quot-prereqs-ok?`, Q-INIT / R-QUOT-1):** `quot-prereqs-ok?`
    returns `(True)` only when all prerequisite quotient constants have genuine
    `(QuotK _)` provenance in `env`. -/
theorem O_QUOT_1_quot_prereqs_ok_sound (t : MTree) (m : Val) (q : MQuotKind)
    (h : Eval prog [("env", encodeEnv t m), ("q", encodeQuotKind q)]
      fn_quot_prereqs_ok_p.body (Result.val (Val.con "True" []))) :
    QuotPrereqsOk t q :=
  eval_quot_prereqs_ok_sound quotProg_KCSlice t m q h

/-- **O-QUOT-1 (`quot-type`, SPEC §7.6):** `quot-type` returns the exact canonical
    Lean 4 de Bruijn type for each of `QType`, `QCtor`, `QLift`, and `QInd`. -/
theorem O_QUOT_1_quot_type_exact (u v r : Val) :
    (Eval prog [("q", encodeQuotKind .qType), ("us", encodeValList [u])]
      fn_quot_type.body (Result.val r) → r = quotTypeQType u) ∧
    (Eval prog [("q", encodeQuotKind .qCtor), ("us", encodeValList [u])]
      fn_quot_type.body (Result.val r) → r = quotTypeQCtor u) ∧
    (Eval prog [("q", encodeQuotKind .qLift), ("us", encodeValList [u, v])]
      fn_quot_type.body (Result.val r) → r = quotTypeQLift u v) ∧
    (Eval prog [("q", encodeQuotKind .qInd), ("us", encodeValList [u])]
      fn_quot_type.body (Result.val r) → r = quotTypeQInd u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rcases eval_quot_type_inv quotProg_KCSlice .qType (encodeValList [u]) h with ⟨u', _, heq, hr⟩
    simp only [encodeValList] at heq; injection heq with _ hargs; injection hargs with hu _
    subst hu; exact hr
  · intro h
    rcases eval_quot_type_inv quotProg_KCSlice .qCtor (encodeValList [u]) h with ⟨u', _, heq, hr⟩
    simp only [encodeValList] at heq; injection heq with _ hargs; injection hargs with hu _
    subst hu; exact hr
  · intro h
    rcases eval_quot_type_inv quotProg_KCSlice .qLift (encodeValList [u, v]) h with ⟨u', v', _, heq, hr⟩
    simp only [encodeValList] at heq
    injection heq with _ hargs; injection hargs with hu hrest
    injection hrest with hrest'; injection hrest' with _ hargs2; injection hargs2 with hv _
    subst hu; subst hv; exact hr
  · intro h
    rcases eval_quot_type_inv quotProg_KCSlice .qInd (encodeValList [u]) h with ⟨u', _, heq, hr⟩
    simp only [encodeValList] at heq; injection heq with _ hargs; injection hargs with hu _
    subst hu; exact hr

/-- **O-QUOT-1 (`check-quot`, D-FRESH & Q-INIT):** For any kernel program `p`
    extending `KCSlice` (satisfying `QuotProg p` and the `O-ENV-1` `env-insert`
    contract), if `check-quot` returns `(Ok env')` on an ENC-5 environment `t`:
    1. `t.lookup name = none` (D-FRESH);
    2. `name = quotName q` (fixed name of the kind);
    3. `QuotUParamsOk us q` (exact universe parameter count, ENC-1 names, distinct);
    4. `EqShapeOk t` (`Eq` and `Eq.refl` present with canonical shapes);
    5. `QuotPrereqsOk t q` (genuine `(QuotK _)` provenance for prerequisites);
    6. `HasCanonicalQuotType q us ty` (`ty` is the exact canonical quotient type);
    7. `ensure-sort s (infer s type)` succeeded (well-typedness in `Sort`);
    8. `env' = encodeEnv t' m` preserves ENC-5 (`t'.AVL`), binds `name` to
       `(Constant name (QuotK q) us ty (None) 0 (NoHint) ax (False))`, and
       leaves all other keys unchanged. -/
theorem O_QUOT_1_check_quot_sound {p : Prog} (hp : QuotProg p)
    (hins_look : lookupProg p "env-insert" = some fn_env_insert)
    (hins_sound : ∀ (t : MTree) (m c env' : Val) (name : MName),
      t.AVL → t.lookup name = none →
      Eval p [("env", encodeEnv t m), ("name", encodeName name), ("c", c)]
        fn_env_insert.body (Result.val env') →
      ∃ t' : MTree,
        env' = encodeEnv t' m ∧ t'.AVL ∧ t'.lookup name = some c ∧
        (∀ other, other ≠ name → t'.lookup other = t.lookup other))
    (t : MTree) (m us ty env' : Val) (name : MName) (q : MQuotKind)
    (havl : t.AVL)
    (h : Eval p
      [("env", encodeEnv t m), ("name", encodeName name),
       ("us", us), ("type", ty), ("q", encodeQuotKind q)]
      fn_check_quot.body (Result.val (Val.con "Ok" [env']))) :
    t.lookup name = none ∧
    name = quotName q ∧
    QuotUParamsOk us q ∧
    EqShapeOk t ∧
    QuotPrereqsOk t q ∧
    HasCanonicalQuotType q us ty ∧
    (∃ (ectx u_sort : Val),
      Eval p [("s", Val.con "Scope" [encodeEnv t m, us, ectx]),
              ("fresh", Val.con "True" []),
              ("env", encodeEnv t m), ("name", encodeName name),
              ("us", us), ("type", ty), ("q", encodeQuotKind q)]
        (Expr.global "ensure-sort" [Expr.var "s", Expr.global "infer" [Expr.var "s", Expr.var "type"]])
        (Result.val u_sort)) ∧
    (∃ (t' : MTree) (ax : Val),
      env' = encodeEnv t' m ∧
      t'.AVL ∧
      t'.lookup name = some (Val.con "Constant"
        [encodeName name, Val.con "QuotK" [encodeQuotKind q], us, ty,
         Val.con "None" [], Val.int 0, Val.con "NoHint" [], ax, Val.con "False" []]) ∧
      (∀ other, other ≠ name → t'.lookup other = t.lookup other)) := by
  unfold fn_check_quot at h; dsimp only at h
  -- 1. let fresh = check-fresh env name
  rcases eval_letE_inv h with ⟨vfresh, hvfresh, hlet2⟩
  rcases eval_global_inv hvfresh with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
  rw [hp.l_check_fresh] at hflook; injection hflook with hfd; subst hfd
  rcases evalList_2_inv hfvs with ⟨fe, fn, rfl, hfe, hfn⟩
  cases eval_var_eq hfe rfl; cases eval_var_eq hfn rfl
  have hfresh : t.lookup name = none := eval_check_fresh_inv hp t m name hfbody
  -- Also note vfresh = True from check-fresh
  have hvfresh_eq : vfresh = Val.con "True" [] := by
    unfold fn_check_fresh at hfbody; dsimp only at hfbody
    rcases eval_matchE_inv hfbody with ⟨vl, hvl, hml⟩
    rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_env_lookup] at hllook; injection hllook with hld; subst hld
    rcases evalList_2_inv hlvs with ⟨le, ln, rfl, hle, hln⟩
    cases eval_var_eq hle rfl; cases eval_var_eq hln rfl
    have hlook := hp.envLookupSound t m name vl hlbody
    rw [hfresh] at hlook; subst hlook
    have hb := matchClause_con_hit rfl hml
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
  subst hvfresh_eq
  -- 2. let s = Scope env us (empty-context)
  rcases eval_letE_inv hlet2 with ⟨vs_scope, hvs_scope, hcond1⟩
  rcases eval_con_inv hvs_scope with ⟨svs, hsvs, hs_eq⟩
  rcases evalList_3_inv hsvs with ⟨se, sus, sectx, rfl, hse, hsus, _⟩
  cases eval_var_eq hse rfl; cases eval_var_eq hsus rfl
  injection hs_eq with hs_eq'; subst hs_eq'
  -- 3. Guard 1: equal name (quot-name q)
  rcases eval_guard_not_abort_inv hp hcond1 with ⟨hg1, hcond2⟩
  rcases eval_equal_true_inv hg1 with ⟨n1, n2, hn1, hn2, hneq⟩
  cases eval_var_eq hn1 rfl
  rcases eval_global_inv hn2 with ⟨qvs, qd, hqvs, hqlook, _, hqbody⟩
  rw [hp.l_quot_name] at hqlook; injection hqlook with hqd; subst hqd
  rcases evalList_1_inv hqvs with ⟨vq, rfl, hvq⟩
  cases eval_var_eq hvq rfl
  have hqn := eval_quot_name_inv hp q hqbody
  subst hqn
  have hname : name = quotName q := encodeName_injective hneq
  -- 4. Guard 2: quot-uparams-ok? us q
  rcases eval_guard_not_abort_inv hp hcond2 with ⟨hg2, hcond3⟩
  rcases eval_global_inv hg2 with ⟨uvs, ud, huvs, hulook, _, hubody⟩
  rw [hp.l_quot_uparams_ok] at hulook; injection hulook with hud; subst hud
  rcases evalList_2_inv huvs with ⟨uu, uq, rfl, huu, huq⟩
  cases eval_var_eq huu rfl; cases eval_var_eq huq rfl
  have huparams : QuotUParamsOk us q := eval_quot_uparams_ok_sound hp us q hubody
  -- 5. Guard 3: eq-shape-ok? env
  rcases eval_guard_not_abort_inv hp hcond3 with ⟨hg3, hcond4⟩
  rcases eval_global_inv hg3 with ⟨evs, ed, hevs, helook, _, hebody⟩
  rw [hp.l_eq_shape_ok] at helook; injection helook with hed; subst hed
  rcases evalList_1_inv hevs with ⟨ee, rfl, hee⟩
  cases eval_var_eq hee rfl
  have heqshape : EqShapeOk t := eval_eq_shape_ok_sound hp t m hebody
  -- 6. Guard 4: quot-prereqs-ok? env q
  rcases eval_guard_not_abort_inv hp hcond4 with ⟨hg4, hcond5⟩
  rcases eval_global_inv hg4 with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
  rw [hp.l_quot_prereqs_ok] at hplook; injection hplook with hpd; subst hpd
  rcases evalList_2_inv hpvs with ⟨pe, pq, rfl, hpe, hpq⟩
  cases eval_var_eq hpe rfl; cases eval_var_eq hpq rfl
  have hprereqs : QuotPrereqsOk t q := eval_quot_prereqs_ok_sound hp t m q hpbody
  -- 7. Guard 5: equal type (quot-type-for q us (eq-v32? env))
  rcases eval_guard_not_abort_inv hp hcond5 with ⟨hg5, helse⟩
  rcases eval_equal_true_inv hg5 with ⟨t1, t2, ht1, ht2, hteq⟩
  cases eval_var_eq ht1 rfl
  rcases eval_global_inv ht2 with ⟨tvs, td, htvs, htlook, _, htbody⟩
  rw [hp.l_quot_type_for] at htlook; injection htlook with htd; subst htd
  rcases evalList_3_inv htvs with ⟨tv32, tq, tus, rfl, _, htq, htus⟩
  cases eval_var_eq htq rfl; cases eval_var_eq htus rfl
  have hcanty : HasCanonicalQuotType q us ty := by
    have hqt := eval_quot_type_for_inv hp tv32 q us htbody
    cases q with
    | qType =>
      rcases huparams with ⟨u, rfl, _⟩
      rcases hqt with ⟨u', _, heq, ⟨_, hr⟩ | ⟨_, hr⟩⟩
      · simp only [encodeValList] at heq; injection heq with _ hargs; injection hargs with hu _
        subst hu; exact ⟨u, rfl, Or.inl (hteq.trans hr)⟩
      · simp only [encodeValList] at heq; injection heq with _ hargs; injection hargs with hu _
        subst hu; exact ⟨u, rfl, Or.inr (hteq.trans hr)⟩
    | qCtor =>
      rcases huparams with ⟨u, rfl, _⟩
      rcases hqt with ⟨u', _, heq, hr⟩
      simp only [encodeValList] at heq; injection heq with _ hargs; injection hargs with hu _
      subst hu; exact ⟨u, rfl, hteq.trans hr⟩
    | qLift =>
      rcases huparams with ⟨u, v, rfl, _, _, _⟩
      rcases hqt with ⟨u', v', _, heq, hr⟩
      simp only [encodeValList] at heq
      injection heq with _ hargs; injection hargs with hu hrest
      injection hrest with hrest'; injection hrest' with _ hargs2; injection hargs2 with hv _
      subst hu; subst hv; exact ⟨u, v, rfl, hteq.trans hr⟩
    | qInd =>
      rcases huparams with ⟨u, rfl, _⟩
      rcases hqt with ⟨u', _, heq, hr⟩
      simp only [encodeValList] at heq; injection heq with _ hargs; injection hargs with hu _
      subst hu; exact ⟨u, rfl, hteq.trans hr⟩
  -- 8. let u = ensure-sort s (infer s type) in Ok (env-insert ...)
  rcases eval_letE_inv helse with ⟨vu_sort, hvu_sort, hok⟩
  rcases eval_con_inv hok with ⟨okvs, hokvs, hok_eq⟩
  rcases evalList_1_inv hokvs with ⟨v_env', rfl, hv_env'⟩
  injection hok_eq with hok_eq'; injection hok_eq' with _ hok_eq''; injection hok_eq'' with h_env'_eq
  subst h_env'_eq
  rcases eval_global_inv hv_env' with ⟨ivs, id, hivs, hilook, _, hibody⟩
  rw [hins_look] at hilook; injection hilook with hid; subst hid
  rcases evalList_3_inv hivs with ⟨ie, iname, ic, rfl, hie, hiname, hic⟩
  cases eval_var_eq hie rfl; cases eval_var_eq hiname rfl
  rcases eval_con_inv hic with ⟨cvs, hcvs, hic_eq⟩
  rcases evalList_9_inv hcvs with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, rfl,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩
  cases eval_var_eq hc1 rfl
  rcases eval_con_inv hc2 with ⟨qvs2, hqvs2, hc2'⟩
  rcases evalList_1_inv hqvs2 with ⟨cq, rfl, hcq⟩
  cases eval_var_eq hcq rfl; injection hc2' with hc2''; subst hc2''
  cases eval_var_eq hc3 rfl
  cases eval_var_eq hc4 rfl
  rcases eval_con_inv hc5 with ⟨nvs5, hnvs5, hc5'⟩
  rw [evalList_nil_inv hnvs5] at hc5'; injection hc5' with hc5''; subst hc5''
  have := eval_int_inv hc6; injection this with hc6'; subst hc6'
  rcases eval_con_inv hc7 with ⟨nvs7, hnvs7, hc7'⟩
  rw [evalList_nil_inv hnvs7] at hc7'; injection hc7' with hc7''; subst hc7''
  rcases eval_con_inv hc9 with ⟨nvs9, hnvs9, hc9'⟩
  rw [evalList_nil_inv hnvs9] at hc9'; injection hc9' with hc9''; subst hc9''
  injection hic_eq with hic_eq'; subst hic_eq'
  rcases hins_sound t m _ env' name havl hfresh hibody with ⟨t', ht'eq, ht'avl, ht'look, ht'other⟩
  exact ⟨hfresh, hname, huparams, heqshape, hprereqs, hcanty,
         ⟨sectx, vu_sort, hvu_sort⟩,
         ⟨t', c8, ht'eq, ht'avl, ht'look, ht'other⟩⟩

end Lean4Lisp.Proofs.O_QUOT_1
