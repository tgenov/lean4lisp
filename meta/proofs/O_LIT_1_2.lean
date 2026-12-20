-- meta/proofs/O_LIT_1_2.lean -- Mechanised Lean 4 proofs of obligations O-LIT-1
-- and O-LIT-2 directly over the auto-exported KC AST of kernel/literal.kc
-- (KCLitSlice).
--
-- Proves (sorry-free, checked against Lean4Lisp.Kernel.prog):
--   O-LIT-1 (literals are abbreviations; SPEC §4.8, §6.1, §9.5):
--     1. O_LIT_1_nat_shape_sound:
--          nat-shape? returns (True) only when Nat : Sort 1 is an InductiveK
--          (0 params, 0 indices, alone in its block) with exact constructors
--          Nat.zero : Nat and Nat.succ : Nat → Nat (all with 0 uparams).
--     2. O_LIT_1_bool_shape_sound:
--          bool-shape? returns (True) only when Bool : Sort 1 is an InductiveK
--          with exact constructors Bool.false : Bool and Bool.true : Bool.
--     3. O_LIT_1_str_shape_sound:
--          str-shape? returns (True) only when NAT-SHAPE holds and Char,
--          Char.ofNat, String.ofList, List.nil.{u}, and List.cons.{u} have
--          their exact canonical signatures.
--     4. O_LIT_1_nat_lit_expand_sound:
--          nat-lit-expand env n returns (Some e) only when NAT-SHAPE holds and
--          e is Nat.zero (for n = 0) or Nat.succ (NatLit (n - 1)) (for n > 0),
--          preserving closedness and exact 1-step mathematical denotation.
--     5. O_LIT_1_str_lit_expand_sound:
--          str-lit-expand env cs returns (Some e) only when STR-SHAPE holds and
--          e = String.ofList (List.cons.{0} Char (Char.ofNat (NatLit cᵢ)) ...),
--          preserving closedness and exact mathematical denotation.
--     6. O_LIT_1_expr_dependencies_sound:
--          literal-kinds classifies Nat/Str literals exactly, literal-constants
--          lists all expansion constants, expr-dependencies unions them with
--          constants-of, and allowed-assumptions records every extension ID of
--          (NatAssume xs) while leaving NatOff / NatValidated unchanged.
--   O-LIT-2 (validated & accelerated Nat operations; SPEC §5.3, §7.3, §9.5):
--     7. O_LIT_2_natop_compute_sound:
--          for all 14 NatOp constructors and all a, b : Nat, natop-compute
--          agrees exactly with Lean's mathematical Nat operations (+, -, *, /,
--          %, gcd, ==, <=, &&&, |||, ^^^, a * 2^b, a / 2^b, ^), including
--          KC's bit-length, nat-pow, nat-gcd, and divide-and-conquer bitwise.
--     8. O_LIT_2_natop_valid_sound:
--          natop-valid? returns (True) only when the constant is one of the 14
--          operations, checked in env0 with mode (NatOff) (F3), with NAT-SHAPE
--          (and BOOL-SHAPE for beq/ble), exact DefK type, validated
--          prerequisites, and satisfied defining equations.
--     9. O_LIT_2_natop_step_sound:
--          natop-step returns (Some r) only when args = [e0, e1], ls = [],
--          NAT-SHAPE (and BOOL-SHAPE) and exact DefK type hold, both arguments
--          reduce via whnf-nat-value to Nat literals a, b, r equals the exact
--          mathematical result natopExpected op a b, and either the constant is
--          validated or the mode is (NatAssume xs) with (Ext c) ∈ xs (A-EXT).

import KCLitSlice

namespace Lean4Lisp.Proofs.O_LIT_1_2

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.LitSlice

/-! ### 1. Program lookup lemmas (by reflection on `Lean4Lisp.Kernel.prog`) -/

section Lookups
set_option maxRecDepth 4096

theorem lookup_not : lookupProg prog "not" = some fn_not := rfl
theorem lookup_length : lookupProg prog "length" = some fn_length := rfl
theorem lookup_nth : lookupProg prog "nth" = some fn_nth := rfl
theorem lookup_member_p : lookupProg prog "member?" = some fn_member_p := rfl
theorem lookup_all_p : lookupProg prog "all?" = some fn_all_p := rfl
theorem lookup_append : lookupProg prog "append" = some fn_append := rfl
theorem lookup_int_lt_eq : lookupProg prog "int<=" = some fn_int_lt_eq := rfl
theorem lookup_int_max : lookupProg prog "int-max" = some fn_int_max := rfl
theorem lookup_nm2 : lookupProg prog "nm2" = some fn_nm2 := rfl
theorem lookup_env_lookup : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
theorem lookup_env_mode : lookupProg prog "env-mode" = some fn_env_mode := rfl
theorem lookup_env_with_mode : lookupProg prog "env-with-mode" = some fn_env_with_mode := rfl
theorem lookup_env_insert : lookupProg prog "env-insert" = some fn_env_insert := rfl
theorem lookup_lookup_kind : lookupProg prog "lookup-kind" = some fn_lookup_kind := rfl
theorem lookup_constant_name : lookupProg prog "constant-name" = some fn_constant_name := rfl
theorem lookup_constant_kind : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
theorem lookup_constant_uparams : lookupProg prog "constant-uparams" = some fn_constant_uparams := rfl
theorem lookup_constant_type : lookupProg prog "constant-type" = some fn_constant_type := rfl
theorem lookup_constant_validated_p : lookupProg prog "constant-validated?" = some fn_constant_validated_p := rfl
theorem lookup_definition_p : lookupProg prog "definition?" = some fn_definition_p := rfl
theorem lookup_scope_env : lookupProg prog "scope-env" = some fn_scope_env := rfl
theorem lookup_empty_context : lookupProg prog "empty-context" = some fn_empty_context := rfl
theorem lookup_push_locals : lookupProg prog "push-locals" = some fn_push_locals := rfl
theorem lookup_nat_name : lookupProg prog "nat-name" = some fn_nat_name := rfl
theorem lookup_nat_type : lookupProg prog "nat-type" = some fn_nat_type := rfl
theorem lookup_nat_zero : lookupProg prog "nat-zero" = some fn_nat_zero := rfl
theorem lookup_nat_succ : lookupProg prog "nat-succ" = some fn_nat_succ := rfl
theorem lookup_bool_value : lookupProg prog "bool-value" = some fn_bool_value := rfl
theorem lookup_type_1 : lookupProg prog "type-1" = some fn_type_1 := rfl
theorem lookup_list_of : lookupProg prog "list-of" = some fn_list_of := rfl
theorem lookup_typed_constant_p : lookupProg prog "typed-constant?" = some fn_typed_constant_p := rfl
theorem lookup_enumeration_shape_p : lookupProg prog "enumeration-shape?" = some fn_enumeration_shape_p := rfl
theorem lookup_ctor_shapes_p : lookupProg prog "ctor-shapes?" = some fn_ctor_shapes_p := rfl
theorem lookup_nat_shape_p : lookupProg prog "nat-shape?" = some fn_nat_shape_p := rfl
theorem lookup_bool_shape_p : lookupProg prog "bool-shape?" = some fn_bool_shape_p := rfl
theorem lookup_str_shape_p : lookupProg prog "str-shape?" = some fn_str_shape_p := rfl
theorem lookup_list_ctor_shape_p : lookupProg prog "list-ctor-shape?" = some fn_list_ctor_shape_p := rfl
theorem lookup_nat_lit_expand : lookupProg prog "nat-lit-expand" = some fn_nat_lit_expand := rfl
theorem lookup_str_lit_expand : lookupProg prog "str-lit-expand" = some fn_str_lit_expand := rfl
theorem lookup_char_list : lookupProg prog "char-list" = some fn_char_list := rfl
theorem lookup_expr_dependencies : lookupProg prog "expr-dependencies" = some fn_expr_dependencies := rfl
theorem lookup_literal_constants : lookupProg prog "literal-constants" = some fn_literal_constants := rfl
theorem lookup_names_sorted : lookupProg prog "names-sorted" = some fn_names_sorted := rfl
theorem lookup_literal_kinds : lookupProg prog "literal-kinds" = some fn_literal_kinds := rfl
theorem lookup_allowed_assumptions : lookupProg prog "allowed-assumptions" = some fn_allowed_assumptions := rfl
theorem lookup_insert_all : lookupProg prog "insert-all" = some fn_insert_all := rfl
theorem lookup_natop_of : lookupProg prog "natop-of" = some fn_natop_of := rfl
theorem lookup_natop_lookup : lookupProg prog "natop-lookup" = some fn_natop_lookup := rfl
theorem lookup_natop_bool_p : lookupProg prog "natop-bool?" = some fn_natop_bool_p := rfl
theorem lookup_natop_type : lookupProg prog "natop-type" = some fn_natop_type := rfl
theorem lookup_natop_compute : lookupProg prog "natop-compute" = some fn_natop_compute := rfl
theorem lookup_bit_length : lookupProg prog "bit-length" = some fn_bit_length := rfl
theorem lookup_square_powers : lookupProg prog "square-powers" = some fn_square_powers := rfl
theorem lookup_bit_length_down : lookupProg prog "bit-length-down" = some fn_bit_length_down := rfl
theorem lookup_nat_pow : lookupProg prog "nat-pow" = some fn_nat_pow := rfl
theorem lookup_nat_gcd : lookupProg prog "nat-gcd" = some fn_nat_gcd := rfl
theorem lookup_bitwise : lookupProg prog "bitwise" = some fn_bitwise := rfl
theorem lookup_bitwise_split : lookupProg prog "bitwise-split" = some fn_bitwise_split := rfl
theorem lookup_bit_op : lookupProg prog "bit-op" = some fn_bit_op := rfl
theorem lookup_natop_valid_p : lookupProg prog "natop-valid?" = some fn_natop_valid_p := rfl
theorem lookup_natop_step : lookupProg prog "natop-step" = some fn_natop_step := rfl
theorem lookup_natop_needs : lookupProg prog "natop-needs" = some fn_natop_needs := rfl
theorem lookup_bitwise_needs : lookupProg prog "bitwise-needs" = some fn_bitwise_needs := rfl
theorem lookup_validated_ops_p : lookupProg prog "validated-ops?" = some fn_validated_ops_p := rfl
theorem lookup_natop_equations_hold_p : lookupProg prog "natop-equations-hold?" = some fn_natop_equations_hold_p := rfl

end Lookups

/-! ### 2. Big-step `Eval` / `MatchClause` inversion helpers & determinism -/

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

private theorem eval_lam_inv {p : Prog} {env : Env} {params : List String} {body : Expr} {r : Result}
    (h : Eval p env (Expr.lam params body) r) :
    r = Result.val (Val.closure params body env) := by
  cases h; rfl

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

private theorem eval_call_inv {p : Prog} {env : Env} {fn : Expr} {args : List Expr} {r : Result}
    (h : Eval p env (Expr.call fn args) r) :
    ∃ params body cenv vs,
      Eval p env fn (Result.val (Val.closure params body cenv)) ∧
      EvalList p env args vs ∧ params.length = vs.length ∧
      Eval p (List.zip params vs ++ cenv) body r := by
  cases h with
  | call _ _ _ params body cenv vs _ hfn hvs hlen hb =>
    exact ⟨params, body, cenv, vs, hfn, hvs, hlen, hb⟩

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

private theorem vargs_3_of_len3 {x y z : String} {vargs : List Val}
    (h : ([x, y, z] : List String).length = vargs.length) :
    ∃ v1 v2 v3, vargs = [v1, v2, v3] := by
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
        | nil => exact ⟨v1, v2, v3, rfl⟩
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

/-- Determinism of KC big-step `Eval` for any `p : Prog`. -/
theorem eval_det {p : Prog} {env : Env} {e : Expr} {r1 r2 : Result}
    (h1 : Eval p env e r1) (h2 : Eval p env e r2) : r1 = r2 :=
  @Eval.rec p
    (fun env e r1 _ => ∀ r2, Eval p env e r2 → r1 = r2)
    (fun env es vs1 _ => ∀ vs2, EvalList p env es vs2 → vs1 = vs2)
    (fun env v cs r1 _ => ∀ r2, MatchClause p env v cs r2 → r1 = r2)
    (fun _ _ _ h2 => by cases h2; rfl)
    (fun _ _ _ hl1 _ h2 => by cases h2 with | var _ _ _ hl2 => rw [hl1] at hl2; injection hl2 with hv; rw [hv])
    (fun _ _ _ _ _ ihvs _ h2 => by cases h2 with | con _ _ _ _ hvs2 => rw [ihvs _ hvs2])
    (fun _ _ _ _ h2 => by cases h2; rfl)
    (fun _ _ _ _ _ _ hp1 ihvs _ h2 => by
      cases h2 with | prim _ _ _ _ _ hvs2 hp2 => rw [ihvs _ hvs2] at hp1; rw [← hp1, ← hp2])
    (fun _ _ _ _ _ _ _ hlook1 _ _ ihvs ihb _ h2 => by
      cases h2 with
      | global _ _ _ _ _ _ hvs2 hlook2 _ hb2 =>
        have hvs := ihvs _ hvs2; subst hvs
        rw [hlook1] at hlook2; injection hlook2 with hd; subst hd
        exact ihb _ hb2)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ihfn ihvs ihb _ h2 => by
      cases h2 with
      | call _ _ _ _ _ _ _ _ hfn2 hvs2 _ hb2 =>
        have hfn := ihfn _ hfn2
        injection hfn with hcl; injection hcl with hp hbo hc; subst hp; subst hbo; subst hc
        have hvs := ihvs _ hvs2; subst hvs
        exact ihb _ hb2)
    (fun _ _ _ _ _ _ _ _ iha ihb _ h2 => by
      cases h2 with
      | letE _ _ _ _ _ _ ha2 hb2 =>
        have ha := iha _ ha2; injection ha with hv; subst hv
        exact ihb _ hb2)
    (fun _ _ _ _ _ _ _ iht ihp _ h2 => by
      cases h2 with
      | abort _ _ _ _ _ ht2 hp2 =>
        have ht := iht _ ht2; injection ht with htv
        have hp := ihp _ hp2; injection hp with hpv
        rw [htv, hpv])
    (fun _ _ _ _ _ _ _ ihs ihm _ h2 => by
      cases h2 with
      | matchE _ _ _ _ _ hs2 hm2 =>
        have hs := ihs _ hs2; injection hs with hv; subst hv
        exact ihm _ hm2)
    (fun _ _ h2 => by cases h2; rfl)
    (fun _ _ _ _ _ _ _ ihe ihr _ h2 => by
      cases h2 with
      | cons _ _ _ _ _ he2 hr2 =>
        have he := ihe _ he2; injection he with hv
        rw [hv, ihr _ hr2])
    (fun _ _ _ _ _ _ ihb _ h2 => by
      cases h2 with | default _ _ _ _ _ hb2 => exact ihb _ hb2)
    (fun _ _ _ _ _ _ _ _ heq1 hlen1 _ ihb _ h2 => by
      cases h2 with
      | conHit _ _ _ _ _ _ _ _ heq2 _ hb2 =>
        rw [heq1] at heq2; injection heq2 with _ hva; subst hva
        exact ihb _ hb2
      | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd hlen1 (hmiss _ heq1))
    (fun _ _ _ _ _ _ _ hmiss1 _ ihr _ h2 => by
      cases h2 with
      | conHit _ _ _ _ _ _ _ _ heq2 hlen2 _ => exact absurd hlen2 (hmiss1 _ heq2)
      | conMiss _ _ _ _ _ _ _ _ hr2 => exact ihr _ hr2)
    env e r1 h1 r2 h2

-- Structural equality soundness for `valEq`.
mutual
  theorem valEq_eq_some_true : ∀ (a b : Val), valEq a b = some true → a = b
    | Val.int x, Val.int y, h => by
        simp only [valEq, Option.some.injEq] at h
        rw [eq_of_beq h]
    | Val.con t1 a1, Val.con t2 a2, h => by
        simp only [valEq] at h
        split at h
        · simp at h
        · rename_i hne
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hne
          have ht : t1 = t2 := Decidable.of_not_not hne.1
          rw [ht, valListEq_eq_some_true a1 a2 h]
    | Val.closure _ _ _, _, h => by simp [valEq] at h
    | Val.int _, Val.closure _ _ _, h => by simp [valEq] at h
    | Val.con _ _, Val.closure _ _ _, h => by simp [valEq] at h
    | Val.int _, Val.con _ _, h => by simp [valEq] at h
    | Val.con _ _, Val.int _, h => by simp [valEq] at h

  theorem valListEq_eq_some_true : ∀ (a b : List Val), valListEq a b = some true → a = b
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
        simp only [valListEq] at h
        cases hx : valEq x y with
        | none => rw [hx] at h; simp at h
        | some b =>
          rw [hx] at h
          cases b with
          | false => simp at h
          | true => rw [valEq_eq_some_true x y hx, valListEq_eq_some_true xs ys h]
    | [], _ :: _, h => by simp [valListEq] at h
    | _ :: _, [], h => by simp [valListEq] at h
end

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

private theorem eval_or_true_inv {p : Prog} {env : Env} {e1 e2 : Expr}
    (h : Eval p env
      (Expr.matchE e1 [Clause.con "True" [] (Expr.con "True" []), Clause.con "False" [] e2])
      (Result.val (Val.con "True" []))) :
    Eval p env e1 (Result.val (Val.con "True" [])) ∨
    (Eval p env e1 (Result.val (Val.con "False" [])) ∧ Eval p env e2 (Result.val (Val.con "True" []))) := by
  rcases eval_matchE_inv h with ⟨v1, hv1, hm1⟩
  cases hm1 with
  | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
    rw [vargs_nil_of_len0 hlen] at heq; subst heq
    exact Or.inl hv1
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact Or.inr ⟨hv1, hb⟩
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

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

private theorem eval_prim_bin_int {p : Prog} {env : Env} {op : String} {e1 e2 : Expr} {r : Val}
    (h : Eval p env (Expr.prim op [e1, e2]) (Result.val r)) :
    ∃ v1 v2, Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧
      evalPrim op [v1, v2] = Result.val r := by
  rcases eval_prim_inv h with ⟨vs, hvs, hp⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  exact ⟨v1, v2, h1, h2, hp⟩

/-! ### 3. Mathematical domain, canonical values, and `LitProg` interface -/

def encodeIntList : List Int → Val
  | [] => Val.con "Nil" []
  | x :: xs => Val.con "Cons" [Val.int x, encodeIntList xs]

def encodeValList : List Val → Val
  | [] => Val.con "Nil" []
  | x :: xs => Val.con "Cons" [x, encodeValList xs]

def mkStrName (cs : List Int) : Val :=
  Val.con "Str" [Val.con "Anon" [], encodeIntList cs]

def mkNm2 (a b : List Int) : Val :=
  Val.con "Str" [Val.con "Str" [Val.con "Anon" [], encodeIntList a], encodeIntList b]

def csNat        : List Int := [78, 97, 116]
def csZero       : List Int := [122, 101, 114, 111]
def csSucc       : List Int := [115, 117, 99, 99]
def csBool       : List Int := [66, 111, 111, 108]
def csFalse      : List Int := [102, 97, 108, 115, 101]
def csTrue       : List Int := [116, 114, 117, 101]
def csChar       : List Int := [67, 104, 97, 114]
def csOfNat      : List Int := [111, 102, 78, 97, 116]
def csString     : List Int := [83, 116, 114, 105, 110, 103]
def csOfList     : List Int := [111, 102, 76, 105, 115, 116]
def csList       : List Int := [76, 105, 115, 116]
def csNil        : List Int := [110, 105, 108]
def csCons       : List Int := [99, 111, 110, 115]
def csPred       : List Int := [112, 114, 101, 100]
def csAdd        : List Int := [97, 100, 100]
def csSub        : List Int := [115, 117, 98]
def csMul        : List Int := [109, 117, 108]
def csDiv        : List Int := [100, 105, 118]
def csMod        : List Int := [109, 111, 100]
def csGcd        : List Int := [103, 99, 100]
def csBeq        : List Int := [98, 101, 113]
def csBle        : List Int := [98, 108, 101]
def csLand       : List Int := [108, 97, 110, 100]
def csLor        : List Int := [108, 111, 114]
def csXor        : List Int := [120, 111, 114]
def csShiftLeft  : List Int := [115, 104, 105, 102, 116, 76, 101, 102, 116]
def csShiftRight : List Int := [115, 104, 105, 102, 116, 82, 105, 103, 104, 116]
def csPow        : List Int := [112, 111, 119]

def nameNat          : Val := mkStrName csNat
def nameNatZero      : Val := mkNm2 csNat csZero
def nameNatSucc      : Val := mkNm2 csNat csSucc
def nameBool         : Val := mkStrName csBool
def nameBoolFalse    : Val := mkNm2 csBool csFalse
def nameBoolTrue     : Val := mkNm2 csBool csTrue
def nameChar         : Val := mkStrName csChar
def nameCharOfNat    : Val := mkNm2 csChar csOfNat
def nameString       : Val := mkStrName csString
def nameStringOfList : Val := mkNm2 csString csOfList
def nameList         : Val := mkStrName csList
def nameListNil      : Val := mkNm2 csList csNil
def nameListCons     : Val := mkNm2 csList csCons
def nameNatPred      : Val := mkNm2 csNat csPred

def natTypeVal  : Val := Val.con "Const" [nameNat, Val.con "Nil" []]
def boolTypeVal : Val := Val.con "Const" [nameBool, Val.con "Nil" []]
def charTypeVal : Val := Val.con "Const" [nameChar, Val.con "Nil" []]
def strTypeVal  : Val := Val.con "Const" [nameString, Val.con "Nil" []]
def type1Val    : Val := Val.con "Sort" [Val.con "Succ" [Val.con "Zero" []]]
def natZeroVal  : Val := Val.con "Const" [nameNatZero, Val.con "Nil" []]
def natSuccVal (e : Val) : Val := Val.con "App" [Val.con "Const" [nameNatSucc, Val.con "Nil" []], e]
def boolTrueVal  : Val := Val.con "Const" [nameBoolTrue, Val.con "Nil" []]
def boolFalseVal : Val := Val.con "Const" [nameBoolFalse, Val.con "Nil" []]

def listOfVal (u a : Val) : Val :=
  Val.con "App" [Val.con "Const" [nameList, encodeValList [u]], a]

def charListVal : List Val → Val
  | [] => Val.con "App" [Val.con "Const" [nameListNil, encodeValList [Val.con "Zero" []]], charTypeVal]
  | c :: rest =>
      Val.con "App" [
        Val.con "App" [
          Val.con "App" [
            Val.con "Const" [nameListCons, encodeValList [Val.con "Zero" []]],
            charTypeVal],
          Val.con "App" [Val.con "Const" [nameCharOfNat, Val.con "Nil" []], Val.con "NatLit" [c]]],
        charListVal rest]

def strExpandVal (cs : List Val) : Val :=
  Val.con "App" [Val.con "Const" [nameStringOfList, Val.con "Nil" []], charListVal cs]

/-- Mathematical expansion `⟦NatLit n⟧ = Nat.succⁿ Nat.zero` (SPEC §4.8, §6.1). -/
def natLitDenote : Nat → Val
  | 0 => natZeroVal
  | n + 1 => natSuccVal (natLitDenote n)

/-- Closedness predicate on KC expression values (no BVar or FVar). -/
inductive ClosedExprVal : Val → Prop where
  | const (n ls : Val) : ClosedExprVal (Val.con "Const" [n, ls])
  | natLit (n : Val) : ClosedExprVal (Val.con "NatLit" [n])
  | app {f a : Val} : ClosedExprVal f → ClosedExprVal a → ClosedExprVal (Val.con "App" [f, a])

/-- The 14 accelerated `Nat` operations of `kernel/literal.kc` (SPEC §5.3). -/
inductive MNatOp where
  | add | sub | mul | div | mod | gcd | beq | ble
  | land | lor | xor | shiftLeft | shiftRight | pow
  deriving DecidableEq

def encodeNatOp : MNatOp → Val
  | .add        => Val.con "OpAdd" []
  | .sub        => Val.con "OpSub" []
  | .mul        => Val.con "OpMul" []
  | .div        => Val.con "OpDiv" []
  | .mod        => Val.con "OpMod" []
  | .gcd        => Val.con "OpGcd" []
  | .beq        => Val.con "OpBeq" []
  | .ble        => Val.con "OpBle" []
  | .land       => Val.con "OpLand" []
  | .lor        => Val.con "OpLor" []
  | .xor        => Val.con "OpXor" []
  | .shiftLeft  => Val.con "OpShiftLeft" []
  | .shiftRight => Val.con "OpShiftRight" []
  | .pow        => Val.con "OpPow" []

def natopName : MNatOp → Val
  | .add        => mkNm2 csNat csAdd
  | .sub        => mkNm2 csNat csSub
  | .mul        => mkNm2 csNat csMul
  | .div        => mkNm2 csNat csDiv
  | .mod        => mkNm2 csNat csMod
  | .gcd        => mkNm2 csNat csGcd
  | .beq        => mkNm2 csNat csBeq
  | .ble        => mkNm2 csNat csBle
  | .land       => mkNm2 csNat csLand
  | .lor        => mkNm2 csNat csLor
  | .xor        => mkNm2 csNat csXor
  | .shiftLeft  => mkNm2 csNat csShiftLeft
  | .shiftRight => mkNm2 csNat csShiftRight
  | .pow        => mkNm2 csNat csPow

def natopIsBool : MNatOp → Bool
  | .beq | .ble => true
  | _ => false

def natopTypeVal (op : MNatOp) : Val :=
  Val.con "Pi" [natTypeVal, Val.con "Pi" [natTypeVal, if natopIsBool op then boolTypeVal else natTypeVal]]

/-- Exact mathematical result of each `NatOp` using Lean 4's `Nat` operations. -/
def natopExpected (op : MNatOp) (a b : Nat) : Val :=
  match op with
  | .beq        => if a == b then boolTrueVal else boolFalseVal
  | .ble        => if a <= b then boolTrueVal else boolFalseVal
  | .add        => Val.con "NatLit" [Val.int ↑(a + b)]
  | .sub        => Val.con "NatLit" [Val.int ↑(a - b)]
  | .mul        => Val.con "NatLit" [Val.int ↑(a * b)]
  | .div        => Val.con "NatLit" [Val.int ↑(a / b)]
  | .mod        => Val.con "NatLit" [Val.int ↑(a % b)]
  | .gcd        => Val.con "NatLit" [Val.int ↑(Nat.gcd a b)]
  | .land       => Val.con "NatLit" [Val.int ↑(a &&& b)]
  | .lor        => Val.con "NatLit" [Val.int ↑(a ||| b)]
  | .xor        => Val.con "NatLit" [Val.int ↑(a ^^^ b)]
  | .shiftLeft  => Val.con "NatLit" [Val.int ↑(a * 2 ^ b)]
  | .shiftRight => Val.con "NatLit" [Val.int ↑(a / 2 ^ b)]
  | .pow        => Val.con "NatLit" [Val.int ↑(a ^ b)]

/-- Environment constant lookup predicate via `env-lookup`. -/
def EnvHasConst (p : Prog) (env name c : Val) : Prop :=
  Eval p [("env", env), ("name", name)] fn_env_lookup.body (Result.val (Val.con "Some" [c]))

/-- Exact `Constant` shape with 0 uparams and type `ty` (optionally `DefK`). -/
def TypedConstIn (p : Prog) (env name ty : Val) (defOnly : Bool) : Prop :=
  ∃ cn ck cv ch chint cax cok,
    EnvHasConst p env name
      (Val.con "Constant" [cn, ck, Val.con "Nil" [], ty, cv, ch, chint, cax, cok]) ∧
    (defOnly = true → ck = Val.con "DefK" [])

/-- Exact `NAT-SHAPE` predicate in `env` (SPEC §4.8). -/
def NatShapeOk (p : Prog) (env : Val) : Prop :=
  (∃ cn isRec isRefl lvl cv ch chint cax cok,
    EnvHasConst p env nameNat
      (Val.con "Constant" [cn,
        Val.con "InductiveK" [Val.int 0, Val.int 0,
          encodeValList [nameNat],
          encodeValList [nameNatZero, nameNatSucc],
          isRec, isRefl, lvl],
        Val.con "Nil" [], type1Val, cv, ch, chint, cax, cok])) ∧
  (∃ cn i ci np nf cv ch chint cax cok,
    EnvHasConst p env nameNatZero
      (Val.con "Constant" [cn, Val.con "CtorK" [i, ci, np, nf],
        Val.con "Nil" [], natTypeVal, cv, ch, chint, cax, cok])) ∧
  (∃ cn i ci np nf cv ch chint cax cok,
    EnvHasConst p env nameNatSucc
      (Val.con "Constant" [cn, Val.con "CtorK" [i, ci, np, nf],
        Val.con "Nil" [], Val.con "Pi" [natTypeVal, natTypeVal], cv, ch, chint, cax, cok]))

/-- Exact `BOOL-SHAPE` predicate in `env` (SPEC §4.8). -/
def BoolShapeOk (p : Prog) (env : Val) : Prop :=
  (∃ cn isRec isRefl lvl cv ch chint cax cok,
    EnvHasConst p env nameBool
      (Val.con "Constant" [cn,
        Val.con "InductiveK" [Val.int 0, Val.int 0,
          encodeValList [nameBool],
          encodeValList [nameBoolFalse, nameBoolTrue],
          isRec, isRefl, lvl],
        Val.con "Nil" [], type1Val, cv, ch, chint, cax, cok])) ∧
  (∃ cn i ci np nf cv ch chint cax cok,
    EnvHasConst p env nameBoolFalse
      (Val.con "Constant" [cn, Val.con "CtorK" [i, ci, np, nf],
        Val.con "Nil" [], boolTypeVal, cv, ch, chint, cax, cok])) ∧
  (∃ cn i ci np nf cv ch chint cax cok,
    EnvHasConst p env nameBoolTrue
      (Val.con "Constant" [cn, Val.con "CtorK" [i, ci, np, nf],
        Val.con "Nil" [], boolTypeVal, cv, ch, chint, cax, cok]))

/-- Exact `STR-SHAPE` predicate in `env` (SPEC §4.8). -/
def StrShapeOk (p : Prog) (env : Val) : Prop :=
  NatShapeOk p env ∧
  TypedConstIn p env nameChar type1Val false ∧
  TypedConstIn p env nameCharOfNat (Val.con "Pi" [natTypeVal, charTypeVal]) false ∧
  TypedConstIn p env nameStringOfList (Val.con "Pi" [listOfVal (Val.con "Zero" []) charTypeVal, strTypeVal]) false ∧
  (∃ cn ck u cv ch chint cax cok,
    EnvHasConst p env nameListNil
      (Val.con "Constant" [cn, ck, encodeValList [u],
        Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
          listOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 0])],
        cv, ch, chint, cax, cok])) ∧
  (∃ cn ck u cv ch chint cax cok,
    EnvHasConst p env nameListCons
      (Val.con "Constant" [cn, ck, encodeValList [u],
        Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
          Val.con "Pi" [Val.con "BVar" [Val.int 0],
            Val.con "Pi" [listOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 1]),
              listOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 2])]]],
        cv, ch, chint, cax, cok]))

/-- Any KC program extending the `KCLitSlice` literal/env/prelude fragment. -/
structure LitProg (p : Prog) : Prop where
  l_not                : lookupProg p "not" = some fn_not
  l_length             : lookupProg p "length" = some fn_length
  l_nth                : lookupProg p "nth" = some fn_nth
  l_member_p           : lookupProg p "member?" = some fn_member_p
  l_all_p              : lookupProg p "all?" = some fn_all_p
  l_append             : lookupProg p "append" = some fn_append
  l_int_lt_eq          : lookupProg p "int<=" = some fn_int_lt_eq
  l_int_max            : lookupProg p "int-max" = some fn_int_max
  l_nm2                : lookupProg p "nm2" = some fn_nm2
  l_env_lookup         : lookupProg p "env-lookup" = some fn_env_lookup
  l_env_mode           : lookupProg p "env-mode" = some fn_env_mode
  l_env_with_mode      : lookupProg p "env-with-mode" = some fn_env_with_mode
  l_env_insert         : lookupProg p "env-insert" = some fn_env_insert
  l_lookup_kind        : lookupProg p "lookup-kind" = some fn_lookup_kind
  l_constant_name      : lookupProg p "constant-name" = some fn_constant_name
  l_constant_kind      : lookupProg p "constant-kind" = some fn_constant_kind
  l_constant_uparams   : lookupProg p "constant-uparams" = some fn_constant_uparams
  l_constant_type      : lookupProg p "constant-type" = some fn_constant_type
  l_constant_validated : lookupProg p "constant-validated?" = some fn_constant_validated_p
  l_definition_p       : lookupProg p "definition?" = some fn_definition_p
  l_scope_env          : lookupProg p "scope-env" = some fn_scope_env
  l_empty_context      : lookupProg p "empty-context" = some fn_empty_context
  l_push_locals        : lookupProg p "push-locals" = some fn_push_locals
  l_nat_name           : lookupProg p "nat-name" = some fn_nat_name
  l_nat_type           : lookupProg p "nat-type" = some fn_nat_type
  l_nat_zero           : lookupProg p "nat-zero" = some fn_nat_zero
  l_nat_succ           : lookupProg p "nat-succ" = some fn_nat_succ
  l_bool_value         : lookupProg p "bool-value" = some fn_bool_value
  l_type_1             : lookupProg p "type-1" = some fn_type_1
  l_list_of            : lookupProg p "list-of" = some fn_list_of
  l_typed_constant     : lookupProg p "typed-constant?" = some fn_typed_constant_p
  l_enum_shape         : lookupProg p "enumeration-shape?" = some fn_enumeration_shape_p
  l_ctor_shapes        : lookupProg p "ctor-shapes?" = some fn_ctor_shapes_p
  l_nat_shape          : lookupProg p "nat-shape?" = some fn_nat_shape_p
  l_bool_shape         : lookupProg p "bool-shape?" = some fn_bool_shape_p
  l_str_shape          : lookupProg p "str-shape?" = some fn_str_shape_p
  l_list_ctor_shape    : lookupProg p "list-ctor-shape?" = some fn_list_ctor_shape_p
  l_nat_lit_expand     : lookupProg p "nat-lit-expand" = some fn_nat_lit_expand
  l_str_lit_expand     : lookupProg p "str-lit-expand" = some fn_str_lit_expand
  l_char_list          : lookupProg p "char-list" = some fn_char_list
  l_expr_deps          : lookupProg p "expr-dependencies" = some fn_expr_dependencies
  l_literal_constants  : lookupProg p "literal-constants" = some fn_literal_constants
  l_names_sorted       : lookupProg p "names-sorted" = some fn_names_sorted
  l_literal_kinds      : lookupProg p "literal-kinds" = some fn_literal_kinds
  l_allowed_assump     : lookupProg p "allowed-assumptions" = some fn_allowed_assumptions
  l_insert_all         : lookupProg p "insert-all" = some fn_insert_all
  l_natop_of           : lookupProg p "natop-of" = some fn_natop_of
  l_natop_lookup       : lookupProg p "natop-lookup" = some fn_natop_lookup
  l_natop_bool         : lookupProg p "natop-bool?" = some fn_natop_bool_p
  l_natop_type         : lookupProg p "natop-type" = some fn_natop_type
  l_natop_compute      : lookupProg p "natop-compute" = some fn_natop_compute
  l_bit_length         : lookupProg p "bit-length" = some fn_bit_length
  l_square_powers      : lookupProg p "square-powers" = some fn_square_powers
  l_bit_length_down    : lookupProg p "bit-length-down" = some fn_bit_length_down
  l_nat_pow            : lookupProg p "nat-pow" = some fn_nat_pow
  l_nat_gcd            : lookupProg p "nat-gcd" = some fn_nat_gcd
  l_bitwise            : lookupProg p "bitwise" = some fn_bitwise
  l_bitwise_split      : lookupProg p "bitwise-split" = some fn_bitwise_split
  l_bit_op             : lookupProg p "bit-op" = some fn_bit_op
  l_natop_valid        : lookupProg p "natop-valid?" = some fn_natop_valid_p
  l_natop_step         : lookupProg p "natop-step" = some fn_natop_step
  l_natop_needs        : lookupProg p "natop-needs" = some fn_natop_needs
  l_bitwise_needs      : lookupProg p "bitwise-needs" = some fn_bitwise_needs
  l_validated_ops      : lookupProg p "validated-ops?" = some fn_validated_ops_p
  l_natop_eqs_hold     : lookupProg p "natop-equations-hold?" = some fn_natop_equations_hold_p

theorem litProg_KCLitSlice : LitProg prog where
  l_not                := lookup_not
  l_length             := lookup_length
  l_nth                := lookup_nth
  l_member_p           := lookup_member_p
  l_all_p              := lookup_all_p
  l_append             := lookup_append
  l_int_lt_eq          := lookup_int_lt_eq
  l_int_max            := lookup_int_max
  l_nm2                := lookup_nm2
  l_env_lookup         := lookup_env_lookup
  l_env_mode           := lookup_env_mode
  l_env_with_mode      := lookup_env_with_mode
  l_env_insert         := lookup_env_insert
  l_lookup_kind        := lookup_lookup_kind
  l_constant_name      := lookup_constant_name
  l_constant_kind      := lookup_constant_kind
  l_constant_uparams   := lookup_constant_uparams
  l_constant_type      := lookup_constant_type
  l_constant_validated := lookup_constant_validated_p
  l_definition_p       := lookup_definition_p
  l_scope_env          := lookup_scope_env
  l_empty_context      := lookup_empty_context
  l_push_locals        := lookup_push_locals
  l_nat_name           := lookup_nat_name
  l_nat_type           := lookup_nat_type
  l_nat_zero           := lookup_nat_zero
  l_nat_succ           := lookup_nat_succ
  l_bool_value         := lookup_bool_value
  l_type_1             := lookup_type_1
  l_list_of            := lookup_list_of
  l_typed_constant     := lookup_typed_constant_p
  l_enum_shape         := lookup_enumeration_shape_p
  l_ctor_shapes        := lookup_ctor_shapes_p
  l_nat_shape          := lookup_nat_shape_p
  l_bool_shape         := lookup_bool_shape_p
  l_str_shape          := lookup_str_shape_p
  l_list_ctor_shape    := lookup_list_ctor_shape_p
  l_nat_lit_expand     := lookup_nat_lit_expand
  l_str_lit_expand     := lookup_str_lit_expand
  l_char_list          := lookup_char_list
  l_expr_deps          := lookup_expr_dependencies
  l_literal_constants  := lookup_literal_constants
  l_names_sorted       := lookup_names_sorted
  l_literal_kinds      := lookup_literal_kinds
  l_allowed_assump     := lookup_allowed_assumptions
  l_insert_all         := lookup_insert_all
  l_natop_of           := lookup_natop_of
  l_natop_lookup       := lookup_natop_lookup
  l_natop_bool         := lookup_natop_bool_p
  l_natop_type         := lookup_natop_type
  l_natop_compute      := lookup_natop_compute
  l_bit_length         := lookup_bit_length
  l_square_powers      := lookup_square_powers
  l_bit_length_down    := lookup_bit_length_down
  l_nat_pow            := lookup_nat_pow
  l_nat_gcd            := lookup_nat_gcd
  l_bitwise            := lookup_bitwise
  l_bitwise_split      := lookup_bitwise_split
  l_bit_op             := lookup_bit_op
  l_natop_valid        := lookup_natop_valid_p
  l_natop_step         := lookup_natop_step
  l_natop_needs        := lookup_natop_needs
  l_bitwise_needs      := lookup_bitwise_needs
  l_validated_ops      := lookup_validated_ops_p
  l_natop_eqs_hold     := lookup_natop_equations_hold_p

/-! ### 4. Small KC helper inversions -/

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

private theorem eval_int_le_inv {p : Prog} (hp : LitProg p) {a b : Int} {r : Val}
    (h : Eval p [("a", Val.int a), ("b", Val.int b)] fn_int_lt_eq.body (Result.val r)) :
    r = boolVal (a ≤ b) := by
  unfold fn_int_lt_eq at h; dsimp only at h
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_not] at hlook; injection hlook with hd; subst hd
  rcases evalList_1_inv hvs with ⟨v1, rfl, hv1⟩
  rcases eval_prim_bin_int hv1 with ⟨vb, va, hvb, hva, hpr⟩
  cases eval_var_eq hvb rfl; cases eval_var_eq hva rfl
  simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
  rcases eval_not_inv hbody with ⟨h1, hr⟩ | ⟨h1, hr⟩
  · subst hr
    by_cases hba : b < a
    · have : ¬(a ≤ b) := by omega
      simp [boolVal, this]
    · simp [boolVal, hba] at h1
  · subst hr
    by_cases hba : b < a
    · simp [boolVal, hba] at h1
    · have : a ≤ b := by omega
      simp [boolVal, this]

private theorem eval_int_max_inv {p : Prog} {a b : Int} {r : Val}
    (h : Eval p [("a", Val.int a), ("b", Val.int b)] fn_int_max.body (Result.val r)) :
    r = Val.int (max a b) := by
  unfold fn_int_max at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
  rcases eval_prim_bin_int hvc with ⟨va, vb, hva, hvb, hpr⟩
  cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
  simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
  by_cases hab : a < b
  · simp only [boolVal, hab] at hmc
    have hb := matchClause_con_hit rfl hmc
    have := eval_var_eq hb rfl; subst this
    have : max a b = b := by omega
    rw [this]
  · simp only [boolVal, hab] at hmc
    have hm2 := matchClause_con_miss (by decide) hmc
    have hb := matchClause_con_hit rfl hm2
    have := eval_var_eq hb rfl; subst this
    have : max a b = a := by omega
    rw [this]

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

private theorem eval_intList_const {p : Prog} {env : Env} : ∀ {cs : List Int} {r : Val} {e : Expr},
    (∀ x ∈ cs, True) →
    e = cs.foldr (fun c acc => Expr.con "Cons" [Expr.int c, acc]) (Expr.con "Nil" []) →
    Eval p env e (Result.val r) →
    r = encodeIntList cs
  | [], r, _, _, rfl, h => by
      rcases eval_con_inv h with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr
  | c :: cs, r, _, _, rfl, h => by
      rcases eval_con_inv h with ⟨vs, hvs, hr⟩
      rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
      have h1 := eval_int_inv hv1; injection h1 with h1'; subst h1'
      have h2 := eval_intList_const (cs := cs) (fun _ _ => trivial) rfl hv2; subst h2
      injection hr

private theorem eval_nat_name_inv {p : Prog} {r : Val}
    (h : Eval p [] fn_nat_name.body (Result.val r)) : r = nameNat := by
  unfold fn_nat_name at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_con_inv hv1 with ⟨vs0, hvs0, hv1'⟩
  rw [evalList_nil_inv hvs0] at hv1'; injection hv1' with hv1''; subst hv1''
  have h2 := eval_intList_const (cs := csNat) (fun _ _ => trivial) rfl hv2; subst h2
  injection hr

private theorem eval_nat_type_inv {p : Prog} (hp : LitProg p) {r : Val}
    (h : Eval p [] fn_nat_type.body (Result.val r)) : r = natTypeVal := by
  unfold fn_nat_type at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_global_inv hv1 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hp.l_nat_name] at hglook; injection hglook with hgd; subst hgd
  rw [evalList_nil_inv hgvs] at hgbody
  cases eval_nat_name_inv hgbody
  rcases eval_con_inv hv2 with ⟨vs0, hvs0, hv2'⟩
  rw [evalList_nil_inv hvs0] at hv2'; injection hv2' with hv2''; subst hv2''
  injection hr

private theorem eval_nat_zero_inv {p : Prog} (hp : LitProg p) {r : Val}
    (h : Eval p [] fn_nat_zero.body (Result.val r)) : r = natZeroVal := by
  unfold fn_nat_zero at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_global_inv hv1 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hp.l_nm2] at hglook; injection hglook with hgd; subst hgd
  rcases evalList_2_inv hgvs with ⟨a, b, rfl, ha, hb⟩
  have := eval_intList_const (cs := csNat) (fun _ _ => trivial) rfl ha; subst this
  have := eval_intList_const (cs := csZero) (fun _ _ => trivial) rfl hb; subst this
  cases eval_nm2_inv hgbody
  rcases eval_con_inv hv2 with ⟨vs0, hvs0, hv2'⟩
  rw [evalList_nil_inv hvs0] at hv2'; injection hv2' with hv2''; subst hv2''
  injection hr

private theorem eval_nat_succ_inv {p : Prog} (hp : LitProg p) {e r : Val}
    (h : Eval p [("e", e)] fn_nat_succ.body (Result.val r)) : r = natSuccVal e := by
  unfold fn_nat_succ at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_con_inv hv1 with ⟨vs1, hvs1, hv1'⟩
  rcases evalList_2_inv hvs1 with ⟨vn, vls, rfl, hvn, hvls⟩
  rcases eval_global_inv hvn with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hp.l_nm2] at hglook; injection hglook with hgd; subst hgd
  rcases evalList_2_inv hgvs with ⟨a, b, rfl, ha, hb⟩
  have := eval_intList_const (cs := csNat) (fun _ _ => trivial) rfl ha; subst this
  have := eval_intList_const (cs := csSucc) (fun _ _ => trivial) rfl hb; subst this
  cases eval_nm2_inv hgbody
  rcases eval_con_inv hvls with ⟨vs0, hvs0, hvls'⟩
  rw [evalList_nil_inv hvs0] at hvls'; injection hvls' with hvls''; subst hvls''
  injection hv1' with hv1''; subst hv1''
  cases eval_var_eq hv2 rfl
  injection hr

private theorem eval_bool_value_inv {p : Prog} (hp : LitProg p) {b : Bool} {r : Val}
    (h : Eval p [("b", boolVal b)] fn_bool_value.body (Result.val r)) :
    r = if b then boolTrueVal else boolFalseVal := by
  unfold fn_bool_value at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_con_inv hv2 with ⟨vs0, hvs0, hv2'⟩
  rw [evalList_nil_inv hvs0] at hv2'; injection hv2' with hv2''; subst hv2''
  rcases eval_matchE_inv hv1 with ⟨vb, hvb, hmb⟩
  cases eval_var_eq hvb rfl
  cases b with
  | true =>
    have hb := matchClause_con_hit rfl hmb
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_nm2] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨a, b, rfl, ha, hb'⟩
    have := eval_intList_const (cs := csBool) (fun _ _ => trivial) rfl ha; subst this
    have := eval_intList_const (cs := csTrue) (fun _ _ => trivial) rfl hb'; subst this
    cases eval_nm2_inv hgbody
    injection hr
  | false =>
    have hm2 := matchClause_con_miss (by decide) hmb
    have hb := matchClause_con_hit rfl hm2
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_nm2] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨a, b, rfl, ha, hb'⟩
    have := eval_intList_const (cs := csBool) (fun _ _ => trivial) rfl ha; subst this
    have := eval_intList_const (cs := csFalse) (fun _ _ => trivial) rfl hb'; subst this
    cases eval_nm2_inv hgbody
    injection hr

private theorem eval_type_1_inv {p : Prog} {r : Val}
    (h : Eval p [] fn_type_1.body (Result.val r)) : r = type1Val := by
  unfold fn_type_1 at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_1_inv hvs with ⟨v1, rfl, hv1⟩
  rcases eval_con_inv hv1 with ⟨vs1, hvs1, hv1'⟩
  rcases evalList_1_inv hvs1 with ⟨v2, rfl, hv2⟩
  rcases eval_con_inv hv2 with ⟨vs2, hvs2, hv2'⟩
  rw [evalList_nil_inv hvs2] at hv2'; injection hv2' with hv2''; subst hv2''
  injection hv1' with hv1''; subst hv1''
  injection hr

private theorem eval_list_of_inv {p : Prog} {u a r : Val}
    (h : Eval p [("u", u), ("a", a)] fn_list_of.body (Result.val r)) : r = listOfVal u a := by
  unfold fn_list_of at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  cases eval_var_eq hv2 rfl
  rcases eval_con_inv hv1 with ⟨vs1, hvs1, hv1'⟩
  rcases evalList_2_inv hvs1 with ⟨vn, vls, rfl, hvn, hvls⟩
  rcases eval_con_inv hvn with ⟨vsn, hvsn, hvn'⟩
  rcases evalList_2_inv hvsn with ⟨van, vcs, rfl, hvan, hvcs⟩
  rcases eval_con_inv hvan with ⟨vs0, hvs0, hvan'⟩
  rw [evalList_nil_inv hvs0] at hvan'; injection hvan' with hvan''; subst hvan''
  have := eval_intList_const (cs := csList) (fun _ _ => trivial) rfl hvcs; subst this
  injection hvn' with hvn''; subst hvn''
  rcases eval_con_inv hvls with ⟨vsl, hvsl, hvls'⟩
  rcases evalList_2_inv hvsl with ⟨vu, vnil, rfl, hvu, hvnil⟩
  cases eval_var_eq hvu rfl
  rcases eval_con_inv hvnil with ⟨vs0', hvs0', hvnil'⟩
  rw [evalList_nil_inv hvs0'] at hvnil'; injection hvnil' with hvnil''; subst hvnil''
  injection hvls' with hvls''; subst hvls''
  injection hv1' with hv1''; subst hv1''
  injection hr

private theorem eval_constant_accessor_inv {p : Prog} {c r : Val} :
    (Eval p [("c", c)] fn_constant_name.body (Result.val r) →
      ∃ k us ty v h hi ax ok, c = Val.con "Constant" [r, k, us, ty, v, h, hi, ax, ok]) ∧
    (Eval p [("c", c)] fn_constant_kind.body (Result.val r) →
      ∃ n us ty v h hi ax ok, c = Val.con "Constant" [n, r, us, ty, v, h, hi, ax, ok]) ∧
    (Eval p [("c", c)] fn_constant_uparams.body (Result.val r) →
      ∃ n k ty v h hi ax ok, c = Val.con "Constant" [n, k, r, ty, v, h, hi, ax, ok]) ∧
    (Eval p [("c", c)] fn_constant_type.body (Result.val r) →
      ∃ n k us v h hi ax ok, c = Val.con "Constant" [n, k, us, r, v, h, hi, ax, ok]) ∧
    (Eval p [("c", c)] fn_constant_validated_p.body (Result.val r) →
      ∃ n k us ty v h hi ax, c = Val.con "Constant" [n, k, us, ty, v, h, hi, ax, r]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold fn_constant_name at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
    cases hmc with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_9_of_len9 hlen with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, rfl⟩
      subst heq; cases eval_var_eq hb rfl
      exact ⟨v2, v3, v4, v5, v6, v7, v8, v9, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 => exact absurd hm2 matchClause_nil_false
  · intro h; unfold fn_constant_kind at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
    cases hmc with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_9_of_len9 hlen with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, rfl⟩
      subst heq; cases eval_var_eq hb rfl
      exact ⟨v1, v3, v4, v5, v6, v7, v8, v9, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 => exact absurd hm2 matchClause_nil_false
  · intro h; unfold fn_constant_uparams at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
    cases hmc with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_9_of_len9 hlen with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, rfl⟩
      subst heq; cases eval_var_eq hb rfl
      exact ⟨v1, v2, v4, v5, v6, v7, v8, v9, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 => exact absurd hm2 matchClause_nil_false
  · intro h; unfold fn_constant_type at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
    cases hmc with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_9_of_len9 hlen with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, rfl⟩
      subst heq; cases eval_var_eq hb rfl
      exact ⟨v1, v2, v3, v5, v6, v7, v8, v9, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 => exact absurd hm2 matchClause_nil_false
  · intro h; unfold fn_constant_validated_p at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
    cases hmc with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_9_of_len9 hlen with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, rfl⟩
      subst heq; cases eval_var_eq hb rfl
      exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 => exact absurd hm2 matchClause_nil_false

private theorem eval_definition_p_true_inv {p : Prog} (hp : LitProg p) {c : Val}
    (h : Eval p [("c", c)] fn_definition_p.body (Result.val (Val.con "True" []))) :
    ∃ n us ty v hi h' ax ok,
      c = Val.con "Constant" [n, Val.con "DefK" [], us, ty, v, hi, h', ax, ok] := by
  unfold fn_definition_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vk, hvk, hmk⟩
  rcases eval_global_inv hvk with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hp.l_constant_kind] at hglook; injection hglook with hgd; subst hgd
  rcases evalList_1_inv hgvs with ⟨vc, rfl, hvc⟩
  cases eval_var_eq hvc rfl
  rcases eval_constant_accessor_inv.2.1 hgbody with ⟨n, us, ty, v, hi, h', ax, ok, rfl⟩
  cases hmk with
  | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
    rw [vargs_nil_of_len0 hlen] at heq; subst heq
    exact ⟨n, us, ty, v, hi, h', ax, ok, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    have hb := matchClause_default_inv hm2
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; simp at hr

/-! ### 5. O-LIT-1: Shape checks (`nat-shape?`, `bool-shape?`, `str-shape?`) -/

theorem eval_typed_constant_true_inv {p : Prog} (hp : LitProg p)
    {env name ty : Val} {defOnly : Bool}
    (h : Eval p [("env", env), ("name", name), ("ty", ty), ("def-only", boolVal defOnly)]
      fn_typed_constant_p.body (Result.val (Val.con "True" []))) :
    TypedConstIn p env name ty defOnly := by
  unfold fn_typed_constant_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vopt, hvopt, hmopt⟩
  rcases eval_global_inv hvopt with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hp.l_env_lookup] at hglook; injection hglook with hgd; subst hgd
  rcases evalList_2_inv hgvs with ⟨ve, vn, rfl, hve, hvn⟩
  cases eval_var_eq hve rfl; cases eval_var_eq hvn rfl
  cases hmopt with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rcases vargs_1_of_len1 hlen with ⟨c, rfl⟩; subst heq
    rcases eval_and_true_inv hb with ⟨hup, hrest⟩
    rcases eval_and_true_inv hrest with ⟨hty, hdef⟩
    rcases eval_equal_true_inv hup with ⟨vup, vnil, hvup, hvnil, hequp⟩
    rcases eval_con_inv hvnil with ⟨vs0, hvs0, hvnil'⟩
    rw [evalList_nil_inv hvs0] at hvnil'; injection hvnil' with hvnil''; subst hvnil''
    subst hequp
    rcases eval_global_inv hvup with ⟨uvs, ud, huvs, hulook, _, hubody⟩
    rw [hp.l_constant_uparams] at hulook; injection hulook with hud; subst hud
    rcases evalList_1_inv huvs with ⟨vc1, rfl, hvc1⟩; cases eval_var_eq hvc1 rfl
    rcases eval_constant_accessor_inv.2.2.1 hubody with ⟨cn, ck, cty, cv, ch, chint, cax, cok, rfl⟩
    rcases eval_equal_true_inv hty with ⟨vty1, vty2, hvty1, hvty2, heqty⟩
    cases eval_var_eq hvty2 rfl; subst heqty
    rcases eval_global_inv hvty1 with ⟨tvs, td, htvs, htlook, _, htbody⟩
    rw [hp.l_constant_type] at htlook; injection htlook with htd; subst htd
    rcases evalList_1_inv htvs with ⟨vc2, rfl, hvc2⟩; cases eval_var_eq hvc2 rfl
    rcases eval_constant_accessor_inv.2.2.2.1 htbody with ⟨_, _, _, _, _, _, _, _, hceq⟩
    injection hceq with _ hargs; injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with hcty _; subst hcty
    refine ⟨cn, ck, cv, ch, chint, cax, cok, hgbody, ?_⟩
    intro hdo; subst hdo
    rcases eval_or_true_inv hdef with hnot | ⟨_, hdefp⟩
    · rcases eval_global_inv hnot with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_1_inv hnvs with ⟨vd, rfl, hvd⟩; cases eval_var_eq hvd rfl
      rcases eval_not_inv hnbody with ⟨_, hf⟩ | ⟨hf, _⟩ <;> simp [boolVal] at hf
    · rcases eval_global_inv hdefp with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hp.l_definition_p] at hdlook; injection hdlook with hdd; subst hdd
      rcases evalList_1_inv hdvs with ⟨vc3, rfl, hvc3⟩; cases eval_var_eq hvc3 rfl
      rcases eval_definition_p_true_inv hp hdbody with ⟨_, _, _, _, _, _, _, _, hceq'⟩
      simp only [Val.con.injEq, List.cons.injEq] at hceq'
      exact hceq'.2.2.1
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hb =>
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; simp at hr
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_lookup_kind_ctor_inv {p : Prog} (hp : LitProg p) {env name : Val}
    (h : Eval p [("env", env), ("name", name)] fn_lookup_kind.body
      (Result.val (Val.con "Some" [Val.con "CtorK" [i, ci, np, nf]]))) :
    ∃ cn us ty cv ch chint cax cok,
      EnvHasConst p env name
        (Val.con "Constant" [cn, Val.con "CtorK" [i, ci, np, nf], us, ty, cv, ch, chint, cax, cok]) := by
  unfold fn_lookup_kind at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vopt, hvopt, hmopt⟩
  rcases eval_global_inv hvopt with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hp.l_env_lookup] at hglook; injection hglook with hgd; subst hgd
  rcases evalList_2_inv hgvs with ⟨ve, vn, rfl, hve, hvn⟩
  cases eval_var_eq hve rfl; cases eval_var_eq hvn rfl
  cases hmopt with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rcases vargs_1_of_len1 hlen with ⟨c, rfl⟩; subst heq
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rcases evalList_1_inv hvs with ⟨vk, rfl, hvk⟩
    injection hr with hr'; injection hr' with _ hvk'; injection hvk' with hvk'' _; subst hvk''
    rcases eval_global_inv hvk with ⟨kvs, kd, hkvs, hklook, _, hkbody⟩
    rw [hp.l_constant_kind] at hklook; injection hklook with hkd; subst hkd
    rcases evalList_1_inv hkvs with ⟨vc, rfl, hvc⟩; cases eval_var_eq hvc rfl
    rcases eval_constant_accessor_inv.2.1 hkbody with ⟨cn, us, ty, cv, ch, chint, cax, cok, rfl⟩
    exact ⟨cn, us, ty, cv, ch, chint, cax, cok, hgbody⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hb =>
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; simp at hr
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_ctor_shapes_2_inv {p : Prog} (hp : LitProg p)
    {env n1 n2 ty1 ty2 : Val}
    (h : Eval p [("env", env), ("names", encodeValList [n1, n2]), ("types", encodeValList [ty1, ty2])]
      fn_ctor_shapes_p.body (Result.val (Val.con "True" []))) :
    (∃ cn i ci np nf cv ch chint cax cok,
      EnvHasConst p env n1
        (Val.con "Constant" [cn, Val.con "CtorK" [i, ci, np, nf],
          Val.con "Nil" [], ty1, cv, ch, chint, cax, cok])) ∧
    (∃ cn i ci np nf cv ch chint cax cok,
      EnvHasConst p env n2
        (Val.con "Constant" [cn, Val.con "CtorK" [i, ci, np, nf],
          Val.con "Nil" [], ty2, cv, ch, chint, cax, cok])) := by
  have step : ∀ {n restN ty restT : Val},
      Eval p [("env", env), ("names", Val.con "Cons" [n, restN]),
              ("types", Val.con "Cons" [ty, restT])]
        fn_ctor_shapes_p.body (Result.val (Val.con "True" [])) →
      (∃ cn i ci np nf cv ch chint cax cok,
        EnvHasConst p env n
          (Val.con "Constant" [cn, Val.con "CtorK" [i, ci, np, nf],
            Val.con "Nil" [], ty, cv, ch, chint, cax, cok])) ∧
      Eval p [("env", env), ("names", restN), ("types", restT)]
        fn_ctor_shapes_p.body (Result.val (Val.con "True" [])) := by
    intro n restN ty restT hs
    unfold fn_ctor_shapes_p at hs; dsimp only at hs
    rcases eval_matchE_inv hs with ⟨vn, hvn, hmn⟩; cases eval_var_eq hvn rfl
    have hmn2 := matchClause_con_miss (by decide) hmn
    have hbn := matchClause_con_hit rfl hmn2
    rcases eval_matchE_inv hbn with ⟨vt, hvt, hmt⟩; cases eval_var_eq hvt rfl
    have hbt := matchClause_con_hit rfl hmt
    rcases eval_and_true_inv hbt with ⟨htc, hrest⟩
    rcases eval_and_true_inv hrest with ⟨hlk, hrec⟩
    rcases eval_global_inv htc with ⟨tvs, td, htvs, htlook, _, htbody⟩
    rw [hp.l_typed_constant] at htlook; injection htlook with htd; subst htd
    rcases evalList_4_inv htvs with ⟨ve, vn', vty', vdo, rfl, hve, hvn', hvty', hvdo⟩
    cases eval_var_eq hve rfl; cases eval_var_eq hvn' rfl; cases eval_var_eq hvty' rfl
    rcases eval_con_inv hvdo with ⟨vs0, hvs0, hvdo'⟩
    rw [evalList_nil_inv hvs0] at hvdo'; injection hvdo' with hvdo''; subst hvdo''
    rcases eval_typed_constant_true_inv hp (defOnly := false) htbody with
      ⟨cn, ck, cv, ch, chint, cax, cok, hlookup1, _⟩
    rcases eval_matchE_inv hlk with ⟨vlk, hvlk, hmlk⟩
    rcases eval_global_inv hvlk with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_lookup_kind] at hllook; injection hllook with hld; subst hld
    rcases evalList_2_inv hlvs with ⟨ve2, vn2, rfl, hve2, hvn2⟩
    cases eval_var_eq hve2 rfl; cases eval_var_eq hvn2 rfl
    cases hmlk with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hbk =>
      rcases vargs_1_of_len1 hlen with ⟨k, rfl⟩; subst heq
      rcases eval_matchE_inv hbk with ⟨vk, hvk, hmk⟩; cases eval_var_eq hvk rfl
      cases hmk with
      | conHit _ _ _ _ _ _ kvargs _ kheq khlen _ =>
        rcases vargs_4_of_len4 khlen with ⟨i, ci, np, nf, rfl⟩; subst kheq
        rcases eval_lookup_kind_ctor_inv hp hlbody with ⟨_, _, _, _, _, _, _, _, hlookup2⟩
        have hdet := eval_det hlookup1 hlookup2
        injection hdet with hdet'; injection hdet' with _ hdet''; injection hdet'' with hceq _
        injection hceq with _ hargs; injection hargs with _ hargs; injection hargs with hck _
        subst hck
        rcases eval_global_inv hrec with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [hp.l_ctor_shapes] at hrlook; injection hrlook with hrd; subst hrd
        rcases evalList_3_inv hrvs with ⟨ve3, vrn, vrt, rfl, hve3, hvrn, hvrt⟩
        cases eval_var_eq hve3 rfl; cases eval_var_eq hvrn rfl; cases eval_var_eq hvrt rfl
        exact ⟨⟨cn, i, ci, np, nf, cv, ch, chint, cax, cok, hlookup1⟩, hrbody⟩
      | conMiss _ _ _ _ _ _ _ _ hmk2 =>
        have hbd := matchClause_default_inv hmk2
        rcases eval_con_inv hbd with ⟨vs, hvs, hr⟩
        rw [evalList_nil_inv hvs] at hr; simp at hr
    | conMiss _ _ _ _ _ _ _ _ hm2 => exact absurd hm2 matchClause_nil_false
  rcases step h with ⟨h1, hrest⟩
  rcases step hrest with ⟨h2, _⟩
  exact ⟨h1, h2⟩

private theorem eval_enumeration_shape_2_inv {p : Prog} (hp : LitProg p)
    {env name c1 c2 ty1 ty2 : Val}
    (h : Eval p [("env", env), ("name", name),
                 ("cnames", encodeValList [c1, c2]),
                 ("ctypes", encodeValList [ty1, ty2])]
      fn_enumeration_shape_p.body (Result.val (Val.con "True" []))) :
    (∃ cn isRec isRefl lvl cv ch chint cax cok,
      EnvHasConst p env name
        (Val.con "Constant" [cn,
          Val.con "InductiveK" [Val.int 0, Val.int 0,
            encodeValList [name], encodeValList [c1, c2], isRec, isRefl, lvl],
          Val.con "Nil" [], type1Val, cv, ch, chint, cax, cok])) ∧
    (∃ cn i ci np nf cv ch chint cax cok,
      EnvHasConst p env c1
        (Val.con "Constant" [cn, Val.con "CtorK" [i, ci, np, nf],
          Val.con "Nil" [], ty1, cv, ch, chint, cax, cok])) ∧
    (∃ cn i ci np nf cv ch chint cax cok,
      EnvHasConst p env c2
        (Val.con "Constant" [cn, Val.con "CtorK" [i, ci, np, nf],
          Val.con "Nil" [], ty2, cv, ch, chint, cax, cok])) := by
  unfold fn_enumeration_shape_p at h; dsimp only at h
  rcases eval_and_true_inv h with ⟨htc, hbody⟩
  rcases eval_global_inv htc with ⟨tvs, td, htvs, htlook, _, htbody⟩
  rw [hp.l_typed_constant] at htlook; injection htlook with htd; subst htd
  rcases evalList_4_inv htvs with ⟨ve, vn, vt1, vdo, rfl, hve, hvn, hvt1, hvdo⟩
  cases eval_var_eq hve rfl; cases eval_var_eq hvn rfl
  rcases eval_global_inv hvt1 with ⟨t1vs, t1d, ht1vs, ht1look, _, ht1body⟩
  rw [hp.l_type_1] at ht1look; injection ht1look with ht1d; subst ht1d
  rw [evalList_nil_inv ht1vs] at ht1body; cases eval_type_1_inv ht1body
  rcases eval_con_inv hvdo with ⟨vs0, hvs0, hvdo'⟩
  rw [evalList_nil_inv hvs0] at hvdo'; injection hvdo' with hvdo''; subst hvdo''
  rcases eval_typed_constant_true_inv hp (defOnly := false) htbody with
    ⟨cn, ck, cv, ch, chint, cax, cok, hlookup1, _⟩
  rcases eval_matchE_inv hbody with ⟨vopt, hvopt, hmopt⟩
  rcases eval_global_inv hvopt with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [hp.l_env_lookup] at hllook; injection hllook with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨ve2, vn2, rfl, hve2, hvn2⟩
  cases eval_var_eq hve2 rfl; cases eval_var_eq hvn2 rfl
  have hdet := eval_det hlbody hlookup1
  injection hdet with hdet'; subst hdet'
  have hbm := matchClause_con_hit rfl hmopt
  rcases eval_matchE_inv hbm with ⟨vk, hvk, hmk⟩
  rcases eval_global_inv hvk with ⟨kvs, kd, hkvs, hklook, _, hkbody⟩
  rw [hp.l_constant_kind] at hklook; injection hklook with hkd; subst hkd
  rcases evalList_1_inv hkvs with ⟨vc, rfl, hvc⟩; cases eval_var_eq hvc rfl
  rcases eval_constant_accessor_inv.2.1 hkbody with ⟨_, _, _, _, _, _, _, _, hceq⟩
  injection hceq with _ hargs; injection hargs with _ hargs; injection hargs with hvk' _
  subst hvk'
  cases hmk with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hbi =>
    rcases vargs_7_of_len7 hlen with ⟨vp, vnidx, vall, vctors, visrec, visrefl, vlvl, rfl⟩
    subst heq
    rcases eval_and_true_inv hbi with ⟨hp0, hr1⟩
    rcases eval_and_true_inv hr1 with ⟨hni0, hr2⟩
    rcases eval_and_true_inv hr2 with ⟨hall, hr3⟩
    rcases eval_and_true_inv hr3 with ⟨hctors, hcs⟩
    rcases eval_int_eq_true_inv hp0 with ⟨pa, pb, hpa, hpb, hpeq⟩
    have := eval_int_inv hpb; injection this with hpb'; injection hpb' with hpb''; subst hpb''
    cases eval_var_eq hpa rfl; subst hpeq
    rcases eval_int_eq_true_inv hni0 with ⟨na, nb, hna, hnb, hneq⟩
    have := eval_int_inv hnb; injection this with hnb'; injection hnb' with hnb''; subst hnb''
    cases eval_var_eq hna rfl; subst hneq
    rcases eval_equal_true_inv hall with ⟨va1, va2, hva1, hva2, haeq⟩
    cases eval_var_eq hva1 rfl
    rcases eval_con_inv hva2 with ⟨avs, havs, hva2'⟩
    rcases evalList_2_inv havs with ⟨van, vanil, rfl, hvan, hvanil⟩
    cases eval_var_eq hvan rfl
    rcases eval_con_inv hvanil with ⟨vs0', hvs0', hvanil'⟩
    rw [evalList_nil_inv hvs0'] at hvanil'; injection hvanil' with hvanil''; subst hvanil''
    injection hva2' with hva2''; subst hva2''; subst haeq
    rcases eval_equal_true_inv hctors with ⟨vc1, vc2, hvc1, hvc2, hceq2⟩
    cases eval_var_eq hvc1 rfl; cases eval_var_eq hvc2 rfl; subst hceq2
    rcases eval_global_inv hcs with ⟨csvs, csd, hcsvs, hcslook, _, hcsbody⟩
    rw [hp.l_ctor_shapes] at hcslook; injection hcslook with hcsd; subst hcsd
    rcases evalList_3_inv hcsvs with ⟨ve3, vcn3, vct3, rfl, hve3, hvcn3, hvct3⟩
    cases eval_var_eq hve3 rfl; cases eval_var_eq hvcn3 rfl; cases eval_var_eq hvct3 rfl
    rcases eval_ctor_shapes_2_inv hp hcsbody with ⟨hc1, hc2⟩
    exact ⟨⟨cn, visrec, visrefl, vlvl, cv, ch, chint, cax, cok, hlookup1⟩, hc1, hc2⟩
  | conMiss _ _ _ _ _ _ _ _ hmk2 =>
    have hbd := matchClause_default_inv hmk2
    rcases eval_con_inv hbd with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; simp at hr

/-- **O-LIT-1 (NAT-SHAPE):** `nat-shape?` returns `(True)` only when `NatShapeOk` holds. -/
theorem O_LIT_1_nat_shape_sound {p : Prog} (hp : LitProg p) (env : Val)
    (h : Eval p [("env", env)] fn_nat_shape_p.body (Result.val (Val.con "True" []))) :
    NatShapeOk p env := by
  unfold fn_nat_shape_p at h; dsimp only at h
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_enum_shape] at hlook; injection hlook with hd; subst hd
  rcases evalList_4_inv hvs with ⟨ve, vnm, vcn, vct, rfl, hve, hvnm, hvcn, hvct⟩
  cases eval_var_eq hve rfl
  rcases eval_global_inv hvnm with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
  rw [hp.l_nat_name] at hnlook; injection hnlook with hnd; subst hnd
  rw [evalList_nil_inv hnvs] at hnbody; cases eval_nat_name_inv hnbody
  -- cnames = [Nat.zero, Nat.succ]
  rcases eval_con_inv hvcn with ⟨cnvs, hcnvs, hvcn'⟩
  rcases evalList_2_inv hcnvs with ⟨vc1, vcr1, rfl, hvc1, hvcr1⟩
  rcases eval_global_inv hvc1 with ⟨zvs, zd, hzvs, hzlook, _, hzbody⟩
  rw [hp.l_nm2] at hzlook; injection hzlook with hzd; subst hzd
  rcases evalList_2_inv hzvs with ⟨za, zb, rfl, hza, hzb⟩
  have := eval_intList_const (cs := csNat) (fun _ _ => trivial) rfl hza; subst this
  have := eval_intList_const (cs := csZero) (fun _ _ => trivial) rfl hzb; subst this
  cases eval_nm2_inv hzbody
  rcases eval_con_inv hvcr1 with ⟨crvs, hcrvs, hvcr1'⟩
  rcases evalList_2_inv hcrvs with ⟨vc2, vcnil, rfl, hvc2, hvcnil⟩
  rcases eval_global_inv hvc2 with ⟨svs, sd, hsvs, hslook, _, hsbody⟩
  rw [hp.l_nm2] at hslook; injection hslook with hsd; subst hsd
  rcases evalList_2_inv hsvs with ⟨sa, sb, rfl, hsa, hsb⟩
  have := eval_intList_const (cs := csNat) (fun _ _ => trivial) rfl hsa; subst this
  have := eval_intList_const (cs := csSucc) (fun _ _ => trivial) rfl hsb; subst this
  cases eval_nm2_inv hsbody
  rcases eval_con_inv hvcnil with ⟨vs0, hvs0, hvcnil'⟩
  rw [evalList_nil_inv hvs0] at hvcnil'; injection hvcnil' with hvcnil''; subst hvcnil''
  injection hvcr1' with hvcr1''; subst hvcr1''; injection hvcn' with hvcn''; subst hvcn''
  -- ctypes = [Nat, Pi Nat Nat]
  rcases eval_con_inv hvct with ⟨ctvs, hctvs, hvct'⟩
  rcases evalList_2_inv hctvs with ⟨vt1, vtr1, rfl, hvt1, hvtr1⟩
  rcases eval_global_inv hvt1 with ⟨t1vs, t1d, ht1vs, ht1look, _, ht1body⟩
  rw [hp.l_nat_type] at ht1look; injection ht1look with ht1d; subst ht1d
  rw [evalList_nil_inv ht1vs] at ht1body; cases eval_nat_type_inv hp ht1body
  rcases eval_con_inv hvtr1 with ⟨trvs, htrvs, hvtr1'⟩
  rcases evalList_2_inv htrvs with ⟨vt2, vtnil, rfl, hvt2, hvtnil⟩
  rcases eval_con_inv hvt2 with ⟨pvs, hpvs, hvt2'⟩
  rcases evalList_2_inv hpvs with ⟨vp1, vp2, rfl, hvp1, hvp2⟩
  rcases eval_global_inv hvp1 with ⟨p1vs, p1d, hp1vs, hp1look, _, hp1body⟩
  rw [hp.l_nat_type] at hp1look; injection hp1look with hp1d; subst hp1d
  rw [evalList_nil_inv hp1vs] at hp1body; cases eval_nat_type_inv hp hp1body
  rcases eval_global_inv hvp2 with ⟨p2vs, p2d, hp2vs, hp2look, _, hp2body⟩
  rw [hp.l_nat_type] at hp2look; injection hp2look with hp2d; subst hp2d
  rw [evalList_nil_inv hp2vs] at hp2body; cases eval_nat_type_inv hp hp2body
  injection hvt2' with hvt2''; subst hvt2''
  rcases eval_con_inv hvtnil with ⟨vs0', hvs0', hvtnil'⟩
  rw [evalList_nil_inv hvs0'] at hvtnil'; injection hvtnil' with hvtnil''; subst hvtnil''
  injection hvtr1' with hvtr1''; subst hvtr1''; injection hvct' with hvct''; subst hvct''
  exact eval_enumeration_shape_2_inv hp hbody

/-- **O-LIT-1 (BOOL-SHAPE):** `bool-shape?` returns `(True)` only when `BoolShapeOk` holds. -/
theorem O_LIT_1_bool_shape_sound {p : Prog} (hp : LitProg p) (env : Val)
    (h : Eval p [("env", env)] fn_bool_shape_p.body (Result.val (Val.con "True" []))) :
    BoolShapeOk p env := by
  unfold fn_bool_shape_p at h; dsimp only at h
  rcases eval_letE_inv h with ⟨vb, hvb, hbody⟩
  rcases eval_con_inv hvb with ⟨bvs, hbvs, hvb'⟩
  rcases evalList_2_inv hbvs with ⟨vbn, vbls, rfl, hvbn, hvbls⟩
  rcases eval_con_inv hvbn with ⟨bnvs, hbnvs, hvbn'⟩
  rcases evalList_2_inv hbnvs with ⟨va, vcs, rfl, hva, hvcs⟩
  rcases eval_con_inv hva with ⟨vs0, hvs0, hva'⟩
  rw [evalList_nil_inv hvs0] at hva'; injection hva' with hva''; subst hva''
  have := eval_intList_const (cs := csBool) (fun _ _ => trivial) rfl hvcs; subst this
  injection hvbn' with hvbn''; subst hvbn''
  rcases eval_con_inv hvbls with ⟨vs0', hvs0', hvbls'⟩
  rw [evalList_nil_inv hvs0'] at hvbls'; injection hvbls' with hvbls''; subst hvbls''
  injection hvb' with hvb''; subst hvb''
  rcases eval_global_inv hbody with ⟨vs, d, hvs, hlook, _, hbe⟩
  rw [hp.l_enum_shape] at hlook; injection hlook with hd; subst hd
  rcases evalList_4_inv hvs with ⟨ve, vnm, vcn, vct, rfl, hve, hvnm, hvcn, hvct⟩
  cases eval_var_eq hve rfl
  rcases eval_con_inv hvnm with ⟨nvs, hnvs, hvnm'⟩
  rcases evalList_2_inv hnvs with ⟨na, ncs, rfl, hna, hncs⟩
  rcases eval_con_inv hna with ⟨vs0'', hvs0'', hna'⟩
  rw [evalList_nil_inv hvs0''] at hna'; injection hna' with hna''; subst hna''
  have := eval_intList_const (cs := csBool) (fun _ _ => trivial) rfl hncs; subst this
  injection hvnm' with hvnm''; subst hvnm''
  -- cnames = [Bool.false, Bool.true]
  rcases eval_con_inv hvcn with ⟨cnvs, hcnvs, hvcn'⟩
  rcases evalList_2_inv hcnvs with ⟨vc1, vcr1, rfl, hvc1, hvcr1⟩
  rcases eval_global_inv hvc1 with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
  rw [hp.l_nm2] at hflook; injection hflook with hfd; subst hfd
  rcases evalList_2_inv hfvs with ⟨fa, fb, rfl, hfa, hfb⟩
  have := eval_intList_const (cs := csBool) (fun _ _ => trivial) rfl hfa; subst this
  have := eval_intList_const (cs := csFalse) (fun _ _ => trivial) rfl hfb; subst this
  cases eval_nm2_inv hfbody
  rcases eval_con_inv hvcr1 with ⟨crvs, hcrvs, hvcr1'⟩
  rcases evalList_2_inv hcrvs with ⟨vc2, vcnil, rfl, hvc2, hvcnil⟩
  rcases eval_global_inv hvc2 with ⟨tvs, td, htvs, htlook, _, htbody⟩
  rw [hp.l_nm2] at htlook; injection htlook with htd; subst htd
  rcases evalList_2_inv htvs with ⟨ta, tb, rfl, hta, htb⟩
  have := eval_intList_const (cs := csBool) (fun _ _ => trivial) rfl hta; subst this
  have := eval_intList_const (cs := csTrue) (fun _ _ => trivial) rfl htb; subst this
  cases eval_nm2_inv htbody
  rcases eval_con_inv hvcnil with ⟨vs0''', hvs0''', hvcnil'⟩
  rw [evalList_nil_inv hvs0'''] at hvcnil'; injection hvcnil' with hvcnil''; subst hvcnil''
  injection hvcr1' with hvcr1''; subst hvcr1''; injection hvcn' with hvcn''; subst hvcn''
  -- ctypes = [Bool, Bool]
  rcases eval_con_inv hvct with ⟨ctvs, hctvs, hvct'⟩
  rcases evalList_2_inv hctvs with ⟨vt1, vtr1, rfl, hvt1, hvtr1⟩
  cases eval_var_eq hvt1 rfl
  rcases eval_con_inv hvtr1 with ⟨trvs, htrvs, hvtr1'⟩
  rcases evalList_2_inv htrvs with ⟨vt2, vtnil, rfl, hvt2, hvtnil⟩
  cases eval_var_eq hvt2 rfl
  rcases eval_con_inv hvtnil with ⟨vs04, hvs04, hvtnil'⟩
  rw [evalList_nil_inv hvs04] at hvtnil'; injection hvtnil' with hvtnil''; subst hvtnil''
  injection hvtr1' with hvtr1''; subst hvtr1''; injection hvct' with hvct''; subst hvct''
  exact eval_enumeration_shape_2_inv hp hbe

private theorem eval_list_ctor_shape_true_inv {p : Prog} (hp : LitProg p)
    {env name mk : Val}
    (h : Eval p [("env", env), ("name", name), ("mk", mk)]
      fn_list_ctor_shape_p.body (Result.val (Val.con "True" []))) :
    ∃ cn ck u cty cv ch chint cax cok params body cenv,
      mk = Val.closure params body cenv ∧
      params.length = 1 ∧
      EnvHasConst p env name
        (Val.con "Constant" [cn, ck, encodeValList [u], cty, cv, ch, chint, cax, cok]) ∧
      Eval p (List.zip params [Val.con "Param" [u]] ++ cenv) body (Result.val cty) := by
  unfold fn_list_ctor_shape_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vopt, hvopt, hmopt⟩
  rcases eval_global_inv hvopt with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [hp.l_env_lookup] at hllook; injection hllook with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨ve, vn, rfl, hve, hvn⟩
  cases eval_var_eq hve rfl; cases eval_var_eq hvn rfl
  cases hmopt with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hbc =>
    rcases vargs_1_of_len1 hlen with ⟨c, rfl⟩; subst heq
    rcases eval_matchE_inv hbc with ⟨vup, hvup, hmup⟩
    rcases eval_global_inv hvup with ⟨uvs, ud, huvs, hulook, _, hubody⟩
    rw [hp.l_constant_uparams] at hulook; injection hulook with hud; subst hud
    rcases evalList_1_inv huvs with ⟨vc1, rfl, hvc1⟩; cases eval_var_eq hvc1 rfl
    rcases eval_constant_accessor_inv.2.2.1 hubody with ⟨cn, ck, cty, cv, ch, chint, cax, cok, rfl⟩
    cases hmup with
    | conHit _ _ _ _ _ _ uvargs _ uheq uhlen hbu =>
      rcases vargs_2_of_len2 uhlen with ⟨u, rest, rfl⟩; subst uheq
      rcases eval_and_true_inv hbu with ⟨hrest, hty⟩
      rcases eval_equal_true_inv hrest with ⟨vr1, vr2, hvr1, hvr2, hreq⟩
      cases eval_var_eq hvr1 rfl
      rcases eval_con_inv hvr2 with ⟨vs0, hvs0, hvr2'⟩
      rw [evalList_nil_inv hvs0] at hvr2'; injection hvr2' with hvr2''; subst hvr2''; subst hreq
      rcases eval_equal_true_inv hty with ⟨vt1, vt2, hvt1, hvt2, hteq⟩
      rcases eval_global_inv hvt1 with ⟨tvs, td, htvs, htlook, _, htbody⟩
      rw [hp.l_constant_type] at htlook; injection htlook with htd; subst htd
      rcases evalList_1_inv htvs with ⟨vc2, rfl, hvc2⟩; cases eval_var_eq hvc2 rfl
      rcases eval_constant_accessor_inv.2.2.2.1 htbody with ⟨_, _, _, _, _, _, _, _, hceq⟩
      injection hceq with _ hargs; injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with _ hargs; injection hargs with hcty _; subst hcty; subst hteq
      rcases eval_call_inv hvt2 with ⟨params, body, cenv, cvs, hfn, hcvs, hplen, hcb⟩
      cases eval_var_eq hfn rfl
      rcases evalList_1_inv hcvs with ⟨vp, rfl, hvp⟩
      rcases eval_con_inv hvp with ⟨pvs, hpvs, hvp'⟩
      rcases evalList_1_inv hpvs with ⟨vu, rfl, hvu⟩; cases eval_var_eq hvu rfl
      injection hvp' with hvp''; subst hvp''
      exact ⟨cn, ck, u, cty, cv, ch, chint, cax, cok, params, body, cenv, rfl, hplen, hlbody, hcb⟩
    | conMiss _ _ _ _ _ _ _ _ hmup2 =>
      cases hmup2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hb =>
        rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
        rw [evalList_nil_inv hvs] at hr; simp at hr
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hb =>
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; simp at hr
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

/-- **O-LIT-1 (STR-SHAPE):** `str-shape?` returns `(True)` only when `StrShapeOk` holds. -/
theorem O_LIT_1_str_shape_sound {p : Prog} (hp : LitProg p) (env : Val)
    (h : Eval p [("env", env)] fn_str_shape_p.body (Result.val (Val.con "True" []))) :
    StrShapeOk p env := by
  unfold fn_str_shape_p at h; dsimp only at h
  rcases eval_letE_inv h with ⟨vchar, hvchar, hbody⟩
  rcases eval_con_inv hvchar with ⟨cvs, hcvs, hvchar'⟩
  rcases evalList_2_inv hcvs with ⟨vcn, vcls, rfl, hvcn, hvcls⟩
  rcases eval_con_inv hvcn with ⟨cnvs, hcnvs, hvcn'⟩
  rcases evalList_2_inv hcnvs with ⟨va, vcs, rfl, hva, hvcs⟩
  rcases eval_con_inv hva with ⟨vs0, hvs0, hva'⟩
  rw [evalList_nil_inv hvs0] at hva'; injection hva' with hva''; subst hva''
  have := eval_intList_const (cs := csChar) (fun _ _ => trivial) rfl hvcs; subst this
  injection hvcn' with hvcn''; subst hvcn''
  rcases eval_con_inv hvcls with ⟨vs0', hvs0', hvcls'⟩
  rw [evalList_nil_inv hvs0'] at hvcls'; injection hvcls' with hvcls''; subst hvcls''
  injection hvchar' with hvchar''; subst hvchar''
  rcases eval_and_true_inv hbody with ⟨hnat, hr1⟩
  rcases eval_and_true_inv hr1 with ⟨hchar, hr2⟩
  rcases eval_and_true_inv hr2 with ⟨hofnat, hr3⟩
  rcases eval_and_true_inv hr3 with ⟨hoflist, hr4⟩
  rcases eval_and_true_inv hr4 with ⟨hnil, hcons⟩
  -- 1. nat-shape?
  have hNatOk : NatShapeOk p env := by
    rcases eval_global_inv hnat with ⟨vs, d, hvs, hlook, _, hb⟩
    rw [hp.l_nat_shape] at hlook; injection hlook with hd; subst hd
    rcases evalList_1_inv hvs with ⟨ve, rfl, hve⟩; cases eval_var_eq hve rfl
    exact O_LIT_1_nat_shape_sound hp env hb
  -- 2. Char : Sort 1
  have hCharOk : TypedConstIn p env nameChar type1Val false := by
    rcases eval_global_inv hchar with ⟨vs, d, hvs, hlook, _, hb⟩
    rw [hp.l_typed_constant] at hlook; injection hlook with hd; subst hd
    rcases evalList_4_inv hvs with ⟨ve, vn, vt, vdo, rfl, hve, hvn, hvt, hvdo⟩
    cases eval_var_eq hve rfl
    rcases eval_con_inv hvn with ⟨nvs, hnvs, hvn'⟩
    rcases evalList_2_inv hnvs with ⟨na, ncs, rfl, hna, hncs⟩
    rcases eval_con_inv hna with ⟨vs0, hvs0, hna'⟩
    rw [evalList_nil_inv hvs0] at hna'; injection hna' with hna''; subst hna''
    have := eval_intList_const (cs := csChar) (fun _ _ => trivial) rfl hncs; subst this
    injection hvn' with hvn''; subst hvn''
    rcases eval_global_inv hvt with ⟨t1vs, t1d, ht1vs, ht1look, _, ht1b⟩
    rw [hp.l_type_1] at ht1look; injection ht1look with ht1d; subst ht1d
    rw [evalList_nil_inv ht1vs] at ht1b; cases eval_type_1_inv ht1b
    rcases eval_con_inv hvdo with ⟨vs0', hvs0', hvdo'⟩
    rw [evalList_nil_inv hvs0'] at hvdo'; injection hvdo' with hvdo''; subst hvdo''
    exact eval_typed_constant_true_inv hp (defOnly := false) hb
  -- 3. Char.ofNat : Nat → Char
  have hOfNatOk : TypedConstIn p env nameCharOfNat (Val.con "Pi" [natTypeVal, charTypeVal]) false := by
    rcases eval_global_inv hofnat with ⟨vs, d, hvs, hlook, _, hb⟩
    rw [hp.l_typed_constant] at hlook; injection hlook with hd; subst hd
    rcases evalList_4_inv hvs with ⟨ve, vn, vt, vdo, rfl, hve, hvn, hvt, hvdo⟩
    cases eval_var_eq hve rfl
    rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnb⟩
    rw [hp.l_nm2] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalList_2_inv hnvs with ⟨na, nb, rfl, hna, hnb'⟩
    have := eval_intList_const (cs := csChar) (fun _ _ => trivial) rfl hna; subst this
    have := eval_intList_const (cs := csOfNat) (fun _ _ => trivial) rfl hnb'; subst this
    cases eval_nm2_inv hnb
    rcases eval_con_inv hvt with ⟨pvs, hpvs, hvt'⟩
    rcases evalList_2_inv hpvs with ⟨vp1, vp2, rfl, hvp1, hvp2⟩
    rcases eval_global_inv hvp1 with ⟨ntvs, ntd, hntvs, hntlook, _, hntb⟩
    rw [hp.l_nat_type] at hntlook; injection hntlook with hntd; subst hntd
    rw [evalList_nil_inv hntvs] at hntb; cases eval_nat_type_inv hp hntb
    cases eval_var_eq hvp2 rfl; injection hvt' with hvt''; subst hvt''
    rcases eval_con_inv hvdo with ⟨vs0', hvs0', hvdo'⟩
    rw [evalList_nil_inv hvs0'] at hvdo'; injection hvdo' with hvdo''; subst hvdo''
    exact eval_typed_constant_true_inv hp (defOnly := false) hb
  -- 4. String.ofList : List.{0} Char → String
  have hOfListOk : TypedConstIn p env nameStringOfList
      (Val.con "Pi" [listOfVal (Val.con "Zero" []) charTypeVal, strTypeVal]) false := by
    rcases eval_global_inv hoflist with ⟨vs, d, hvs, hlook, _, hb⟩
    rw [hp.l_typed_constant] at hlook; injection hlook with hd; subst hd
    rcases evalList_4_inv hvs with ⟨ve, vn, vt, vdo, rfl, hve, hvn, hvt, hvdo⟩
    cases eval_var_eq hve rfl
    rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnb⟩
    rw [hp.l_nm2] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalList_2_inv hnvs with ⟨na, nb, rfl, hna, hnb'⟩
    have := eval_intList_const (cs := csString) (fun _ _ => trivial) rfl hna; subst this
    have := eval_intList_const (cs := csOfList) (fun _ _ => trivial) rfl hnb'; subst this
    cases eval_nm2_inv hnb
    rcases eval_con_inv hvt with ⟨pvs, hpvs, hvt'⟩
    rcases evalList_2_inv hpvs with ⟨vp1, vp2, rfl, hvp1, hvp2⟩
    rcases eval_global_inv hvp1 with ⟨lvs, ld, hlvs, hllook, _, hlb⟩
    rw [hp.l_list_of] at hllook; injection hllook with hld; subst hld
    rcases evalList_2_inv hlvs with ⟨vz, vc, rfl, hvz, hvc⟩
    rcases eval_con_inv hvz with ⟨vs0, hvs0, hvz'⟩
    rw [evalList_nil_inv hvs0] at hvz'; injection hvz' with hvz''; subst hvz''
    cases eval_var_eq hvc rfl; cases eval_list_of_inv hlb
    rcases eval_con_inv hvp2 with ⟨svs, hsvs, hvp2'⟩
    rcases evalList_2_inv hsvs with ⟨vsn, vsls, rfl, hvsn, hvsls⟩
    rcases eval_con_inv hvsn with ⟨snvs, hsnvs, hvsn'⟩
    rcases evalList_2_inv hsnvs with ⟨sa, scs, rfl, hsa, hscs⟩
    rcases eval_con_inv hsa with ⟨vs0', hvs0', hsa'⟩
    rw [evalList_nil_inv hvs0'] at hsa'; injection hsa' with hsa''; subst hsa''
    have := eval_intList_const (cs := csString) (fun _ _ => trivial) rfl hscs; subst this
    injection hvsn' with hvsn''; subst hvsn''
    rcases eval_con_inv hvsls with ⟨vs0'', hvs0'', hvsls'⟩
    rw [evalList_nil_inv hvs0''] at hvsls'; injection hvsls' with hvsls''; subst hvsls''
    injection hvp2' with hvp2''; subst hvp2''
    injection hvt' with hvt''; subst hvt''
    rcases eval_con_inv hvdo with ⟨vs0''', hvs0''', hvdo'⟩
    rw [evalList_nil_inv hvs0'''] at hvdo'; injection hvdo' with hvdo''; subst hvdo''
    exact eval_typed_constant_true_inv hp (defOnly := false) hb
  -- 5. List.nil.{u}
  have hNilOk : ∃ cn ck u cv ch chint cax cok,
      EnvHasConst p env nameListNil
        (Val.con "Constant" [cn, ck, encodeValList [u],
          Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
            listOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 0])],
          cv, ch, chint, cax, cok]) := by
    rcases eval_global_inv hnil with ⟨vs, d, hvs, hlook, _, hb⟩
    rw [hp.l_list_ctor_shape] at hlook; injection hlook with hd; subst hd
    rcases evalList_3_inv hvs with ⟨ve, vn, vmk, rfl, hve, hvn, hvmk⟩
    cases eval_var_eq hve rfl
    rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnb⟩
    rw [hp.l_nm2] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalList_2_inv hnvs with ⟨na, nb, rfl, hna, hnb'⟩
    have := eval_intList_const (cs := csList) (fun _ _ => trivial) rfl hna; subst this
    have := eval_intList_const (cs := csNil) (fun _ _ => trivial) rfl hnb'; subst this
    cases eval_nm2_inv hnb
    have hlam := eval_lam_inv hvmk; injection hlam with hmk'; subst hmk'
    rcases eval_list_ctor_shape_true_inv hp hb with
      ⟨cn, ck, u, cty, cv, ch, chint, cax, cok, params, body, cenv, hcl, _, hlookc, hcb⟩
    injection hcl with hpa hbo hce; subst hpa; subst hbo; subst hce
    dsimp only [List.zip, List.append] at hcb
    rcases eval_con_inv hcb with ⟨pvs, hpvs, hcb'⟩
    rcases evalList_2_inv hpvs with ⟨vp1, vp2, rfl, hvp1, hvp2⟩
    rcases eval_con_inv hvp1 with ⟨svs, hsvs, hvp1'⟩
    rcases evalList_1_inv hsvs with ⟨vs1, rfl, hvs1⟩
    rcases eval_con_inv hvs1 with ⟨scvs, hscvs, hvs1'⟩
    rcases evalList_1_inv hscvs with ⟨vu, rfl, hvu⟩; cases eval_var_eq hvu rfl
    injection hvs1' with hvs1''; subst hvs1''; injection hvp1' with hvp1''; subst hvp1''
    rcases eval_global_inv hvp2 with ⟨lvs, ld, hlvs, hllook, _, hlb⟩
    rw [hp.l_list_of] at hllook; injection hllook with hld; subst hld
    rcases evalList_2_inv hlvs with ⟨vu2, vbv, rfl, hvu2, hvbv⟩
    cases eval_var_eq hvu2 rfl
    rcases eval_con_inv hvbv with ⟨bvs, hbvs, hvbv'⟩
    rcases evalList_1_inv hbvs with ⟨bi, rfl, hbi⟩
    have := eval_int_inv hbi; injection this with hbi'; subst hbi'
    injection hvbv' with hvbv''; subst hvbv''
    cases eval_list_of_inv hlb
    injection hcb' with hcty'; subst hcty'
    exact ⟨cn, ck, u, cv, ch, chint, cax, cok, hlookc⟩
  -- 6. List.cons.{u}
  have hConsOk : ∃ cn ck u cv ch chint cax cok,
      EnvHasConst p env nameListCons
        (Val.con "Constant" [cn, ck, encodeValList [u],
          Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
            Val.con "Pi" [Val.con "BVar" [Val.int 0],
              Val.con "Pi" [listOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 1]),
                listOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 2])]]],
          cv, ch, chint, cax, cok]) := by
    rcases eval_global_inv hcons with ⟨vs, d, hvs, hlook, _, hb⟩
    rw [hp.l_list_ctor_shape] at hlook; injection hlook with hd; subst hd
    rcases evalList_3_inv hvs with ⟨ve, vn, vmk, rfl, hve, hvn, hvmk⟩
    cases eval_var_eq hve rfl
    rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnb⟩
    rw [hp.l_nm2] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalList_2_inv hnvs with ⟨na, nb, rfl, hna, hnb'⟩
    have := eval_intList_const (cs := csList) (fun _ _ => trivial) rfl hna; subst this
    have := eval_intList_const (cs := csCons) (fun _ _ => trivial) rfl hnb'; subst this
    cases eval_nm2_inv hnb
    have hlam := eval_lam_inv hvmk; injection hlam with hmk'; subst hmk'
    rcases eval_list_ctor_shape_true_inv hp hb with
      ⟨cn, ck, u, cty, cv, ch, chint, cax, cok, params, body, cenv, hcl, _, hlookc, hcb⟩
    injection hcl with hpa hbo hce; subst hpa; subst hbo; subst hce
    dsimp only [List.zip, List.append] at hcb
    rcases eval_con_inv hcb with ⟨pvs, hpvs, hcb'⟩
    rcases evalList_2_inv hpvs with ⟨vp1, vp2, rfl, hvp1, hvp2⟩
    rcases eval_con_inv hvp1 with ⟨svs, hsvs, hvp1'⟩
    rcases evalList_1_inv hsvs with ⟨vs1, rfl, hvs1⟩
    rcases eval_con_inv hvs1 with ⟨scvs, hscvs, hvs1'⟩
    rcases evalList_1_inv hscvs with ⟨vu, rfl, hvu⟩; cases eval_var_eq hvu rfl
    injection hvs1' with hvs1''; subst hvs1''; injection hvp1' with hvp1''; subst hvp1''
    rcases eval_con_inv hvp2 with ⟨p2vs, hp2vs, hvp2'⟩
    rcases evalList_2_inv hp2vs with ⟨vb0, vp3, rfl, hvb0, hvp3⟩
    rcases eval_con_inv hvb0 with ⟨b0vs, hb0vs, hvb0'⟩
    rcases evalList_1_inv hb0vs with ⟨bi0, rfl, hbi0⟩
    have := eval_int_inv hbi0; injection this with hbi0'; subst hbi0'
    injection hvb0' with hvb0''; subst hvb0''
    rcases eval_con_inv hvp3 with ⟨p3vs, hp3vs, hvp3'⟩
    rcases evalList_2_inv hp3vs with ⟨vl1, vl2, rfl, hvl1, hvl2⟩
    rcases eval_global_inv hvl1 with ⟨l1vs, l1d, hl1vs, hl1look, _, hl1b⟩
    rw [hp.l_list_of] at hl1look; injection hl1look with hl1d; subst hl1d
    rcases evalList_2_inv hl1vs with ⟨vu1, vb1, rfl, hvu1, hvb1⟩
    cases eval_var_eq hvu1 rfl
    rcases eval_con_inv hvb1 with ⟨b1vs, hb1vs, hvb1'⟩
    rcases evalList_1_inv hb1vs with ⟨bi1, rfl, hbi1⟩
    have := eval_int_inv hbi1; injection this with hbi1'; subst hbi1'
    injection hvb1' with hvb1''; subst hvb1''
    cases eval_list_of_inv hl1b
    rcases eval_global_inv hvl2 with ⟨l2vs, l2d, hl2vs, hl2look, _, hl2b⟩
    rw [hp.l_list_of] at hl2look; injection hl2look with hl2d; subst hl2d
    rcases evalList_2_inv hl2vs with ⟨vu2, vb2, rfl, hvu2, hvb2⟩
    cases eval_var_eq hvu2 rfl
    rcases eval_con_inv hvb2 with ⟨b2vs, hb2vs, hvb2'⟩
    rcases evalList_1_inv hb2vs with ⟨bi2, rfl, hbi2⟩
    have := eval_int_inv hbi2; injection this with hbi2'; subst hbi2'
    injection hvb2' with hvb2''; subst hvb2''
    cases eval_list_of_inv hl2b
    injection hvp3' with hvp3''; subst hvp3''
    injection hvp2' with hvp2''; subst hvp2''
    injection hcb' with hcty'; subst hcty'
    exact ⟨cn, ck, u, cv, ch, chint, cax, cok, hlookc⟩
  exact ⟨hNatOk, hCharOk, hOfNatOk, hOfListOk, hNilOk, hConsOk⟩

/-! ### 6. O-LIT-1: Expansion (`nat-lit-expand`, `str-lit-expand`, `char-list`) -/

private theorem closed_charListVal : ∀ (cs : List Val), ClosedExprVal (charListVal cs)
  | [] => ClosedExprVal.app (ClosedExprVal.const _ _) (ClosedExprVal.const _ _)
  | c :: rest =>
      ClosedExprVal.app
        (ClosedExprVal.app
          (ClosedExprVal.app (ClosedExprVal.const _ _) (ClosedExprVal.const _ _))
          (ClosedExprVal.app (ClosedExprVal.const _ _) (ClosedExprVal.natLit c)))
        (closed_charListVal rest)

set_option maxRecDepth 2048 in
private theorem eval_char_list_inv {p : Prog} (hp : LitProg p) :
    ∀ (cs : List Val) (r : Val),
      Eval p [("cs", encodeValList cs)] fn_char_list.body (Result.val r) →
      r = charListVal cs
  | [], r, h => by
      unfold fn_char_list at h; dsimp only at h
      rcases eval_letE_inv h with ⟨vchar, hvchar, hbody⟩
      rcases eval_con_inv hvchar with ⟨cvs, hcvs, hvchar'⟩
      rcases evalList_2_inv hcvs with ⟨vcn, vcls, rfl, hvcn, hvcls⟩
      rcases eval_con_inv hvcn with ⟨cnvs, hcnvs, hvcn'⟩
      rcases evalList_2_inv hcnvs with ⟨va, vcs, rfl, hva, hvcs⟩
      rcases eval_con_inv hva with ⟨vs0, hvs0, hva'⟩
      rw [evalList_nil_inv hvs0] at hva'; injection hva' with hva''; subst hva''
      have := eval_intList_const (cs := csChar) (fun _ _ => trivial) rfl hvcs; subst this
      injection hvcn' with hvcn''; subst hvcn''
      rcases eval_con_inv hvcls with ⟨vs0', hvs0', hvcls'⟩
      rw [evalList_nil_inv hvs0'] at hvcls'; injection hvcls' with hvcls''; subst hvcls''
      injection hvchar' with hvchar''; subst hvchar''
      rcases eval_matchE_inv hbody with ⟨vcs', hvcs', hmcs⟩
      cases eval_var_eq hvcs' rfl
      have hbn := matchClause_con_hit rfl hmcs
      rcases eval_con_inv hbn with ⟨avs, havs, hbn'⟩
      rcases evalList_2_inv havs with ⟨vfn, varg, rfl, hvfn, hvarg⟩
      cases eval_var_eq hvarg rfl
      rcases eval_con_inv hvfn with ⟨fvs, hfvs, hvfn'⟩
      rcases evalList_2_inv hfvs with ⟨vn, vls, rfl, hvn, hvls⟩
      rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnb⟩
      rw [hp.l_nm2] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_2_inv hnvs with ⟨na, nb, rfl, hna, hnb'⟩
      have := eval_intList_const (cs := csList) (fun _ _ => trivial) rfl hna; subst this
      have := eval_intList_const (cs := csNil) (fun _ _ => trivial) rfl hnb'; subst this
      cases eval_nm2_inv hnb
      rcases eval_con_inv hvls with ⟨lvs, hlvs, hvls'⟩
      rcases evalList_2_inv hlvs with ⟨vz, vnil, rfl, hvz, hvnil⟩
      rcases eval_con_inv hvz with ⟨vs0'', hvs0'', hvz'⟩
      rw [evalList_nil_inv hvs0''] at hvz'; injection hvz' with hvz''; subst hvz''
      rcases eval_con_inv hvnil with ⟨vs0''', hvs0''', hvnil'⟩
      rw [evalList_nil_inv hvs0'''] at hvnil'; injection hvnil' with hvnil''; subst hvnil''
      injection hvls' with hvls''; subst hvls''
      injection hvfn' with hvfn''; subst hvfn''
      injection hbn'
  | c :: rest, r, h => by
      unfold fn_char_list at h; dsimp only at h
      rcases eval_letE_inv h with ⟨vchar, hvchar, hbody⟩
      rcases eval_con_inv hvchar with ⟨cvs, hcvs, hvchar'⟩
      rcases evalList_2_inv hcvs with ⟨vcn, vcls, rfl, hvcn, hvcls⟩
      rcases eval_con_inv hvcn with ⟨cnvs, hcnvs, hvcn'⟩
      rcases evalList_2_inv hcnvs with ⟨va, vcs, rfl, hva, hvcs⟩
      rcases eval_con_inv hva with ⟨vs0, hvs0, hva'⟩
      rw [evalList_nil_inv hvs0] at hva'; injection hva' with hva''; subst hva''
      have := eval_intList_const (cs := csChar) (fun _ _ => trivial) rfl hvcs; subst this
      injection hvcn' with hvcn''; subst hvcn''
      rcases eval_con_inv hvcls with ⟨vs0', hvs0', hvcls'⟩
      rw [evalList_nil_inv hvs0'] at hvcls'; injection hvcls' with hvcls''; subst hvcls''
      injection hvchar' with hvchar''; subst hvchar''
      rcases eval_matchE_inv hbody with ⟨vcs', hvcs', hmcs⟩
      cases eval_var_eq hvcs' rfl
      have hm2 := matchClause_con_miss (by decide) hmcs
      have hbc := matchClause_con_hit rfl hm2
      rcases eval_con_inv hbc with ⟨a1vs, ha1vs, hbc'⟩
      rcases evalList_2_inv ha1vs with ⟨va1, vrec, rfl, hva1, hvrec⟩
      rcases eval_global_inv hvrec with ⟨rvs, rd, hrvs, hrlook, _, hrb⟩
      rw [hp.l_char_list] at hrlook; injection hrlook with hrd; subst hrd
      rcases evalList_1_inv hrvs with ⟨vrest, rfl, hvrest⟩; cases eval_var_eq hvrest rfl
      have ih := eval_char_list_inv hp rest _ hrb; subst ih
      rcases eval_con_inv hva1 with ⟨a2vs, ha2vs, hva1'⟩
      rcases evalList_2_inv ha2vs with ⟨va2, vch, rfl, hva2, hvch⟩
      rcases eval_con_inv hva2 with ⟨a3vs, ha3vs, hva2'⟩
      rcases evalList_2_inv ha3vs with ⟨vcons, vchty, rfl, hvcons, hvchty⟩
      cases eval_var_eq hvchty rfl
      rcases eval_con_inv hvcons with ⟨fvs, hfvs, hvcons'⟩
      rcases evalList_2_inv hfvs with ⟨vn, vls, rfl, hvn, hvls⟩
      rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnb⟩
      rw [hp.l_nm2] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_2_inv hnvs with ⟨na, nb, rfl, hna, hnb'⟩
      have := eval_intList_const (cs := csList) (fun _ _ => trivial) rfl hna; subst this
      have := eval_intList_const (cs := csCons) (fun _ _ => trivial) rfl hnb'; subst this
      cases eval_nm2_inv hnb
      rcases eval_con_inv hvls with ⟨lvs, hlvs, hvls'⟩
      rcases evalList_2_inv hlvs with ⟨vz, vnil, rfl, hvz, hvnil⟩
      rcases eval_con_inv hvz with ⟨vs0'', hvs0'', hvz'⟩
      rw [evalList_nil_inv hvs0''] at hvz'; injection hvz' with hvz''; subst hvz''
      rcases eval_con_inv hvnil with ⟨vs0''', hvs0''', hvnil'⟩
      rw [evalList_nil_inv hvs0'''] at hvnil'; injection hvnil' with hvnil''; subst hvnil''
      injection hvls' with hvls''; subst hvls''
      injection hvcons' with hvcons''; subst hvcons''
      injection hva2' with hva2''; subst hva2''
      rcases eval_con_inv hvch with ⟨chvs, hchvs, hvch'⟩
      rcases evalList_2_inv hchvs with ⟨vofn, vnl, rfl, hvofn, hvnl⟩
      rcases eval_con_inv hvofn with ⟨ovs, hovs, hvofn'⟩
      rcases evalList_2_inv hovs with ⟨von, vols, rfl, hvon, hvols⟩
      rcases eval_global_inv hvon with ⟨onvs, ond, honvs, honlook, _, honb⟩
      rw [hp.l_nm2] at honlook; injection honlook with hond; subst hond
      rcases evalList_2_inv honvs with ⟨oa, ob, rfl, hoa, hob⟩
      have := eval_intList_const (cs := csChar) (fun _ _ => trivial) rfl hoa; subst this
      have := eval_intList_const (cs := csOfNat) (fun _ _ => trivial) rfl hob; subst this
      cases eval_nm2_inv honb
      rcases eval_con_inv hvols with ⟨vs04, hvs04, hvols'⟩
      rw [evalList_nil_inv hvs04] at hvols'; injection hvols' with hvols''; subst hvols''
      injection hvofn' with hvofn''; subst hvofn''
      rcases eval_con_inv hvnl with ⟨nlvs, hnlvs, hvnl'⟩
      rcases evalList_1_inv hnlvs with ⟨vc, rfl, hvc⟩; cases eval_var_eq hvc rfl
      injection hvnl' with hvnl''; subst hvnl''
      injection hvch' with hvch''; subst hvch''
      injection hva1' with hva1''; subst hva1''
      injection hbc'

/-- **O-LIT-1 (C-NATLIT):** `nat-lit-expand env n` returns `(Some e)` only when
    `NAT-SHAPE` holds and `e` is the exact 1-step expansion (`Nat.zero` for `0`,
    `Nat.succ (NatLit (n - 1))` for `n > 0`), which is closed and preserves
    the mathematical denotation `natLitDenote`. -/
theorem O_LIT_1_nat_lit_expand_sound {p : Prog} (hp : LitProg p) (env : Val) (n : Nat) (e : Val)
    (h : Eval p [("env", env), ("n", Val.int ↑n)] fn_nat_lit_expand.body
      (Result.val (Val.con "Some" [e]))) :
    NatShapeOk p env ∧ ClosedExprVal e ∧
    match n with
    | 0 => e = natZeroVal ∧ e = natLitDenote 0
    | k + 1 => e = natSuccVal (Val.con "NatLit" [Val.int ↑k]) ∧
               natSuccVal (natLitDenote k) = natLitDenote (k + 1) := by
  unfold fn_nat_lit_expand at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vnot, hvnot, hmnot⟩
  rcases eval_global_inv hvnot with ⟨nvs, nd, hnvs, hnlook, _, hnb⟩
  rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
  rcases evalList_1_inv hnvs with ⟨vns, rfl, hvns⟩
  rcases eval_global_inv hvns with ⟨nsvs, nsd, hnsvs, hnslook, _, hnsb⟩
  rw [hp.l_nat_shape] at hnslook; injection hnslook with hnsd; subst hnsd
  rcases evalList_1_inv hnsvs with ⟨ve, rfl, hve⟩; cases eval_var_eq hve rfl
  rcases eval_not_inv hnb with ⟨hnsT, rfl⟩ | ⟨_, rfl⟩
  · have hm2 := matchClause_con_miss (by decide) hmnot
    have hb := matchClause_con_hit rfl hm2
    have hNatOk := O_LIT_1_nat_shape_sound hp env (hnsT ▸ hnsb)
    rcases eval_matchE_inv hb with ⟨veq, hveq, hmeq⟩
    rcases eval_prim_bin_int hveq with ⟨vn, v0, hvn, hv0, hpr⟩
    cases eval_var_eq hvn rfl
    have := eval_int_inv hv0; injection this with hv0'; subst hv0'
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    cases n with
    | zero =>
      simp only [Int.ofNat_zero, beq_self_eq_true, boolVal, ↓reduceIte] at hmeq
      have hbz := matchClause_con_hit rfl hmeq
      rcases eval_con_inv hbz with ⟨svs, hsvs, hbz'⟩
      rcases evalList_1_inv hsvs with ⟨vz, rfl, hvz⟩
      rcases eval_global_inv hvz with ⟨zvs, zd, hzvs, hzlook, _, hzb⟩
      rw [hp.l_nat_zero] at hzlook; injection hzlook with hzd; subst hzd
      rw [evalList_nil_inv hzvs] at hzb; cases eval_nat_zero_inv hp hzb
      injection hbz' with hbz''; injection hbz'' with _ hbz'''; injection hbz''' with he _; subst he
      exact ⟨hNatOk, ClosedExprVal.const _ _, rfl, rfl⟩
    | succ k =>
      have hne : ((↑(k + 1) : Int) == 0) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      simp only [hne, boolVal, Bool.false_eq_true, ↓reduceIte] at hmeq
      have hm3 := matchClause_con_miss (by decide) hmeq
      have hbs := matchClause_con_hit rfl hm3
      rcases eval_con_inv hbs with ⟨svs, hsvs, hbs'⟩
      rcases evalList_1_inv hsvs with ⟨vs, rfl, hvs⟩
      rcases eval_global_inv hvs with ⟨suvs, sud, hsuvs, hsulook, _, hsub⟩
      rw [hp.l_nat_succ] at hsulook; injection hsulook with hsud; subst hsud
      rcases evalList_1_inv hsuvs with ⟨vnl, rfl, hvnl⟩
      rcases eval_con_inv hvnl with ⟨nlvs, hnlvs, hvnl'⟩
      rcases evalList_1_inv hnlvs with ⟨vsub, rfl, hvsub⟩
      rcases eval_prim_bin_int hvsub with ⟨vn1, v1, hvn1, hv1, hpr2⟩
      cases eval_var_eq hvn1 rfl
      have := eval_int_inv hv1; injection this with hv1'; subst hv1'
      simp only [evalPrim, Result.val.injEq] at hpr2; subst hpr2
      have hsubk : (↑(k + 1) : Int) - 1 = ↑k := by omega
      rw [hsubk] at hvnl'
      injection hvnl' with hvnl''; subst hvnl''
      cases eval_nat_succ_inv hp hsub
      injection hbs' with hbs''; injection hbs'' with _ hbs'''; injection hbs''' with he _; subst he
      exact ⟨hNatOk, ClosedExprVal.app (ClosedExprVal.const _ _) (ClosedExprVal.natLit _), rfl, rfl⟩
  · have hb := matchClause_con_hit rfl hmnot
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; simp at hr

/-- **O-LIT-1 (C-STRLIT):** `str-lit-expand env cs` returns `(Some e)` only when
    `STR-SHAPE` holds and `e = strExpandVal cs` (closed). -/
theorem O_LIT_1_str_lit_expand_sound {p : Prog} (hp : LitProg p) (env : Val) (cs : List Val) (e : Val)
    (h : Eval p [("env", env), ("cs", encodeValList cs)] fn_str_lit_expand.body
      (Result.val (Val.con "Some" [e]))) :
    StrShapeOk p env ∧ ClosedExprVal e ∧ e = strExpandVal cs := by
  unfold fn_str_lit_expand at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vss, hvss, hmss⟩
  rcases eval_global_inv hvss with ⟨svs, sd, hsvs, hslook, _, hsb⟩
  rw [hp.l_str_shape] at hslook; injection hslook with hsd; subst hsd
  rcases evalList_1_inv hsvs with ⟨ve, rfl, hve⟩; cases eval_var_eq hve rfl
  cases hmss with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rw [vargs_nil_of_len0 hlen] at heq; subst heq
    have hStrOk := O_LIT_1_str_shape_sound hp env hsb
    rcases eval_con_inv hb with ⟨ovs, hovs, hb'⟩
    rcases evalList_1_inv hovs with ⟨vapp, rfl, hvapp⟩
    rcases eval_con_inv hvapp with ⟨avs, havs, hvapp'⟩
    rcases evalList_2_inv havs with ⟨vfn, vcl, rfl, hvfn, hvcl⟩
    rcases eval_con_inv hvfn with ⟨fvs, hfvs, hvfn'⟩
    rcases evalList_2_inv hfvs with ⟨vn, vls, rfl, hvn, hvls⟩
    rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnb⟩
    rw [hp.l_nm2] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalList_2_inv hnvs with ⟨na, nb, rfl, hna, hnb'⟩
    have := eval_intList_const (cs := csString) (fun _ _ => trivial) rfl hna; subst this
    have := eval_intList_const (cs := csOfList) (fun _ _ => trivial) rfl hnb'; subst this
    cases eval_nm2_inv hnb
    rcases eval_con_inv hvls with ⟨vs0, hvs0, hvls'⟩
    rw [evalList_nil_inv hvs0] at hvls'; injection hvls' with hvls''; subst hvls''
    injection hvfn' with hvfn''; subst hvfn''
    rcases eval_global_inv hvcl with ⟨clvs, cld, hclvs, hcllook, _, hclb⟩
    rw [hp.l_char_list] at hcllook; injection hcllook with hcld; subst hcld
    rcases evalList_1_inv hclvs with ⟨vcs, rfl, hvcs⟩; cases eval_var_eq hvcs rfl
    cases eval_char_list_inv hp cs _ hclb
    injection hvapp' with hvapp''; subst hvapp''
    injection hb' with hb''; injection hb'' with _ hb'''; injection hb''' with he _; subst he
    exact ⟨hStrOk, ClosedExprVal.app (ClosedExprVal.const _ _) (closed_charListVal cs), rfl⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hb =>
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; simp at hr
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

/-! ### 7. O-LIT-1: Dependencies & `allowed-assumptions` (SPEC §4.8, §9.5) -/

/-- Mathematical specification of `literal-kinds`: 2 if `StrLit` occurs, 1 if `NatLit`
    occurs without `StrLit`, 0 otherwise. -/
def literalKindOf : Val → Int
  | Val.con "NatLit" [_] => 1
  | Val.con "StrLit" [_] => 2
  | Val.con "App" [f, a] => max (literalKindOf f) (literalKindOf a)
  | Val.con "Lam" [d, b] => max (literalKindOf d) (literalKindOf b)
  | Val.con "Pi" [d, b] => max (literalKindOf d) (literalKindOf b)
  | Val.con "Let" [t, v, b] => max (literalKindOf t) (max (literalKindOf v) (literalKindOf b))
  | Val.con "Proj" [_, _, x] => literalKindOf x
  | _ => 0

/-- Clean size-based induction for `literal-kinds` soundness. -/
private def valSize : Val → Nat
  | Val.int _ => 1
  | Val.closure _ _ _ => 1
  | Val.con _ args => 1 + valListSize args
where
  valListSize : List Val → Nat
    | [] => 0
    | x :: xs => valSize x + valListSize xs

private theorem eval_literal_kinds_sound {p : Prog} (hp : LitProg p) :
    ∀ (sz : Nat) (e r : Val), valSize e ≤ sz →
      Eval p [("e", e)] fn_literal_kinds.body (Result.val r) →
      r = Val.int (literalKindOf e)
  | 0, e, _, hsz, _ => by
      cases e <;> simp [valSize] at hsz
  | sz + 1, e, r, hsz, h => by
      unfold fn_literal_kinds at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
      cases eval_var_eq hve rfl
      cases hme with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_1_of_len1 hlen with ⟨n, rfl⟩; subst heq
        have := eval_int_inv hb; injection this
      | conMiss _ _ _ _ _ _ _ hmiss1 hm2 =>
        cases hm2 with
        | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_1_of_len1 hlen with ⟨cs, rfl⟩; subst heq
          have := eval_int_inv hb; injection this
        | conMiss _ _ _ _ _ _ _ hmiss2 hm3 =>
          cases hm3 with
          | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
            rcases vargs_2_of_len2 hlen with ⟨f, a, rfl⟩; subst heq
            rcases eval_global_inv hb with ⟨mvs, md, hmvs, hmlook, _, hmb⟩
            rw [hp.l_int_max] at hmlook; injection hmlook with hmd; subst hmd
            rcases evalList_2_inv hmvs with ⟨vf, va, rfl, hvf, hva⟩
            rcases eval_global_inv hvf with ⟨fvs, fd, hfvs, hflook, _, hfb⟩
            rw [hp.l_literal_kinds] at hflook; injection hflook with hfd; subst hfd
            rcases evalList_1_inv hfvs with ⟨vf', rfl, hvf'⟩; cases eval_var_eq hvf' rfl
            rcases eval_global_inv hva with ⟨avs, ad, havs, halook, _, hab⟩
            rw [hp.l_literal_kinds] at halook; injection halook with had; subst had
            rcases evalList_1_inv havs with ⟨va', rfl, hva'⟩; cases eval_var_eq hva' rfl
            simp only [valSize, valSize.valListSize, Nat.add_zero] at hsz
            have hf := eval_literal_kinds_sound hp sz f _ (by omega) hfb; subst hf
            have ha := eval_literal_kinds_sound hp sz a _ (by omega) hab; subst ha
            exact eval_int_max_inv hmb
          | conMiss _ _ _ _ _ _ _ hmiss3 hm4 =>
            cases hm4 with
            | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
              rcases vargs_2_of_len2 hlen with ⟨d, b, rfl⟩; subst heq
              rcases eval_global_inv hb with ⟨mvs, md, hmvs, hmlook, _, hmb⟩
              rw [hp.l_int_max] at hmlook; injection hmlook with hmd; subst hmd
              rcases evalList_2_inv hmvs with ⟨vd, vb, rfl, hvd, hvb⟩
              rcases eval_global_inv hvd with ⟨dvs, dd, hdvs, hdlook, _, hdb⟩
              rw [hp.l_literal_kinds] at hdlook; injection hdlook with hdd; subst hdd
              rcases evalList_1_inv hdvs with ⟨vd', rfl, hvd'⟩; cases eval_var_eq hvd' rfl
              rcases eval_global_inv hvb with ⟨bvs, bd, hbvs, hblook, _, hbb⟩
              rw [hp.l_literal_kinds] at hblook; injection hblook with hbd; subst hbd
              rcases evalList_1_inv hbvs with ⟨vb', rfl, hvb'⟩; cases eval_var_eq hvb' rfl
              simp only [valSize, valSize.valListSize, Nat.add_zero] at hsz
              have hd' := eval_literal_kinds_sound hp sz d _ (by omega) hdb; subst hd'
              have hb' := eval_literal_kinds_sound hp sz b _ (by omega) hbb; subst hb'
              exact eval_int_max_inv hmb
            | conMiss _ _ _ _ _ _ _ hmiss4 hm5 =>
              cases hm5 with
              | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
                rcases vargs_2_of_len2 hlen with ⟨d, b, rfl⟩; subst heq
                rcases eval_global_inv hb with ⟨mvs, md, hmvs, hmlook, _, hmb⟩
                rw [hp.l_int_max] at hmlook; injection hmlook with hmd; subst hmd
                rcases evalList_2_inv hmvs with ⟨vd, vb, rfl, hvd, hvb⟩
                rcases eval_global_inv hvd with ⟨dvs, dd, hdvs, hdlook, _, hdb⟩
                rw [hp.l_literal_kinds] at hdlook; injection hdlook with hdd; subst hdd
                rcases evalList_1_inv hdvs with ⟨vd', rfl, hvd'⟩; cases eval_var_eq hvd' rfl
                rcases eval_global_inv hvb with ⟨bvs, bd, hbvs, hblook, _, hbb⟩
                rw [hp.l_literal_kinds] at hblook; injection hblook with hbd; subst hbd
                rcases evalList_1_inv hbvs with ⟨vb', rfl, hvb'⟩; cases eval_var_eq hvb' rfl
                simp only [valSize, valSize.valListSize, Nat.add_zero] at hsz
                have hd' := eval_literal_kinds_sound hp sz d _ (by omega) hdb; subst hd'
                have hb' := eval_literal_kinds_sound hp sz b _ (by omega) hbb; subst hb'
                exact eval_int_max_inv hmb
              | conMiss _ _ _ _ _ _ _ hmiss5 hm6 =>
                cases hm6 with
                | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
                  rcases vargs_3_of_len3 hlen with ⟨t, v, b, rfl⟩; subst heq
                  rcases eval_global_inv hb with ⟨m1vs, m1d, hm1vs, hm1look, _, hm1b⟩
                  rw [hp.l_int_max] at hm1look; injection hm1look with hm1d; subst hm1d
                  rcases evalList_2_inv hm1vs with ⟨vt, vm2, rfl, hvt, hvm2⟩
                  rcases eval_global_inv hvt with ⟨tvs, td, htvs, htlook, _, htb⟩
                  rw [hp.l_literal_kinds] at htlook; injection htlook with htd; subst htd
                  rcases evalList_1_inv htvs with ⟨vt', rfl, hvt'⟩; cases eval_var_eq hvt' rfl
                  rcases eval_global_inv hvm2 with ⟨m2vs, m2d, hm2vs, hm2look, _, hm2b⟩
                  rw [hp.l_int_max] at hm2look; injection hm2look with hm2d; subst hm2d
                  rcases evalList_2_inv hm2vs with ⟨vv, vb, rfl, hvv, hvb⟩
                  rcases eval_global_inv hvv with ⟨vvs, vd, hvvs, hvlook, _, hvb'⟩
                  rw [hp.l_literal_kinds] at hvlook; injection hvlook with hvd; subst hvd
                  rcases evalList_1_inv hvvs with ⟨vv', rfl, hvv'⟩; cases eval_var_eq hvv' rfl
                  rcases eval_global_inv hvb with ⟨bvs, bd, hbvs, hblook, _, hbb⟩
                  rw [hp.l_literal_kinds] at hblook; injection hblook with hbd; subst hbd
                  rcases evalList_1_inv hbvs with ⟨vb', rfl, hvb''⟩; cases eval_var_eq hvb'' rfl
                  simp only [valSize, valSize.valListSize, Nat.add_zero] at hsz
                  have ht' := eval_literal_kinds_sound hp sz t _ (by omega) htb; subst ht'
                  have hv' := eval_literal_kinds_sound hp sz v _ (by omega) hvb'; subst hv'
                  have hb' := eval_literal_kinds_sound hp sz b _ (by omega) hbb; subst hb'
                  have hm2' := eval_int_max_inv hm2b; subst hm2'
                  exact eval_int_max_inv hm1b
                | conMiss _ _ _ _ _ _ _ hmiss6 hm7 =>
                  cases hm7 with
                  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
                    rcases vargs_3_of_len3 hlen with ⟨sn, i, x, rfl⟩; subst heq
                    rcases eval_global_inv hb with ⟨xvs, xd, hxvs, hxlook, _, hxb⟩
                    rw [hp.l_literal_kinds] at hxlook; injection hxlook with hxd; subst hxd
                    rcases evalList_1_inv hxvs with ⟨vx, rfl, hvx⟩; cases eval_var_eq hvx rfl
                    simp only [valSize, valSize.valListSize, Nat.add_zero] at hsz
                    exact eval_literal_kinds_sound hp sz x _ (by omega) hxb
                  | conMiss _ _ _ _ _ _ _ hmiss7 hm8 =>
                    have hbd := matchClause_default_inv hm8
                    have hr := eval_int_inv hbd; injection hr with hr'; subst hr'
                    have hzero : literalKindOf e = 0 := by
                      unfold literalKindOf
                      split
                      · exact absurd rfl (hmiss1 _ rfl)
                      · exact absurd rfl (hmiss2 _ rfl)
                      · exact absurd rfl (hmiss3 _ rfl)
                      · exact absurd rfl (hmiss4 _ rfl)
                      · exact absurd rfl (hmiss5 _ rfl)
                      · exact absurd rfl (hmiss6 _ rfl)
                      · exact absurd rfl (hmiss7 _ rfl)
                      · rfl
                    rw [hzero]

/-- **O-LIT-1 (Dependencies & A-EXT `allowed-assumptions`):**
    1. `literal-kinds e` computes the exact literal classification `literalKindOf e`.
    2. `allowed-assumptions env acc` leaves `acc` unchanged when `env-mode` is not
       `NatAssume`, and folds `insert-all xs acc` when `env-mode` is `(NatAssume xs)`. -/
theorem O_LIT_1_expr_dependencies_sound {p : Prog} (hp : LitProg p) :
    (∀ (e r : Val),
      Eval p [("e", e)] fn_literal_kinds.body (Result.val r) →
      r = Val.int (literalKindOf e)) ∧
    (∀ (env acc r : Val),
      Eval p [("env", env), ("acc", acc)] fn_allowed_assumptions.body (Result.val r) →
      (∃ xs, Eval p [("env", env)] fn_env_mode.body (Result.val (Val.con "NatAssume" [xs])) ∧
        Eval p [("xs", xs), ("acc", acc)] fn_insert_all.body (Result.val r)) ∨
      ((∀ xs, ¬Eval p [("env", env)] fn_env_mode.body (Result.val (Val.con "NatAssume" [xs]))) ∧
        r = acc)) := by
  refine ⟨fun e r h => eval_literal_kinds_sound hp (valSize e) e r (Nat.le_refl _) h, ?_⟩
  intro env acc r h
  unfold fn_allowed_assumptions at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vm, hvm, hmm⟩
  rcases eval_global_inv hvm with ⟨mvs, md, hmvs, hmlook, _, hmb⟩
  rw [hp.l_env_mode] at hmlook; injection hmlook with hmd; subst hmd
  rcases evalList_1_inv hmvs with ⟨ve, rfl, hve⟩; cases eval_var_eq hve rfl
  cases hmm with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rcases vargs_1_of_len1 hlen with ⟨xs, rfl⟩; subst heq
    rcases eval_global_inv hb with ⟨ivs, id_, hivs, hilook, _, hib⟩
    rw [hp.l_insert_all] at hilook; injection hilook with hid; subst hid
    rcases evalList_2_inv hivs with ⟨vxs, vacc, rfl, hvxs, hvacc⟩
    cases eval_var_eq hvxs rfl; cases eval_var_eq hvacc rfl
    exact Or.inl ⟨xs, hmb, hib⟩
  | conMiss _ _ _ _ _ _ _ hmiss hm2 =>
    have hbd := matchClause_default_inv hm2
    have := eval_var_eq hbd rfl; subst this
    refine Or.inr ⟨?_, rfl⟩
    intro xs hna
    have hdet := eval_det hmb hna
    injection hdet with hvm'
    exact absurd rfl (hmiss [xs] hvm')

/-! ### 8. O-LIT-2: Arithmetic & bitwise helper soundness (`kernel/literal.kc`) -/

/-- Chain of `(k, 2^k)` pairs produced by `square-powers`: `PowChain B pows` means
    `B = 2` for `[]`, and `B = pk * pk` with `pk = 2^k` and `PowChain pk rest` for `(k, pk) :: rest`. -/
inductive PowChain : Nat → Val → Prop where
  | nil : PowChain 2 (Val.con "Nil" [])
  | cons {k pk : Nat} {rest : Val} :
      pk = 2 ^ k → PowChain pk rest →
      PowChain (pk * pk) (Val.con "Cons" [Val.con "MkPair" [Val.int ↑k, Val.int ↑pk], rest])

private theorem pow_two_pos (k : Nat) : 0 < 2 ^ k := Nat.two_pow_pos k

private theorem pow_chain_pos {B : Nat} {pows : Val} (h : PowChain B pows) : 0 < B := by
  cases h with
  | nil => omega
  | cons hpk _ => rw [hpk]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)

/-- Soundness of `square-powers`: given `PowChain pk acc` and `pk = 2^k` (`pk ≥ 2`),
    if `square-powers a k pk acc ⇓ res`, then there exists `B` with `a < B` and `PowChain B res`. -/
private theorem eval_square_powers_ok {p : Prog} (hp : LitProg p) :
    ∀ (fuel : Nat) (a k pk : Nat) (acc res : Val),
      a + 1 ≤ pk + fuel →
      pk = 2 ^ k → 2 ≤ pk → PowChain pk acc →
      Eval p [("a", Val.int ↑a), ("k", Val.int ↑k), ("pk", Val.int ↑pk), ("acc", acc)]
        fn_square_powers.body (Result.val res) →
      ∃ B : Nat, a < B ∧ PowChain B res
  | 0, a, _, pk, acc, res, hfuel, _, _, hch, h => by
      have halt : (a : Int) < (pk : Int) := by omega
      unfold fn_square_powers at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
      rcases eval_prim_bin_int hvc with ⟨va, vpk, hva, hvpk, hpr⟩
      cases eval_var_eq hva rfl; cases eval_var_eq hvpk rfl
      simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
      simp only [boolVal, halt] at hmc
      have hb := matchClause_con_hit rfl hmc
      cases eval_var_eq hb rfl
      exact ⟨pk, by omega, hch⟩
  | fuel + 1, a, k, pk, acc, res, hfuel, hpk, hpk2, hch, h => by
      unfold fn_square_powers at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
      rcases eval_prim_bin_int hvc with ⟨va, vpk, hva, hvpk, hpr⟩
      cases eval_var_eq hva rfl; cases eval_var_eq hvpk rfl
      simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
      by_cases halt : (a : Int) < (pk : Int)
      · simp only [boolVal, halt] at hmc
        have hb := matchClause_con_hit rfl hmc
        cases eval_var_eq hb rfl
        exact ⟨pk, by omega, hch⟩
      · simp only [boolVal, halt] at hmc
        have hm2 := matchClause_con_miss (by decide) hmc
        have hb := matchClause_con_hit rfl hm2
        rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [hp.l_square_powers] at hglook; injection hglook with hgd; subst hgd
        rcases evalList_4_inv hgvs with ⟨va', vk2, vpk2, vacc2, rfl, hva', hvk2, hvpk2, hvacc2⟩
        cases eval_var_eq hva' rfl
        rcases eval_prim_bin_int hvk2 with ⟨v2, vk, hv2, hvk, hpr2⟩
        have := eval_int_inv hv2; injection this with hv2'; subst hv2'
        cases eval_var_eq hvk rfl; simp only [evalPrim, Result.val.injEq] at hpr2; subst hpr2
        rcases eval_prim_bin_int hvpk2 with ⟨vp1, vp2, hvp1, hvp2, hpr3⟩
        cases eval_var_eq hvp1 rfl; cases eval_var_eq hvp2 rfl
        simp only [evalPrim, Result.val.injEq] at hpr3; subst hpr3
        rcases eval_con_inv hvacc2 with ⟨cvs, hcvs, hvacc2'⟩
        rcases evalList_2_inv hcvs with ⟨vpr, vacc', rfl, hvpr, hvacc'⟩
        cases eval_var_eq hvacc' rfl
        rcases eval_con_inv hvpr with ⟨pvs, hpvs, hvpr'⟩
        rcases evalList_2_inv hpvs with ⟨vk', vpk', rfl, hvk', hvpk'⟩
        cases eval_var_eq hvk' rfl; cases eval_var_eq hvpk' rfl
        injection hvpr' with hvpr''; subst hvpr''
        injection hvacc2' with hvacc2''; subst hvacc2''
        have h2k : (2 : Int) * ↑k = ↑(2 * k) := by omega
        have hpkpk : (↑pk : Int) * ↑pk = ↑(pk * pk) := (Int.natCast_mul pk pk).symm
        rw [h2k, hpkpk] at hgbody
        have hpk_sq : pk * pk = 2 ^ (2 * k) := by rw [hpk, ← Nat.pow_add, Nat.two_mul]
        have hgrow : pk + 1 ≤ pk * pk := by
          have : 2 * pk ≤ pk * pk := Nat.mul_le_mul_right pk hpk2
          omega
        exact eval_square_powers_ok hp fuel a (2 * k) (pk * pk) _ res
          (by omega) hpk_sq (by omega) (PowChain.cons hpk hch) hgbody

/-- Soundness of `bit-length-down`: given `PowChain B pows` and `1 ≤ x < B`,
    `bit-length-down x pows acc` returns `acc + L` where `2^(L-1) ≤ x < 2^L` and `1 ≤ L`. -/
private theorem eval_bit_length_down_ok {p : Prog} (hp : LitProg p) :
    ∀ {B : Nat} {pows : Val}, PowChain B pows →
      ∀ (x acc : Nat) (r : Val), 1 ≤ x → x < B →
        Eval p [("x", Val.int ↑x), ("pows", pows), ("acc", Val.int ↑acc)]
          fn_bit_length_down.body (Result.val r) →
        ∃ L : Nat, r = Val.int ↑(acc + L) ∧ 1 ≤ L ∧ 2 ^ (L - 1) ≤ x ∧ x < 2 ^ L := by
  intro B pows hch
  induction hch with
  | nil =>
    intro x acc r hx1 hx2 h
    unfold fn_bit_length_down at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vp, hvp, hmp⟩; cases eval_var_eq hvp rfl
    have hb := matchClause_con_hit rfl hmp
    rcases eval_prim_bin_int hb with ⟨va, v1, hva, hv1, hpr⟩
    cases eval_var_eq hva rfl
    have := eval_int_inv hv1; injection this with hv1'; subst hv1'
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    exact ⟨1, rfl, by omega, by omega, by omega⟩
  | @cons k pk rest hpk hrest ih =>
    intro x acc r hx1 hxB h
    unfold fn_bit_length_down at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vp, hvp, hmp⟩; cases eval_var_eq hvp rfl
    have hmp2 := matchClause_con_miss (by decide) hmp
    have hbc := matchClause_con_hit rfl hmp2
    rcases eval_matchE_inv hbc with ⟨vpr, hvpr, hmpr⟩; cases eval_var_eq hvpr rfl
    have hbp := matchClause_con_hit rfl hmpr
    rcases eval_matchE_inv hbp with ⟨vc, hvc, hmc⟩
    rcases eval_prim_bin_int hvc with ⟨vx, vpk, hvx, hvpk, hpr⟩
    cases eval_var_eq hvx rfl; cases eval_var_eq hvpk rfl
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    by_cases hlt : (x : Int) < (pk : Int)
    · simp only [boolVal, hlt] at hmc
      have hbt := matchClause_con_hit rfl hmc
      rcases eval_global_inv hbt with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_bit_length_down] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_3_inv hgvs with ⟨vx', vr', va', rfl, hvx', hvr', hva'⟩
      cases eval_var_eq hvx' rfl; cases eval_var_eq hvr' rfl; cases eval_var_eq hva' rfl
      exact ih x acc r hx1 (by omega) hgbody
    · simp only [boolVal, hlt] at hmc
      have hmc2 := matchClause_con_miss (by decide) hmc
      have hbf := matchClause_con_hit rfl hmc2
      rcases eval_global_inv hbf with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_bit_length_down] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_3_inv hgvs with ⟨vdiv, vr', vadd, rfl, hvdiv, hvr', hvadd⟩
      cases eval_var_eq hvr' rfl
      rcases eval_prim_bin_int hvdiv with ⟨vx1, vpk1, hvx1, hvpk1, hprd⟩
      cases eval_var_eq hvx1 rfl; cases eval_var_eq hvpk1 rfl
      have hpkpos : 0 < pk := by rw [hpk]; exact Nat.two_pow_pos k
      have hpkne : ((pk : Int) == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [evalPrim, hpkne, Bool.false_eq_true, ↓reduceIte, Result.val.injEq] at hprd
      subst hprd
      rcases eval_prim_bin_int hvadd with ⟨va1, vk1, hva1, hvk1, hpra⟩
      cases eval_var_eq hva1 rfl; cases eval_var_eq hvk1 rfl
      simp only [evalPrim, Result.val.injEq] at hpra; subst hpra
      have hed : Int.ediv (↑x) (↑pk) = ↑(x / pk) := (Int.natCast_ediv x pk).symm
      have hadd' : (↑acc : Int) + ↑k = ↑(acc + k) := by omega
      rw [hed, hadd'] at hgbody
      have hq1 : 1 ≤ x / pk := Nat.div_pos (by omega) hpkpos
      have hqlt : x / pk < pk := Nat.div_lt_of_lt_mul hxB
      rcases ih (x / pk) (acc + k) r hq1 hqlt hgbody with ⟨L', hr, hL'1, hlo, hhi⟩
      refine ⟨k + L', ?_, by omega, ?_, ?_⟩
      · rw [hr]; congr 1; omega
      · have h1 : 2 ^ (k + L' - 1) = 2 ^ (L' - 1) * 2 ^ k := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [h1, ← hpk]
        calc 2 ^ (L' - 1) * pk ≤ (x / pk) * pk := Nat.mul_le_mul_right pk hlo
          _ ≤ x := Nat.div_mul_le_self x pk
      · have h2 : 2 ^ (k + L') = 2 ^ L' * 2 ^ k := by rw [← Nat.pow_add, Nat.add_comm]
        rw [h2, ← hpk]
        exact (Nat.div_lt_iff_lt_mul hpkpos).mp hhi

/-- Soundness of `bit-length`: `bit-length 0 = 0`, and for `a ≥ 1`, `bit-length a = L`
    with `2^(L-1) ≤ a < 2^L` (hence `a / 2^b = 0 ↔ L ≤ b`). -/
private theorem eval_bit_length_ok {p : Prog} (hp : LitProg p) (a : Nat) (r : Val)
    (h : Eval p [("a", Val.int ↑a)] fn_bit_length.body (Result.val r)) :
    ∃ L : Nat, r = Val.int ↑L ∧ (a = 0 → L = 0) ∧ (1 ≤ a → 1 ≤ L ∧ 2 ^ (L - 1) ≤ a ∧ a < 2 ^ L) := by
  unfold fn_bit_length at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
  rcases eval_prim_bin_int hvc with ⟨va, v1, hva, hv1, hpr⟩
  cases eval_var_eq hva rfl
  have := eval_int_inv hv1; injection this with hv1'; subst hv1'
  simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
  cases a with
  | zero =>
    have hlt : ((0 : Nat) : Int) < 1 := by omega
    simp only [boolVal, hlt] at hmc
    have hb := matchClause_con_hit rfl hmc
    have := eval_int_inv hb; injection this with hr; subst hr
    exact ⟨0, rfl, fun _ => rfl, fun h1 => by omega⟩
  | succ a' =>
    have hlt : ¬(((a' + 1 : Nat) : Int) < 1) := by omega
    simp only [boolVal, hlt] at hmc
    have hm2 := matchClause_con_miss (by decide) hmc
    have hb := matchClause_con_hit rfl hm2
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_bit_length_down] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_3_inv hgvs with ⟨va', vpows, v0, rfl, hva', hvpows, hv0⟩
    cases eval_var_eq hva' rfl
    have := eval_int_inv hv0; injection this with hv0'; subst hv0'
    rcases eval_global_inv hvpows with ⟨svs, sd, hsvs, hslook, _, hsbody⟩
    rw [hp.l_square_powers] at hslook; injection hslook with hsd; subst hsd
    rcases evalList_4_inv hsvs with ⟨sa, s1, s2, snil, rfl, hsa, hs1, hs2, hsnil⟩
    cases eval_var_eq hsa rfl
    have := eval_int_inv hs1; injection this with hs1'; subst hs1'
    have := eval_int_inv hs2; injection this with hs2'; subst hs2'
    rcases eval_con_inv hsnil with ⟨vs0, hvs0, hsnil'⟩
    rw [evalList_nil_inv hvs0] at hsnil'; injection hsnil' with hsnil''; subst hsnil''
    rcases eval_square_powers_ok hp (a' + 1) (a' + 1) 1 2 (Val.con "Nil" []) vpows
      (by omega) rfl (by omega) PowChain.nil hsbody with ⟨B, haB, hchB⟩
    rcases eval_bit_length_down_ok hp hchB (a' + 1) 0 r (by omega) haB hgbody with
      ⟨L, hr, hL1, hlo, hhi⟩
    simp only [Nat.zero_add] at hr
    exact ⟨L, hr, fun h0 => by omega, fun _ => ⟨hL1, hlo, hhi⟩⟩

/-- Soundness of `nat-pow`: `nat-pow a b ⇓ a ^ b` for all `a b : Nat`. -/
theorem eval_nat_pow_ok {p : Prog} (hp : LitProg p) :
    ∀ (b a : Nat) (r : Val),
      Eval p [("a", Val.int ↑a), ("b", Val.int ↑b)] fn_nat_pow.body (Result.val r) →
      r = Val.int ↑(a ^ b) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a r h
    unfold fn_nat_pow at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
    rcases eval_prim_bin_int hvc with ⟨vb, v0, hvb, hv0, hpr⟩
    cases eval_var_eq hvb rfl
    have := eval_int_inv hv0; injection this with hv0'; subst hv0'
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    cases b with
    | zero =>
      simp only [Int.ofNat_zero, beq_self_eq_true, boolVal, ↓reduceIte] at hmc
      have hb := matchClause_con_hit rfl hmc
      have := eval_int_inv hb; injection this
    | succ b' =>
      have hne : ((↑(b' + 1) : Int) == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [hne, boolVal, Bool.false_eq_true, ↓reduceIte] at hmc
      have hm2 := matchClause_con_miss (by decide) hmc
      have hb := matchClause_con_hit rfl hm2
      rcases eval_letE_inv hb with ⟨vh, hvh, hbody⟩
      rcases eval_global_inv hvh with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_nat_pow] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨va', vdiv, rfl, hva', hvdiv⟩
      cases eval_var_eq hva' rfl
      rcases eval_prim_bin_int hvdiv with ⟨vb1, v2, hvb1, hv2, hprd⟩
      cases eval_var_eq hvb1 rfl
      have := eval_int_inv hv2; injection this with hv2'; subst hv2'
      have h2ne : ((2 : Int) == 0) = false := by decide
      simp only [evalPrim, h2ne, Bool.false_eq_true, ↓reduceIte, Result.val.injEq] at hprd
      subst hprd
      have hed : Int.ediv (↑(b' + 1)) (2 : Int) = ↑((b' + 1) / 2) := rfl
      rw [hed] at hgbody
      have hlt : (b' + 1) / 2 < b' + 1 := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih ((b' + 1) / 2) hlt a vh hgbody; subst hrec
      rcases eval_matchE_inv hbody with ⟨vmc, hvmc, hmmc⟩
      rcases eval_prim_bin_int hvmc with ⟨vmod, v0', hvmod, hv0', hprm⟩
      have := eval_int_inv hv0'; injection this with hv0''; subst hv0''
      rcases eval_prim_bin_int hvmod with ⟨vb2, v2', hvb2, hv2', hprmod⟩
      cases eval_var_eq hvb2 rfl
      have := eval_int_inv hv2'; injection this with hv2''; subst hv2''
      have h2ne : ((2 : Int) == 0) = false := by decide
      simp only [evalPrim, h2ne, Bool.false_eq_true, ↓reduceIte, Result.val.injEq] at hprmod
      subst hprmod
      have hem : Int.emod (↑(b' + 1)) (2 : Int) = ↑((b' + 1) % 2) := rfl
      rw [hem] at hprm
      simp only [evalPrim, Result.val.injEq] at hprm; subst hprm
      by_cases heven : (b' + 1) % 2 = 0
      · have hbe : ((↑((b' + 1) % 2) : Int) == 0) = true := by simp [heven]
        simp only [hbe, boolVal, ↓reduceIte] at hmmc
        have hbt := matchClause_con_hit rfl hmmc
        rcases eval_prim_bin_int hbt with ⟨vh1, vh2, hvh1, hvh2, hprmul⟩
        cases eval_var_eq hvh1 rfl; cases eval_var_eq hvh2 rfl
        simp only [evalPrim, Result.val.injEq] at hprmul; subst hprmul
        congr 1
        rw [← Int.natCast_mul, ← Nat.pow_add]
        have : (b' + 1) / 2 + (b' + 1) / 2 = b' + 1 := by omega
        rw [this]
      · have hbe : ((↑((b' + 1) % 2) : Int) == 0) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp only [hbe, boolVal, Bool.false_eq_true, ↓reduceIte] at hmmc
        have hmmc2 := matchClause_con_miss (by decide) hmmc
        have hbf := matchClause_con_hit rfl hmmc2
        rcases eval_prim_bin_int hbf with ⟨va2, vhh, hva2, hvhh, hpr1⟩
        cases eval_var_eq hva2 rfl
        rcases eval_prim_bin_int hvhh with ⟨vh1, vh2, hvh1, hvh2, hpr2⟩
        cases eval_var_eq hvh1 rfl; cases eval_var_eq hvh2 rfl
        simp only [evalPrim, Result.val.injEq] at hpr2; subst hpr2
        simp only [evalPrim, Result.val.injEq] at hpr1; subst hpr1
        congr 1
        rw [← Int.natCast_mul, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_succ']
        have : ((b' + 1) / 2 + (b' + 1) / 2).succ = b' + 1 := by omega
        rw [this]

/-- Soundness of `nat-gcd`: `nat-gcd a b ⇓ Nat.gcd a b` for all `a b : Nat`. -/
private theorem eval_nat_gcd_ok {p : Prog} (hp : LitProg p) :
    ∀ (b a : Nat) (r : Val),
      Eval p [("a", Val.int ↑a), ("b", Val.int ↑b)] fn_nat_gcd.body (Result.val r) →
      r = Val.int ↑(Nat.gcd a b) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a r h
    unfold fn_nat_gcd at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
    rcases eval_prim_bin_int hvc with ⟨vb, v0, hvb, hv0, hpr⟩
    cases eval_var_eq hvb rfl
    have := eval_int_inv hv0; injection this with hv0'; subst hv0'
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    cases b with
    | zero =>
      simp only [Int.ofNat_zero, beq_self_eq_true, boolVal, ↓reduceIte] at hmc
      have hb := matchClause_con_hit rfl hmc
      cases eval_var_eq hb rfl
      simp [Nat.gcd_zero_right]
    | succ b' =>
      have hne : ((↑(b' + 1) : Int) == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [hne, boolVal, Bool.false_eq_true, ↓reduceIte] at hmc
      have hm2 := matchClause_con_miss (by decide) hmc
      have hb := matchClause_con_hit rfl hm2
      rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_nat_gcd] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨vb', vmod, rfl, hvb', hvmod⟩
      cases eval_var_eq hvb' rfl
      rcases eval_prim_bin_int hvmod with ⟨va1, vb1, hva1, hvb1, hprm⟩
      cases eval_var_eq hva1 rfl; cases eval_var_eq hvb1 rfl
      simp only [evalPrim, hne, Bool.false_eq_true, ↓reduceIte, Result.val.injEq] at hprm
      subst hprm
      have hem : Int.emod (↑a) (↑(b' + 1)) = ↑(a % (b' + 1)) := rfl
      rw [hem] at hgbody
      have hlt : a % (b' + 1) < b' + 1 := Nat.mod_lt a (by omega)
      have hrec := ih (a % (b' + 1)) hlt (b' + 1) r hgbody
      rw [hrec]
      congr 2
      rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-- Mathematical bitwise operation for `OpLand`, `OpLor`, `OpXor`. -/
private def natBitOp : MNatOp → Nat → Nat → Nat
  | .land, a, b => a &&& b
  | .lor,  a, b => a ||| b
  | .xor,  a, b => a ^^^ b
  | _,     _, _ => 0

private theorem natBitOp_zero_zero (op : MNatOp) : natBitOp op 0 0 = 0 := by
  cases op <;> rfl

private theorem testBit_two_pow_mul_add (k q r i : Nat) (hr : r < 2 ^ k) :
    (2 ^ k * q + r).testBit i = if i < k then r.testBit i else q.testBit (i - k) := by
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]
    have hdiv : (2 ^ k * q + r) / 2 ^ i = 2 ^ (k - i) * q + r / 2 ^ i := by
      have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hk, Nat.mul_assoc, Nat.mul_add_div (Nat.two_pow_pos i)]
    have heven : 2 ^ (k - i) * q = 2 * (2 ^ (k - i - 1) * q) := by
      conv => lhs; rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ]
      rw [Nat.mul_comm _ 2, Nat.mul_assoc]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv, heven, Nat.mul_add_mod]
  · simp only [hik, ↓reduceIte]
    have hdiv : (2 ^ k * q + r) / 2 ^ i = q / 2 ^ (i - k) := by
      have hi : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hi, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]

private theorem natBitOp_split (op : MNatOp) (hop : op = .land ∨ op = .lor ∨ op = .xor)
    (k x y : Nat) :
    2 ^ k * natBitOp op (x / 2 ^ k) (y / 2 ^ k) + natBitOp op (x % 2 ^ k) (y % 2 ^ k) =
    natBitOp op x y := by
  have hmod_lt : ∀ n, n % 2 ^ k < 2 ^ k := fun n => Nat.mod_lt n (Nat.two_pow_pos k)
  have hr_lt : natBitOp op (x % 2 ^ k) (y % 2 ^ k) < 2 ^ k := by
    rcases hop with rfl | rfl | rfl
    · exact Nat.and_lt_two_pow (x % 2 ^ k) (hmod_lt y)
    · exact Nat.or_lt_two_pow (hmod_lt x) (hmod_lt y)
    · exact Nat.xor_lt_two_pow (hmod_lt x) (hmod_lt y)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_two_pow_mul_add k _ _ i hr_lt]
  rcases hop with rfl | rfl | rfl
  · simp only [natBitOp, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hik : i < k
    · simp [hik]
    · have : i - k + k = i := by omega
      simp [hik, this]
  · simp only [natBitOp, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hik : i < k
    · simp [hik]
    · have : i - k + k = i := by omega
      simp [hik, this]
  · simp only [natBitOp, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hik : i < k
    · simp [hik]
    · have : i - k + k = i := by omega
      simp [hik, this]

private theorem eval_bit_op_ok {p : Prog} {op : MNatOp}
    (hop : op = .land ∨ op = .lor ∨ op = .xor) {x y : Nat} (hx : x < 2) (hy : y < 2) {r : Val}
    (h : Eval p [("op", encodeNatOp op), ("x", Val.int ↑x), ("y", Val.int ↑y)]
      fn_bit_op.body (Result.val r)) :
    r = Val.int ↑(natBitOp op x y) := by
  unfold fn_bit_op at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vop, hvop, hmop⟩; cases eval_var_eq hvop rfl
  rcases hop with rfl | rfl | rfl
  · have hb := matchClause_con_hit rfl hmop
    rcases eval_prim_bin_int hb with ⟨vx, vy, hvx, hvy, hpr⟩
    cases eval_var_eq hvx rfl; cases eval_var_eq hvy rfl
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    have : x = 0 ∨ x = 1 := by omega
    have : y = 0 ∨ y = 1 := by omega
    rcases ‹x = 0 ∨ x = 1› with rfl | rfl <;> rcases ‹y = 0 ∨ y = 1› with rfl | rfl <;> rfl
  · have hm2 := matchClause_con_miss (by decide) hmop
    have hb := matchClause_con_hit rfl hm2
    rcases eval_prim_bin_int hb with ⟨vadd, vmul, hvadd, hvmul, hpr⟩
    rcases eval_prim_bin_int hvadd with ⟨vx1, vy1, hvx1, hvy1, hpra⟩
    cases eval_var_eq hvx1 rfl; cases eval_var_eq hvy1 rfl
    simp only [evalPrim, Result.val.injEq] at hpra; subst hpra
    rcases eval_prim_bin_int hvmul with ⟨vx2, vy2, hvx2, hvy2, hprm⟩
    cases eval_var_eq hvx2 rfl; cases eval_var_eq hvy2 rfl
    simp only [evalPrim, Result.val.injEq] at hprm; subst hprm
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    have : x = 0 ∨ x = 1 := by omega
    have : y = 0 ∨ y = 1 := by omega
    rcases ‹x = 0 ∨ x = 1› with rfl | rfl <;> rcases ‹y = 0 ∨ y = 1› with rfl | rfl <;> rfl
  · have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hb := matchClause_con_hit rfl hm3
    rcases eval_prim_bin_int hb with ⟨vadd, v2, hvadd, hv2, hpr⟩
    rcases eval_prim_bin_int hvadd with ⟨vx1, vy1, hvx1, hvy1, hpra⟩
    cases eval_var_eq hvx1 rfl; cases eval_var_eq hvy1 rfl
    simp only [evalPrim, Result.val.injEq] at hpra; subst hpra
    have := eval_int_inv hv2; injection this with hv2'; subst hv2'
    have h2ne : ((2 : Int) == 0) = false := by decide
    simp only [evalPrim, h2ne, Bool.false_eq_true, ↓reduceIte, Result.val.injEq] at hpr; subst hpr
    have : x = 0 ∨ x = 1 := by omega
    have : y = 0 ∨ y = 1 := by omega
    rcases ‹x = 0 ∨ x = 1› with rfl | rfl <;> rcases ‹y = 0 ∨ y = 1› with rfl | rfl <;> rfl

private theorem eval_bitwise_split_ok {p : Prog} (hp : LitProg p) {op : MNatOp}
    (hop : op = .land ∨ op = .lor ∨ op = .xor) :
    ∀ {B : Nat} {pows : Val}, PowChain B pows →
      ∀ (x y : Nat) (r : Val), x < B → y < B →
        Eval p [("op", encodeNatOp op), ("x", Val.int ↑x), ("y", Val.int ↑y), ("pows", pows)]
          fn_bitwise_split.body (Result.val r) →
        r = Val.int ↑(natBitOp op x y) := by
  intro B pows hch
  induction hch with
  | nil =>
    intro x y r hx hy h
    unfold fn_bitwise_split at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
    cases hmc with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hbt =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_and_true_inv hvc with ⟨hx0, hy0⟩
      rcases eval_int_eq_true_inv hx0 with ⟨a1, b1, ha1, hb1, heq1⟩
      cases eval_var_eq ha1 rfl
      have := eval_int_inv hb1; injection this with hb1'; injection hb1' with hb1''; subst hb1''
      rcases eval_int_eq_true_inv hy0 with ⟨a2, b2, ha2, hb2, heq2⟩
      cases eval_var_eq ha2 rfl
      have := eval_int_inv hb2; injection this with hb2'; injection hb2' with hb2''; subst hb2''
      have hx' : x = 0 := by omega
      have hy' : y = 0 := by omega
      subst hx'; subst hy'
      have := eval_int_inv hbt; injection this with hr; subst hr
      rw [natBitOp_zero_zero]; rfl
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hbf =>
        rw [vargs_nil_of_len0 hlen] at heq; subst heq
        rcases eval_matchE_inv hbf with ⟨vp, hvp, hmp⟩; cases eval_var_eq hvp rfl
        have hbn := matchClause_con_hit rfl hmp
        rcases eval_global_inv hbn with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [hp.l_bit_op] at hglook; injection hglook with hgd; subst hgd
        rcases evalList_3_inv hgvs with ⟨vop, vx, vy, rfl, hvop, hvx, hvy⟩
        cases eval_var_eq hvop rfl; cases eval_var_eq hvx rfl; cases eval_var_eq hvy rfl
        exact eval_bit_op_ok hop hx hy hgbody
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false
  | @cons k pk rest hpk hrest ih =>
    intro x y r hx hy h
    unfold fn_bitwise_split at h; dsimp only at h
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩
    cases hmc with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hbt =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_and_true_inv hvc with ⟨hx0, hy0⟩
      rcases eval_int_eq_true_inv hx0 with ⟨a1, b1, ha1, hb1, heq1⟩
      cases eval_var_eq ha1 rfl
      have := eval_int_inv hb1; injection this with hb1'; injection hb1' with hb1''; subst hb1''
      rcases eval_int_eq_true_inv hy0 with ⟨a2, b2, ha2, hb2, heq2⟩
      cases eval_var_eq ha2 rfl
      have := eval_int_inv hb2; injection this with hb2'; injection hb2' with hb2''; subst hb2''
      have hx' : x = 0 := by omega
      have hy' : y = 0 := by omega
      subst hx'; subst hy'
      have := eval_int_inv hbt; injection this with hr; subst hr
      rw [natBitOp_zero_zero]; rfl
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hbf =>
        rw [vargs_nil_of_len0 hlen] at heq; subst heq
        rcases eval_matchE_inv hbf with ⟨vp, hvp, hmp⟩; cases eval_var_eq hvp rfl
        have hmp2 := matchClause_con_miss (by decide) hmp
        have hbc := matchClause_con_hit rfl hmp2
        rcases eval_matchE_inv hbc with ⟨vpr, hvpr, hmpr⟩; cases eval_var_eq hvpr rfl
        have hbp := matchClause_con_hit rfl hmpr
        rcases eval_prim_bin_int hbp with ⟨vhi, vlo, hvhi, hvlo, hpradd⟩
        rcases eval_prim_bin_int hvhi with ⟨vpk, vq, hvpk, hvq, hprmul⟩
        cases eval_var_eq hvpk rfl
        -- High half
        rcases eval_global_inv hvq with ⟨qvs, qd, hqvs, hqlook, _, hqbody⟩
        rw [hp.l_bitwise_split] at hqlook; injection hqlook with hqd; subst hqd
        rcases evalList_4_inv hqvs with ⟨vop1, vdx, vdy, vrest1, rfl, hvop1, hvdx, hvdy, hvrest1⟩
        cases eval_var_eq hvop1 rfl; cases eval_var_eq hvrest1 rfl
        have hpkpos : 0 < pk := by rw [hpk]; exact Nat.two_pow_pos k
        have hpkne : ((pk : Int) == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
        rcases eval_prim_bin_int hvdx with ⟨vx1, vp1, hvx1, hvp1, hpdx⟩
        cases eval_var_eq hvx1 rfl; cases eval_var_eq hvp1 rfl
        simp only [evalPrim, hpkne, Bool.false_eq_true, ↓reduceIte, Result.val.injEq] at hpdx
        subst hpdx
        rcases eval_prim_bin_int hvdy with ⟨vy1, vp2, hvy1, hvp2, hpdy⟩
        cases eval_var_eq hvy1 rfl; cases eval_var_eq hvp2 rfl
        simp only [evalPrim, hpkne, Bool.false_eq_true, ↓reduceIte, Result.val.injEq] at hpdy
        subst hpdy
        have hdx : Int.ediv (↑x) (↑pk) = ↑(x / pk) := rfl
        have hdy : Int.ediv (↑y) (↑pk) = ↑(y / pk) := rfl
        rw [hdx, hdy] at hqbody
        have hq := ih (x / pk) (y / pk) vq (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy) hqbody
        subst hq
        simp only [evalPrim, Result.val.injEq] at hprmul; subst hprmul
        -- Low half
        rcases eval_global_inv hvlo with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
        rw [hp.l_bitwise_split] at hllook; injection hllook with hld; subst hld
        rcases evalList_4_inv hlvs with ⟨vop2, vmx, vmy, vrest2, rfl, hvop2, hvmx, hvmy, hvrest2⟩
        cases eval_var_eq hvop2 rfl; cases eval_var_eq hvrest2 rfl
        rcases eval_prim_bin_int hvmx with ⟨vx2, vp3, hvx2, hvp3, hpmx⟩
        cases eval_var_eq hvx2 rfl; cases eval_var_eq hvp3 rfl
        simp only [evalPrim, hpkne, Bool.false_eq_true, ↓reduceIte, Result.val.injEq] at hpmx
        subst hpmx
        rcases eval_prim_bin_int hvmy with ⟨vy2, vp4, hvy2, hvp4, hpmy⟩
        cases eval_var_eq hvy2 rfl; cases eval_var_eq hvp4 rfl
        simp only [evalPrim, hpkne, Bool.false_eq_true, ↓reduceIte, Result.val.injEq] at hpmy
        subst hpmy
        have hmx : Int.emod (↑x) (↑pk) = ↑(x % pk) := rfl
        have hmy : Int.emod (↑y) (↑pk) = ↑(y % pk) := rfl
        rw [hmx, hmy] at hlbody
        have hlo := ih (x % pk) (y % pk) vlo (Nat.mod_lt x hpkpos) (Nat.mod_lt y hpkpos) hlbody
        subst hlo
        simp only [evalPrim, Result.val.injEq] at hpradd; subst hpradd
        congr 1
        rw [← Int.natCast_mul, ← Int.natCast_add, hpk]
        exact congrArg Int.ofNat (natBitOp_split op hop k x y)
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_bitwise_ok {p : Prog} (hp : LitProg p) {op : MNatOp}
    (hop : op = .land ∨ op = .lor ∨ op = .xor) (a b : Nat) (r : Val)
    (h : Eval p [("op", encodeNatOp op), ("a", Val.int ↑a), ("b", Val.int ↑b)]
      fn_bitwise.body (Result.val r)) :
    r = Val.int ↑(natBitOp op a b) := by
  unfold fn_bitwise at h; dsimp only at h
  rcases eval_letE_inv h with ⟨vm, hvm, hbody⟩
  rcases eval_global_inv hvm with ⟨mvs, md, hmvs, hmlook, _, hmb⟩
  rw [hp.l_int_max] at hmlook; injection hmlook with hmd; subst hmd
  rcases evalList_2_inv hmvs with ⟨va, vb, rfl, hva, hvb⟩
  cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
  have hm := eval_int_max_inv hmb; subst hm
  have hmax_nat : max (↑a : Int) (↑b : Int) = ↑(max a b) := by omega
  rw [hmax_nat] at hbody
  rcases eval_matchE_inv hbody with ⟨vc, hvc, hmc⟩
  rcases eval_prim_bin_int hvc with ⟨vm1, v1, hvm1, hv1, hpr⟩
  cases eval_var_eq hvm1 rfl
  have := eval_int_inv hv1; injection this with hv1'; subst hv1'
  simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
  by_cases hlt : ((max a b : Nat) : Int) < 1
  · simp only [boolVal, hlt] at hmc
    have hb := matchClause_con_hit rfl hmc
    have := eval_int_inv hb; injection this with hr; subst hr
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    rw [natBitOp_zero_zero]; rfl
  · simp only [boolVal, hlt] at hmc
    have hm2 := matchClause_con_miss (by decide) hmc
    have hb := matchClause_con_hit rfl hm2
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_bitwise_split] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_4_inv hgvs with ⟨vop, va', vb', vpows, rfl, hvop, hva', hvb', hvpows⟩
    cases eval_var_eq hvop rfl; cases eval_var_eq hva' rfl; cases eval_var_eq hvb' rfl
    rcases eval_global_inv hvpows with ⟨svs, sd, hsvs, hslook, _, hsbody⟩
    rw [hp.l_square_powers] at hslook; injection hslook with hsd; subst hsd
    rcases evalList_4_inv hsvs with ⟨sm, s1, s2, snil, rfl, hsm, hs1, hs2, hsnil⟩
    cases eval_var_eq hsm rfl
    have := eval_int_inv hs1; injection this with hs1'; subst hs1'
    have := eval_int_inv hs2; injection this with hs2'; subst hs2'
    rcases eval_con_inv hsnil with ⟨vs0, hvs0, hsnil'⟩
    rw [evalList_nil_inv hvs0] at hsnil'; injection hsnil' with hsnil''; subst hsnil''
    rcases eval_square_powers_ok hp (max a b) (max a b) 1 2 (Val.con "Nil" []) vpows
      (by omega) rfl (by omega) PowChain.nil hsbody with ⟨B, hmB, hchB⟩
    exact eval_bitwise_split_ok hp hop hchB a b r (by omega) (by omega) hgbody

/-! ### 9. O-LIT-2: `natop-compute` soundness for all 14 operations -/

/-- **O-LIT-2 (F6 / `natop-compute`):** For every `op : MNatOp` and all `a b : Nat`,
    `natop-compute` evaluates to the exact mathematical result `natopExpected op a b`. -/
theorem O_LIT_2_natop_compute_sound {p : Prog} (hp : LitProg p) (op : MNatOp) (a b : Nat) (r : Val)
    (h : Eval p [("op", encodeNatOp op), ("a", Val.int ↑a), ("b", Val.int ↑b)]
      fn_natop_compute.body (Result.val r)) :
    r = natopExpected op a b := by
  unfold fn_natop_compute at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vop, hvop, hmop⟩; cases eval_var_eq hvop rfl
  cases op with
  | beq =>
    have hb := matchClause_con_hit rfl hmop
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_bool_value] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_1_inv hgvs with ⟨veq, rfl, hveq⟩
    rcases eval_prim_bin_int hveq with ⟨va, vb, hva, hvb, hpr⟩
    cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    have heq : ((a : Int) == (b : Int)) = (a == b) := by
      by_cases hab : a = b
      · subst hab; simp
      · have h1 : ((a : Int) == (b : Int)) = false := by simp only [beq_eq_false_iff_ne]; omega
        have h2 : (a == b) = false := by simp only [beq_eq_false_iff_ne]; exact hab
        rw [h1, h2]
    rw [heq] at hgbody
    exact eval_bool_value_inv hp hgbody
  | ble =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hb := matchClause_con_hit rfl hm2
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_bool_value] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_1_inv hgvs with ⟨vle, rfl, hvle⟩
    rcases eval_global_inv hvle with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_int_lt_eq] at hllook; injection hllook with hld; subst hld
    rcases evalList_2_inv hlvs with ⟨va, vb, rfl, hva, hvb⟩
    cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
    have hle := eval_int_le_inv hp hlbody; subst hle
    have hle' : ((a : Int) ≤ (b : Int)) ↔ (a ≤ b) := Int.ofNat_le
    have hbv : boolVal ((a : Int) ≤ (b : Int)) = boolVal (decide (a ≤ b)) := by
      by_cases hab : a ≤ b <;> simp [boolVal, hab, hle']
    rw [hbv] at hgbody
    have hr := eval_bool_value_inv hp hgbody
    rw [hr]; by_cases hab : a ≤ b <;> simp [natopExpected, hab]
  | add =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hb := matchClause_con_hit rfl hm2'
    rcases eval_prim_bin_int hb with ⟨va, vb, hva, hvb, hpr⟩
    cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    simp [natopExpected, Int.natCast_add]
  | sub =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hm := matchClause_con_miss (by decide) hm2'
    have hb := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hb with ⟨vc, hvc, hmc⟩
    rcases eval_prim_bin_int hvc with ⟨va, vb, hva, hvb, hpr⟩
    cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    by_cases hlt : (a : Int) < (b : Int)
    · simp only [boolVal, hlt] at hmc
      have hbt := matchClause_con_hit rfl hmc
      have := eval_int_inv hbt; injection this with hn; subst hn
      have hsub0 : a - b = 0 := by omega
      simp [natopExpected, hsub0]
    · simp only [boolVal, hlt] at hmc
      have hmc2 := matchClause_con_miss (by decide) hmc
      have hbf := matchClause_con_hit rfl hmc2
      rcases eval_prim_bin_int hbf with ⟨va2, vb2, hva2, hvb2, hprs⟩
      cases eval_var_eq hva2 rfl; cases eval_var_eq hvb2 rfl
      simp only [evalPrim, Result.val.injEq] at hprs; subst hprs
      have hsub : (↑a : Int) - ↑b = ↑(a - b) := by omega
      simp [natopExpected, hsub]
  | mul =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hm := matchClause_con_miss (by decide) hm2'
    have hm := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit rfl hm
    rcases eval_prim_bin_int hb with ⟨va, vb, hva, hvb, hpr⟩
    cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    simp [natopExpected, Int.natCast_mul]
  | div =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hm := matchClause_con_miss (by decide) hm2'
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hb with ⟨vc, hvc, hmc⟩
    rcases eval_prim_bin_int hvc with ⟨vb, v0, hvb, hv0, hpr⟩
    cases eval_var_eq hvb rfl
    have := eval_int_inv hv0; injection this with hv0'; subst hv0'
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    cases b with
    | zero =>
      simp only [Int.ofNat_zero, beq_self_eq_true, boolVal, ↓reduceIte] at hmc
      have hbt := matchClause_con_hit rfl hmc
      have := eval_int_inv hbt; injection this with hn; subst hn
      simp [natopExpected]
    | succ b' =>
      have hne : ((↑(b' + 1) : Int) == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [hne, boolVal, Bool.false_eq_true, ↓reduceIte] at hmc
      have hmc2 := matchClause_con_miss (by decide) hmc
      have hbf := matchClause_con_hit rfl hmc2
      rcases eval_prim_bin_int hbf with ⟨va2, vb2, hva2, hvb2, hprd⟩
      cases eval_var_eq hva2 rfl; cases eval_var_eq hvb2 rfl
      simp only [evalPrim] at hprd
      rw [hne] at hprd
      simp only [Bool.false_eq_true, ↓reduceIte, Result.val.injEq] at hprd
      subst hprd
      rfl
  | mod =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hm := matchClause_con_miss (by decide) hm2'
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hb with ⟨vc, hvc, hmc⟩
    rcases eval_prim_bin_int hvc with ⟨vb, v0, hvb, hv0, hpr⟩
    cases eval_var_eq hvb rfl
    have := eval_int_inv hv0; injection this with hv0'; subst hv0'
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    cases b with
    | zero =>
      simp only [Int.ofNat_zero, beq_self_eq_true, boolVal, ↓reduceIte] at hmc
      have hbt := matchClause_con_hit rfl hmc
      cases eval_var_eq hbt rfl
      simp [natopExpected]
    | succ b' =>
      have hne : ((↑(b' + 1) : Int) == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [hne, boolVal, Bool.false_eq_true, ↓reduceIte] at hmc
      have hmc2 := matchClause_con_miss (by decide) hmc
      have hbf := matchClause_con_hit rfl hmc2
      rcases eval_prim_bin_int hbf with ⟨va2, vb2, hva2, hvb2, hprm⟩
      cases eval_var_eq hva2 rfl; cases eval_var_eq hvb2 rfl
      simp only [evalPrim, hne, Bool.false_eq_true, ↓reduceIte, Result.val.injEq] at hprm
      subst hprm
      rfl
  | gcd =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hm := matchClause_con_miss (by decide) hm2'
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit rfl hm
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_nat_gcd] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨va, vb, rfl, hva, hvb⟩
    cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
    rw [eval_nat_gcd_ok hp b a vn hgbody]; rfl
  | land =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hm := matchClause_con_miss (by decide) hm2'
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit rfl hm
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_bitwise] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_3_inv hgvs with ⟨vop', va, vb, rfl, hvop', hva, hvb⟩
    cases eval_var_eq hvop' rfl; cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
    rw [eval_bitwise_ok hp (Or.inl rfl) a b vn hgbody]; rfl
  | lor =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hm := matchClause_con_miss (by decide) hm2'
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit rfl hm
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_bitwise] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_3_inv hgvs with ⟨vop', va, vb, rfl, hvop', hva, hvb⟩
    cases eval_var_eq hvop' rfl; cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
    rw [eval_bitwise_ok hp (Or.inr (Or.inl rfl)) a b vn hgbody]; rfl
  | xor =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hm := matchClause_con_miss (by decide) hm2'
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit rfl hm
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_bitwise] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_3_inv hgvs with ⟨vop', va, vb, rfl, hvop', hva, hvb⟩
    cases eval_var_eq hvop' rfl; cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
    rw [eval_bitwise_ok hp (Or.inr (Or.inr rfl)) a b vn hgbody]; rfl
  | shiftLeft =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hm := matchClause_con_miss (by decide) hm2'
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hb with ⟨vc, hvc, hmc⟩
    rcases eval_prim_bin_int hvc with ⟨va, v0, hva, hv0, hpr⟩
    cases eval_var_eq hva rfl
    have := eval_int_inv hv0; injection this with hv0'; subst hv0'
    simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
    cases a with
    | zero =>
      simp only [Int.ofNat_zero, beq_self_eq_true, boolVal, ↓reduceIte] at hmc
      have hbt := matchClause_con_hit rfl hmc
      have := eval_int_inv hbt; injection this with hn; subst hn
      simp [natopExpected]
    | succ a' =>
      have hne : ((↑(a' + 1) : Int) == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [hne, boolVal, Bool.false_eq_true, ↓reduceIte] at hmc
      have hmc2 := matchClause_con_miss (by decide) hmc
      have hbf := matchClause_con_hit rfl hmc2
      rcases eval_prim_bin_int hbf with ⟨va2, vpow, hva2, hvpow, hprmul⟩
      cases eval_var_eq hva2 rfl
      rcases eval_global_inv hvpow with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
      rw [hp.l_nat_pow] at hplook; injection hplook with hpd; subst hpd
      rcases evalList_2_inv hpvs with ⟨v2, vb, rfl, hv2, hvb⟩
      have := eval_int_inv hv2; injection this with hv2'; subst hv2'
      cases eval_var_eq hvb rfl
      have hpow := eval_nat_pow_ok hp b 2 vpow hpbody; subst hpow
      simp only [evalPrim, Result.val.injEq] at hprmul; subst hprmul
      simp [natopExpected, Int.natCast_mul]
  | shiftRight =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hm := matchClause_con_miss (by decide) hm2'
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit rfl hm
    rcases eval_matchE_inv hb with ⟨vc, hvc, hmc⟩
    rcases eval_global_inv hvc with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_int_lt_eq] at hllook; injection hllook with hld; subst hld
    rcases evalList_2_inv hlvs with ⟨vbl, vb, rfl, hvbl, hvb⟩
    cases eval_var_eq hvb rfl
    rcases eval_global_inv hvbl with ⟨blvs, bld, hblvs, hbllook, _, hblbody⟩
    rw [hp.l_bit_length] at hbllook; injection hbllook with hbld; subst hbld
    rcases evalList_1_inv hblvs with ⟨va, rfl, hva⟩; cases eval_var_eq hva rfl
    rcases eval_bit_length_ok hp a vbl hblbody with ⟨L, rfl, hL0, hLpos⟩
    have hle := eval_int_le_inv hp hlbody; subst hle
    by_cases hLb : (L : Int) ≤ (b : Int)
    · simp only [boolVal, hLb] at hmc
      have hbt := matchClause_con_hit rfl hmc
      have := eval_int_inv hbt; injection this with hn; subst hn
      have hdiv0 : a / 2 ^ b = 0 := by
        cases a with
        | zero => simp
        | succ a' =>
          have hlt : a' + 1 < 2 ^ L := (hLpos (by omega)).2.2
          have hle2 : 2 ^ L ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hle2)
      simp [natopExpected, hdiv0]
    · simp only [boolVal, hLb] at hmc
      have hmc2 := matchClause_con_miss (by decide) hmc
      have hbf := matchClause_con_hit rfl hmc2
      rcases eval_prim_bin_int hbf with ⟨va2, vpow, hva2, hvpow, hprd⟩
      cases eval_var_eq hva2 rfl
      rcases eval_global_inv hvpow with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
      rw [hp.l_nat_pow] at hplook; injection hplook with hpd; subst hpd
      rcases evalList_2_inv hpvs with ⟨v2, vb2, rfl, hv2, hvb2⟩
      have := eval_int_inv hv2; injection this with hv2'; subst hv2'
      cases eval_var_eq hvb2 rfl
      have hpow := eval_nat_pow_ok hp b 2 vpow hpbody; subst hpow
      simp only [evalPrim] at hprd
      split at hprd
      · simp [typeError] at hprd
      · injection hprd with hprd'; subst hprd'; rfl
  | pow =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hbd'⟩
    rcases evalList_1_inv hnvs with ⟨vn, rfl, hvn⟩
    injection hbd' with hr; subst hr
    rcases eval_matchE_inv hvn with ⟨vop2, hvop2, hm2'⟩; cases eval_var_eq hvop2 rfl
    have hm := matchClause_con_miss (by decide) hm2'
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hm := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit rfl hm
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_nat_pow] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨va, vb, rfl, hva, hvb⟩
    cases eval_var_eq hva rfl; cases eval_var_eq hvb rfl
    rw [eval_nat_pow_ok hp b a vn hgbody]; rfl

/-! ### 10. O-LIT-2: `natop-valid?` and `natop-step` soundness (F3, A-EXT) -/

private theorem eval_natop_bool_inv {p : Prog} {op : MNatOp} {r : Val}
    (h : Eval p [("op", encodeNatOp op)] fn_natop_bool_p.body (Result.val r)) :
    r = boolVal (natopIsBool op) := by
  unfold fn_natop_bool_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vop, hvop, hmop⟩; cases eval_var_eq hvop rfl
  cases op with
  | beq =>
    have hb := matchClause_con_hit rfl hmop
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
  | ble =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hb := matchClause_con_hit rfl hm2
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
  | _ =>
    have hm2 := matchClause_con_miss (by decide) hmop
    have hm3 := matchClause_con_miss (by decide) hm2
    have hbd := matchClause_default_inv hm3
    rcases eval_con_inv hbd with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr

theorem eval_natop_type_inv {p : Prog} (hp : LitProg p) {op : MNatOp} {r : Val}
    (h : Eval p [("op", encodeNatOp op)] fn_natop_type.body (Result.val r)) :
    r = natopTypeVal op := by
  unfold fn_natop_type at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_global_inv hv1 with ⟨n1vs, n1d, hn1vs, hn1look, _, hn1b⟩
  rw [hp.l_nat_type] at hn1look; injection hn1look with hn1d; subst hn1d
  rw [evalList_nil_inv hn1vs] at hn1b; cases eval_nat_type_inv hp hn1b
  rcases eval_con_inv hv2 with ⟨p2vs, hp2vs, hv2'⟩
  rcases evalList_2_inv hp2vs with ⟨v2a, v2b, rfl, hv2a, hv2b⟩
  rcases eval_global_inv hv2a with ⟨n2vs, n2d, hn2vs, hn2look, _, hn2b⟩
  rw [hp.l_nat_type] at hn2look; injection hn2look with hn2d; subst hn2d
  rw [evalList_nil_inv hn2vs] at hn2b; cases eval_nat_type_inv hp hn2b
  rcases eval_matchE_inv hv2b with ⟨vb, hvb, hmb⟩
  rcases eval_global_inv hvb with ⟨bvs, bd, hbvs, hblook, _, hbb⟩
  rw [hp.l_natop_bool] at hblook; injection hblook with hbd; subst hbd
  rcases evalList_1_inv hbvs with ⟨vop, rfl, hvop⟩; cases eval_var_eq hvop rfl
  have hnb := eval_natop_bool_inv hbb; subst hnb
  cases hbi : natopIsBool op with
  | true =>
    simp only [hbi, boolVal, ↓reduceIte] at hmb
    have hbt := matchClause_con_hit rfl hmb
    rcases eval_con_inv hbt with ⟨cvs, hcvs, hbt'⟩
    rcases evalList_2_inv hcvs with ⟨vn, vls, rfl, hvn, hvls⟩
    rcases eval_con_inv hvn with ⟨nvs, hnvs, hvn'⟩
    rcases evalList_2_inv hnvs with ⟨va, vcs, rfl, hva, hvcs⟩
    rcases eval_con_inv hva with ⟨vs0, hvs0, hva'⟩
    rw [evalList_nil_inv hvs0] at hva'; injection hva' with hva''; subst hva''
    have := eval_intList_const (cs := csBool) (fun _ _ => trivial) rfl hvcs; subst this
    injection hvn' with hvn''; subst hvn''
    rcases eval_con_inv hvls with ⟨vs0', hvs0', hvls'⟩
    rw [evalList_nil_inv hvs0'] at hvls'; injection hvls' with hvls''; subst hvls''
    injection hbt' with hbt''; subst hbt''
    injection hv2' with hv2''; subst hv2''
    injection hr with hr'; subst hr'
    unfold natopTypeVal; rw [hbi]; rfl
  | false =>
    simp only [hbi, boolVal, Bool.false_eq_true, ↓reduceIte] at hmb
    have hmb2 := matchClause_con_miss (by decide) hmb
    have hbf := matchClause_con_hit rfl hmb2
    rcases eval_global_inv hbf with ⟨n3vs, n3d, hn3vs, hn3look, _, hn3b⟩
    rw [hp.l_nat_type] at hn3look; injection hn3look with hn3d; subst hn3d
    rw [evalList_nil_inv hn3vs] at hn3b; cases eval_nat_type_inv hp hn3b
    injection hv2' with hv2''; subst hv2''
    injection hr with hr'; subst hr'
    unfold natopTypeVal; rw [hbi]; rfl

private theorem inv_natop_cond_step {p : Prog} {env : Env} {cond : Expr} {tag : String}
    {eNext : Expr} {vop : Val}
    (h : Eval p env (Expr.matchE cond
      [Clause.con "True" [] (Expr.con "Some" [Expr.con tag []]),
       Clause.con "False" [] eNext]) (Result.val (Val.con "Some" [vop]))) :
    vop = Val.con tag [] ∨ Eval p env eNext (Result.val (Val.con "Some" [vop])) := by
  rcases eval_matchE_inv h with ⟨_, _, hm⟩
  cases hm with
  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
    rcases eval_con_inv hb with ⟨vs, hsvs, hb'⟩
    rcases evalList_1_inv hsvs with ⟨vo, rfl, hvo⟩
    rcases eval_con_inv hvo with ⟨ovs, hovs, hvo'⟩
    rw [evalList_nil_inv hovs] at hvo'
    simp only [Result.val.injEq, Val.con.injEq, List.cons.injEq, and_true, true_and] at hvo' hb'
    subst hvo'
    exact Or.inl hb'
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hnext => exact Or.inr hnext
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_natop_lookup_some_inv {p : Prog} {cs vop : Val}
    (h : Eval p [("cs", cs)] fn_natop_lookup.body (Result.val (Val.con "Some" [vop]))) :
    ∃ op : MNatOp, vop = encodeNatOp op := by
  unfold fn_natop_lookup at h; dsimp only at h
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.add, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.sub, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.mul, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.div, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.mod, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.gcd, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.beq, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.ble, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.land, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.lor, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.xor, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.shiftLeft, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.shiftRight, rfl⟩
  rcases inv_natop_cond_step h with rfl | h; · exact ⟨.pow, rfl⟩
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rw [evalList_nil_inv hvs] at hr; simp at hr

private theorem eval_natop_of_some_inv {p : Prog} (hp : LitProg p) {c vop : Val}
    (h : Eval p [("c", c)] fn_natop_of.body (Result.val (Val.con "Some" [vop]))) :
    ∃ op : MNatOp, vop = encodeNatOp op := by
  unfold fn_natop_of at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
  cases hmc with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rcases vargs_2_of_len2 hlen with ⟨vp, vcs, rfl⟩; subst heq
    rcases eval_matchE_inv hb with ⟨veq, _, hmeq⟩
    cases hmeq with
    | conHit _ _ _ _ _ _ _ _ _ _ hbt =>
      rcases eval_global_inv hbt with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_natop_lookup] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨vcs', rfl, hvcs'⟩; cases eval_var_eq hvcs' rfl
      exact eval_natop_lookup_some_inv hgbody
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hbf =>
        rcases eval_con_inv hbf with ⟨vs, hvs, hr⟩
        rw [evalList_nil_inv hvs] at hr; simp at hr
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    have hbd := matchClause_default_inv hm2
    rcases eval_con_inv hbd with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; simp at hr

/-- **O-LIT-2 (NATOP-VALID / F3):** `natop-valid? env c` returns `(True)` only when:
    1. `c`'s name maps via `natop-of` to one of the 14 `MNatOp`s,
    2. `env0 = env-insert (env-with-mode env (NatOff)) name c` (so validation runs in
       `NatOff` mode with no R-NATOP acceleration — F3),
    3. `NatShapeOk p env0` holds,
    4. `c` has exact `DefK` type `natopTypeVal op` with 0 universe parameters in `env0`,
    5. `BoolShapeOk p env0` holds when `natopIsBool op = true`,
    6. `validated-ops? env0 (natop-needs op)` returns `(True)`, and
    7. `natop-equations-hold? s op name` returns `(True)` in `s = push-locals (Scope env0 [] empty-context) [Nat, Nat]`. -/
theorem O_LIT_2_natop_valid_sound {p : Prog} (hp : LitProg p) (env c : Val)
    (h : Eval p [("env", env), ("c", c)] fn_natop_valid_p.body (Result.val (Val.con "True" []))) :
    (∃ (op : MNatOp) (name envOff env0 s needs : Val),
      Eval p [("c", c)] fn_constant_name.body (Result.val name) ∧
      Eval p [("c", name)] fn_natop_of.body (Result.val (Val.con "Some" [encodeNatOp op])) ∧
      Eval p [("env", env), ("mode", Val.con "NatOff" [])] fn_env_with_mode.body (Result.val envOff) ∧
      Eval p [("env", envOff), ("name", name), ("c", c)] fn_env_insert.body (Result.val env0) ∧
      NatShapeOk p env0 ∧
      TypedConstIn p env0 name (natopTypeVal op) true ∧
      (natopIsBool op = true → BoolShapeOk p env0) ∧
      Eval p [("op", encodeNatOp op)] fn_natop_needs.body (Result.val needs) ∧
      Eval p [("env", env0), ("names", needs)] fn_validated_ops_p.body (Result.val (Val.con "True" [])) ∧
      Eval p [("s", s), ("op", encodeNatOp op), ("name", name)]
        fn_natop_equations_hold_p.body (Result.val (Val.con "True" []))) ∨
    Eval p [("env", env), ("c", c)]
      (Expr.global "byte-array-op-valid?" [Expr.var "env", Expr.var "c"])
      (Result.val (Val.con "True" [])) := by
  unfold fn_natop_valid_p at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vopt, hvopt, hmopt⟩
  rcases eval_global_inv hvopt with ⟨ovs, od, hovs, holook, _, hobody⟩
  rw [hp.l_natop_of] at holook; injection holook with hod; subst hod
  rcases evalList_1_inv hovs with ⟨vcn, rfl, hvcn⟩
  rcases eval_global_inv hvcn with ⟨cnvs, cnd, hcnvs, hcnlook, _, hcnbody⟩
  rw [hp.l_constant_name] at hcnlook; injection hcnlook with hcnd; subst hcnd
  rcases evalList_1_inv hcnvs with ⟨vc1, rfl, hvc1⟩; cases eval_var_eq hvc1 rfl
  cases hmopt with
  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
    exact Or.inr hb
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_1_of_len1 hlen with ⟨vop, rfl⟩; subst heq
      rcases eval_natop_of_some_inv hp hobody with ⟨op, rfl⟩
      rcases eval_letE_inv hb with ⟨name, hname, hb1⟩
      rcases eval_global_inv hname with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [hp.l_constant_name] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_1_inv hnvs with ⟨vc2, rfl, hvc2⟩; cases eval_var_eq hvc2 rfl
      have hname_eq := eval_det hnbody hcnbody; injection hname_eq with hname_eq'; subst hname_eq'
      rcases eval_letE_inv hb1 with ⟨env0, henv0, hb2⟩
      rcases eval_global_inv henv0 with ⟨ivs, id_, hivs, hilook, _, hibody⟩
      rw [hp.l_env_insert] at hilook; injection hilook with hid; subst hid
      rcases evalList_3_inv hivs with ⟨envOff, vn2, vc3, rfl, henvOff, hvn2, hvc3⟩
      cases eval_var_eq hvn2 rfl; cases eval_var_eq hvc3 rfl
      rcases eval_global_inv henvOff with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
      rw [hp.l_env_with_mode] at hmlook; injection hmlook with hmd; subst hmd
      rcases evalList_2_inv hmvs with ⟨ve1, voff, rfl, hve1, hvoff⟩
      cases eval_var_eq hve1 rfl
      rcases eval_con_inv hvoff with ⟨vs0, hvs0, hvoff'⟩
      rw [evalList_nil_inv hvs0] at hvoff'; injection hvoff' with hvoff''; subst hvoff''
      rcases eval_letE_inv hb2 with ⟨s, _, hb3⟩
      rcases eval_and_true_inv hb3 with ⟨hns, hr1⟩
      rcases eval_and_true_inv hr1 with ⟨htc, hr2⟩
      rcases eval_and_true_inv hr2 with ⟨hbool, hr3⟩
      rcases eval_and_true_inv hr3 with ⟨hvalops, heqs⟩
      -- nat-shape? env0
      have hNatOk : NatShapeOk p env0 := by
        rcases eval_global_inv hns with ⟨vs, d, hvs, hlook, _, hnb⟩
        rw [hp.l_nat_shape] at hlook; injection hlook with hd; subst hd
        rcases evalList_1_inv hvs with ⟨ve0, rfl, hve0⟩; cases eval_var_eq hve0 rfl
        exact O_LIT_1_nat_shape_sound hp env0 hnb
      -- typed-constant? env0 name (natop-type op) (True)
      have hTypedOk : TypedConstIn p env0 name (natopTypeVal op) true := by
        rcases eval_global_inv htc with ⟨vs, d, hvs, hlook, _, htb⟩
        rw [hp.l_typed_constant] at hlook; injection hlook with hd; subst hd
        rcases evalList_4_inv hvs with ⟨ve0, vn3, vty, vtr, rfl, hve0, hvn3, hvty, hvtr⟩
        cases eval_var_eq hve0 rfl; cases eval_var_eq hvn3 rfl
        rcases eval_global_inv hvty with ⟨tvs, td, htvs, htlook, _, htyb⟩
        rw [hp.l_natop_type] at htlook; injection htlook with htd; subst htd
        rcases evalList_1_inv htvs with ⟨vop1, rfl, hvop1⟩; cases eval_var_eq hvop1 rfl
        cases eval_natop_type_inv hp htyb
        rcases eval_con_inv hvtr with ⟨vs0', hvs0', hvtr'⟩
        rw [evalList_nil_inv hvs0'] at hvtr'; injection hvtr' with hvtr''; subst hvtr''
        exact eval_typed_constant_true_inv hp (defOnly := true) htb
      -- (or (not (natop-bool? op)) (bool-shape? env0))
      have hBoolOk : natopIsBool op = true → BoolShapeOk p env0 := by
        intro hbi
        rcases eval_or_true_inv hbool with hnot | ⟨_, hbs⟩
        · rcases eval_global_inv hnot with ⟨nvs', nd', hnvs', hnlook', _, hnb'⟩
          rw [hp.l_not] at hnlook'; injection hnlook' with hnd'; subst hnd'
          rcases evalList_1_inv hnvs' with ⟨vnb, rfl, hvnb⟩
          rcases eval_global_inv hvnb with ⟨bvs, bd, hbvs, hblook, _, hbb⟩
          rw [hp.l_natop_bool] at hblook; injection hblook with hbd; subst hbd
          rcases evalList_1_inv hbvs with ⟨vop2, rfl, hvop2⟩; cases eval_var_eq hvop2 rfl
          have := eval_natop_bool_inv hbb; rw [hbi] at this; subst this
          rcases eval_not_inv hnb' with ⟨_, hf⟩ | ⟨hf, _⟩ <;> simp [boolVal] at hf
        · rcases eval_global_inv hbs with ⟨bvs, bd, hbvs, hblook, _, hbb⟩
          rw [hp.l_bool_shape] at hblook; injection hblook with hbd; subst hbd
          rcases evalList_1_inv hbvs with ⟨ve0, rfl, hve0⟩; cases eval_var_eq hve0 rfl
          exact O_LIT_1_bool_shape_sound hp env0 hbb
      -- validated-ops? env0 (natop-needs op)
      rcases eval_global_inv hvalops with ⟨vvs, vd, hvvs, hvlook, _, hvbody⟩
      rw [hp.l_validated_ops] at hvlook; injection hvlook with hvd; subst hvd
      rcases evalList_2_inv hvvs with ⟨ve0, needs, rfl, hve0, hneeds⟩
      cases eval_var_eq hve0 rfl
      rcases eval_global_inv hneeds with ⟨ndvs, ndd, hndvs, hndlook, _, hndbody⟩
      rw [hp.l_natop_needs] at hndlook; injection hndlook with hndd; subst hndd
      rcases evalList_1_inv hndvs with ⟨vop3, rfl, hvop3⟩; cases eval_var_eq hvop3 rfl
      -- natop-equations-hold? s op name
      rcases eval_global_inv heqs with ⟨evs, ed, hevs, helook, _, hebody⟩
      rw [hp.l_natop_eqs_hold] at helook; injection helook with hed; subst hed
      rcases evalList_3_inv hevs with ⟨vs1, vop4, vn4, rfl, hvs1, hvop4, hvn4⟩
      cases eval_var_eq hvs1 rfl; cases eval_var_eq hvop4 rfl; cases eval_var_eq hvn4 rfl
      exact Or.inl ⟨op, name, envOff, env0, s, needs,
        hcnbody, hobody, hmbody, hibody, hNatOk, hTypedOk, hBoolOk, hndbody, hvbody, hebody⟩
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

/-- Helper: `length` on any KC list is non-negative (by `valSize`). -/
private theorem eval_length_nonneg {p : Prog} (hp : LitProg p) :
    ∀ (sz : Nat) (l : Val) (n : Int), valSize l ≤ sz →
      Eval p [("xs", l)] fn_length.body (Result.val (Val.int n)) → 0 ≤ n
  | 0, l, _, hsz, _ => by cases l <;> simp [valSize] at hsz
  | sz + 1, l, n, hsz, hl => by
      unfold fn_length at hl; dsimp only at hl
      rcases eval_matchE_inv hl with ⟨vx, hvx, hmx⟩; cases eval_var_eq hvx rfl
      cases hmx with
      | conHit _ _ _ _ _ _ _ _ _ _ hb =>
        have := eval_int_inv hb; injection this with h0; injection h0 with h0'; omega
      | conMiss _ _ _ _ _ _ _ _ hm2 =>
        cases hm2 with
        | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
          rcases vargs_2_of_len2 hlen with ⟨hd, tl, rfl⟩; subst heq
          rcases eval_prim_bin_int hb with ⟨v1, vrec, hv1, hvrec, hpr⟩
          have := eval_int_inv hv1; injection this with hv1'; subst hv1'
          cases vrec with
          | con _ _ => simp [evalPrim, typeError] at hpr
          | closure _ _ _ => simp [evalPrim, typeError] at hpr
          | int m =>
            simp only [evalPrim, Result.val.injEq, Val.int.injEq] at hpr
            rcases eval_global_inv hvrec with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
            rw [hp.l_length] at hglook; injection hglook with hgd; subst hgd
            rcases evalList_1_inv hgvs with ⟨vtl, rfl, hvtl⟩; cases eval_var_eq hvtl rfl
            simp only [valSize, valSize.valListSize, Nat.add_zero] at hsz
            have hm := eval_length_nonneg hp sz tl m (by omega) hgbody
            omega
        | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_nth_0_inv {p : Prog} {x0 x1 r0 : Val}
    (h : Eval p [("xs", encodeValList [x0, x1]), ("i", Val.int 0)] fn_nth.body (Result.val r0)) :
    r0 = x0 := by
  unfold fn_nth at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; cases eval_var_eq hvx rfl
  have hbc := matchClause_con_hit rfl hmx
  rcases eval_matchE_inv hbc with ⟨vc, hvc, hmc⟩
  rcases eval_prim_bin_int hvc with ⟨vi, v0, hvi, hv0, hpr⟩
  cases eval_var_eq hvi rfl
  have := eval_int_inv hv0; injection this with hv0'; subst hv0'
  simp only [evalPrim, beq_self_eq_true, Result.val.injEq] at hpr; subst hpr
  have hbt := matchClause_con_hit rfl hmc
  exact eval_var_eq hbt rfl

private theorem eval_nth_1_inv {p : Prog} (hp : LitProg p) {x0 x1 r1 : Val}
    (h : Eval p [("xs", encodeValList [x0, x1]), ("i", Val.int 1)] fn_nth.body (Result.val r1)) :
    r1 = x1 := by
  unfold fn_nth at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; cases eval_var_eq hvx rfl
  have hbc := matchClause_con_hit rfl hmx
  rcases eval_matchE_inv hbc with ⟨vc, hvc, hmc⟩
  rcases eval_prim_bin_int hvc with ⟨vi, v0, hvi, hv0, hpr⟩
  cases eval_var_eq hvi rfl
  have := eval_int_inv hv0; injection this with hv0'; subst hv0'
  simp only [evalPrim, Result.val.injEq] at hpr; subst hpr
  have hmc2 := matchClause_con_miss (by decide) hmc
  have hbf := matchClause_con_hit rfl hmc2
  rcases eval_global_inv hbf with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hp.l_nth] at hglook; injection hglook with hgd; subst hgd
  rcases evalList_2_inv hgvs with ⟨vtl, vsub, rfl, hvtl, hvsub⟩
  cases eval_var_eq hvtl rfl
  rcases eval_prim_bin_int hvsub with ⟨vi1, v1, hvi1, hv1, hprs⟩
  cases eval_var_eq hvi1 rfl
  have := eval_int_inv hv1; injection this with hv1'; subst hv1'
  simp only [evalPrim, Result.val.injEq] at hprs; subst hprs
  unfold fn_nth at hgbody; dsimp only at hgbody
  rcases eval_matchE_inv hgbody with ⟨vx2, hvx2, hmx2⟩; cases eval_var_eq hvx2 rfl
  have hbc2 := matchClause_con_hit rfl hmx2
  rcases eval_matchE_inv hbc2 with ⟨vc2, hvc2, hmc2'⟩
  rcases eval_prim_bin_int hvc2 with ⟨vi2, v02, hvi2, hv02, hpr2⟩
  cases eval_var_eq hvi2 rfl
  have := eval_int_inv hv02; injection this with hv02'; subst hv02'
  simp only [evalPrim, Result.val.injEq] at hpr2; subst hpr2
  have hbt2 := matchClause_con_hit rfl hmc2'
  exact eval_var_eq hbt2 rfl

/-- **O-LIT-2 (R-NATOP & A-EXT trust modes):**
    For any KC program extending `KCLitSlice` (`LitProg p`), if `natop-step s op c ls args`
    returns `(Some r)` with non-negative `whnf-nat-value` results `a, b : Nat`, then:
    1. `ls = []` and `args = [e0, e1]`,
    2. `NatShapeOk p env` (and `BoolShapeOk p env` if `op` is `beq`/`ble`) and
       `TypedConstIn p env c (natopTypeVal op) true` hold,
    3. `r = natopExpected op a b` (exact mathematical agreement with Lean's `Nat` ops), and
    4. Either `c` is validated (`constant-validated? = True`), OR the environment mode is
       `(NatAssume xs)` with `member? (Ext c) xs ⇓ (True)` (A-EXT soundness). -/
theorem O_LIT_2_natop_step_sound {p : Prog} (hp : LitProg p)
    (s : Val) (op : MNatOp) (c ls args r : Val)
    (h : Eval p [("s", s), ("op", encodeNatOp op), ("c", c), ("ls", ls), ("args", args)]
      fn_natop_step.body (Result.val (Val.con "Some" [r])))
    (hNonNeg : ∀ e v, Eval p [("s", s), ("e", e)]
      (Expr.global "whnf-nat-value" [Expr.var "s", Expr.var "e"]) (Result.val (Val.con "Some" [v])) →
      ∃ n : Nat, v = Val.int ↑n) :
    ∃ (env info e0 e1 : Val) (a b : Nat),
      Eval p [("s", s)] fn_scope_env.body (Result.val env) ∧
      EnvHasConst p env c info ∧
      ls = Val.con "Nil" [] ∧
      args = encodeValList [e0, e1] ∧
      NatShapeOk p env ∧
      (natopIsBool op = true → BoolShapeOk p env) ∧
      TypedConstIn p env c (natopTypeVal op) true ∧
      r = natopExpected op a b ∧
      (Eval p [("c", info)] fn_constant_validated_p.body (Result.val (Val.con "True" [])) ∨
       ∃ xs, Eval p [("env", env)] fn_env_mode.body (Result.val (Val.con "NatAssume" [xs])) ∧
             Eval p [("x", Val.con "Ext" [c]), ("xs", xs)] fn_member_p.body (Result.val (Val.con "True" []))) := by
  unfold fn_natop_step at h; dsimp only at h
  rcases eval_letE_inv h with ⟨env, henv, hb1⟩
  rcases eval_global_inv henv with ⟨svs, sd, hsvs, hslook, _, hsbody⟩
  rw [hp.l_scope_env] at hslook; injection hslook with hsd; subst hsd
  rcases evalList_1_inv hsvs with ⟨vs1, rfl, hvs1⟩; cases eval_var_eq hvs1 rfl
  rcases eval_matchE_inv hb1 with ⟨vopt, hvopt, hmopt⟩
  rcases eval_global_inv hvopt with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [hp.l_env_lookup] at hllook; injection hllook with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨ve1, vc1, rfl, hve1, hvc1⟩
  cases eval_var_eq hve1 rfl; cases eval_var_eq hvc1 rfl
  cases hmopt with
  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; simp at hr
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb2 =>
      rcases vargs_1_of_len1 hlen with ⟨info, rfl⟩; subst heq
      rcases eval_letE_inv hb2 with ⟨vval, hvval, hb3⟩
      rcases eval_global_inv hvval with ⟨vvs, vd, hvvs, hvlook, _, hvbody⟩
      rw [hp.l_constant_validated] at hvlook; injection hvlook with hvd; subst hvd
      rcases evalList_1_inv hvvs with ⟨vi, rfl, hvi⟩; cases eval_var_eq hvi rfl
      rcases eval_letE_inv hb3 with ⟨vallow, hvallow, hb4⟩
      rcases eval_matchE_inv hb4 with ⟨vcond, hvcond, hmcond⟩
      cases hmcond with
      | conMiss _ _ _ _ _ _ _ _ hmc2 =>
        cases hmc2 with
        | conHit _ _ _ _ _ _ _ _ _ _ hbf =>
          rcases eval_con_inv hbf with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; simp at hr
        | conMiss _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClause_nil_false
      | conHit _ _ _ _ _ _ cvargs _ cheq chlen hbt =>
        rw [vargs_nil_of_len0 chlen] at cheq; subst cheq
        -- Unpack the 6 conjuncts in vcond
        rcases eval_and_true_inv hvcond with ⟨hlen2, hr1⟩
        rcases eval_and_true_inv hr1 with ⟨hlsnil, hr2⟩
        rcases eval_and_true_inv hr2 with ⟨hvalOrAllow, hr3⟩
        rcases eval_and_true_inv hr3 with ⟨htyped, hr4⟩
        rcases eval_and_true_inv hr4 with ⟨hnatsh, hboolsh⟩
        -- 1. length args = 2
        rcases eval_int_eq_true_inv hlen2 with ⟨la, lb, hla, hlb, hleq⟩
        have := eval_int_inv hlb; injection this with hlb'; injection hlb' with hlb''; subst hlb''
        subst hleq
        rcases eval_global_inv hla with ⟨avs, ad, havs, halook, _, habody⟩
        rw [hp.l_length] at halook; injection halook with had; subst had
        rcases evalList_1_inv havs with ⟨vargs', rfl, hvargs'⟩; cases eval_var_eq hvargs' rfl
        -- Use clean 2-element inversion via eval_length_nonneg
        have ⟨e0, e1, hargs_eq⟩ : ∃ e0 e1, args = encodeValList [e0, e1] := by
          have step : ∀ {l : Val} {k : Int},
              Eval p [("xs", l)] fn_length.body (Result.val (Val.int k)) →
              (l = Val.con "Nil" [] ∧ k = 0) ∨
              (∃ hd tl, l = Val.con "Cons" [hd, tl] ∧
                Eval p [("xs", tl)] fn_length.body (Result.val (Val.int (k - 1)))) := by
            intro l k hl
            unfold fn_length at hl; dsimp only at hl
            rcases eval_matchE_inv hl with ⟨vx, hvx, hmx⟩; cases eval_var_eq hvx rfl
            cases hmx with
            | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
              rw [vargs_nil_of_len0 hlen] at heq; subst heq
              have := eval_int_inv hb; injection this with hk; injection hk with hk'
              exact Or.inl ⟨rfl, hk'⟩
            | conMiss _ _ _ _ _ _ _ _ hm2 =>
              cases hm2 with
              | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
                rcases vargs_2_of_len2 hlen with ⟨hd, tl, rfl⟩; subst heq
                rcases eval_prim_bin_int hb with ⟨v1, vrec, hv1, hvrec, hpr⟩
                have := eval_int_inv hv1; injection this with hv1'; subst hv1'
                cases vrec with
                | con _ _ => simp [evalPrim, typeError] at hpr
                | closure _ _ _ => simp [evalPrim, typeError] at hpr
                | int m =>
                  simp only [evalPrim, Result.val.injEq, Val.int.injEq] at hpr
                  rcases eval_global_inv hvrec with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
                  rw [hp.l_length] at hglook; injection hglook with hgd; subst hgd
                  rcases evalList_1_inv hgvs with ⟨vtl, rfl, hvtl⟩; cases eval_var_eq hvtl rfl
                  have hm : m = k - 1 := by omega
                  subst hm; exact Or.inr ⟨hd, tl, rfl, hgbody⟩
              | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false
          rcases step habody with ⟨_, h0⟩ | ⟨x0, r1, rfl, hlen_r1⟩
          · omega
          · rcases step hlen_r1 with ⟨_, h1⟩ | ⟨x1, r2, rfl, hlen_r2⟩
            · omega
            · rcases step hlen_r2 with ⟨rfl, _⟩ | ⟨_, r3, _, hlen_r3⟩
              · exact ⟨x0, x1, rfl⟩
              · have := eval_length_nonneg hp (valSize r3) r3 (2 - 1 - 1 - 1) (Nat.le_refl _) hlen_r3; omega
        subst hargs_eq
        -- 2. ls = Nil
        rcases eval_equal_true_inv hlsnil with ⟨vls1, vls2, hvls1, hvls2, hlseq⟩
        cases eval_var_eq hvls1 rfl
        rcases eval_con_inv hvls2 with ⟨vs0, hvs0, hvls2'⟩
        rw [evalList_nil_inv hvs0] at hvls2'; injection hvls2' with hvls2''; subst hvls2''; subst hlseq
        -- 3. NatShapeOk, BoolShapeOk, TypedConstIn
        have hNatOk : NatShapeOk p env := by
          rcases eval_global_inv hnatsh with ⟨vs, d, hvs, hlook, _, hnb⟩
          rw [hp.l_nat_shape] at hlook; injection hlook with hd; subst hd
          rcases evalList_1_inv hvs with ⟨ve, rfl, hve⟩; cases eval_var_eq hve rfl
          exact O_LIT_1_nat_shape_sound hp env hnb
        have hTypedOk : TypedConstIn p env c (natopTypeVal op) true := by
          rcases eval_global_inv htyped with ⟨vs, d, hvs, hlook, _, htb⟩
          rw [hp.l_typed_constant] at hlook; injection hlook with hd; subst hd
          rcases evalList_4_inv hvs with ⟨ve, vc2, vty, vtr, rfl, hve, hvc2, hvty, hvtr⟩
          cases eval_var_eq hve rfl; cases eval_var_eq hvc2 rfl
          rcases eval_global_inv hvty with ⟨tvs, td, htvs, htlook, _, htyb⟩
          rw [hp.l_natop_type] at htlook; injection htlook with htd; subst htd
          rcases evalList_1_inv htvs with ⟨vop1, rfl, hvop1⟩; cases eval_var_eq hvop1 rfl
          cases eval_natop_type_inv hp htyb
          rcases eval_con_inv hvtr with ⟨vs0', hvs0', hvtr'⟩
          rw [evalList_nil_inv hvs0'] at hvtr'; injection hvtr' with hvtr''; subst hvtr''
          exact eval_typed_constant_true_inv hp (defOnly := true) htb
        have hBoolOk : natopIsBool op = true → BoolShapeOk p env := by
          intro hbi
          rcases eval_or_true_inv hboolsh with hnot | ⟨_, hbs⟩
          · rcases eval_global_inv hnot with ⟨nvs', nd', hnvs', hnlook', _, hnb'⟩
            rw [hp.l_not] at hnlook'; injection hnlook' with hnd'; subst hnd'
            rcases evalList_1_inv hnvs' with ⟨vnb, rfl, hvnb⟩
            rcases eval_global_inv hvnb with ⟨bvs, bd, hbvs, hblook, _, hbb⟩
            rw [hp.l_natop_bool] at hblook; injection hblook with hbd; subst hbd
            rcases evalList_1_inv hbvs with ⟨vop2, rfl, hvop2⟩; cases eval_var_eq hvop2 rfl
            have := eval_natop_bool_inv hbb; rw [hbi] at this; subst this
            rcases eval_not_inv hnb' with ⟨_, hf⟩ | ⟨hf, _⟩ <;> simp [boolVal] at hf
          · rcases eval_global_inv hbs with ⟨bvs, bd, hbvs, hblook, _, hbb⟩
            rw [hp.l_bool_shape] at hblook; injection hblook with hbd; subst hbd
            rcases evalList_1_inv hbvs with ⟨ve0, rfl, hve0⟩; cases eval_var_eq hve0 rfl
            exact O_LIT_1_bool_shape_sound hp env hbb
        -- 4. whnf-nat-value on arg 0 and arg 1
        rcases eval_matchE_inv hbt with ⟨vwa, hvwa, hmwa⟩
        cases hmwa with
        | conHit _ _ _ _ _ _ _ _ _ _ hb =>
          rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; simp at hr
        | conMiss _ _ _ _ _ _ _ _ hmwa2 =>
          cases hmwa2 with
          | conHit _ _ _ _ _ _ wargs1 _ wheq1 whlen1 hba =>
            rcases vargs_1_of_len1 whlen1 with ⟨va, rfl⟩; subst wheq1
            rcases eval_matchE_inv hba with ⟨vwb, hvwb, hmwb⟩
            cases hmwb with
            | conHit _ _ _ _ _ _ _ _ _ _ hb =>
              rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; simp at hr
            | conMiss _ _ _ _ _ _ _ _ hmwb2 =>
              cases hmwb2 with
              | conHit _ _ _ _ _ _ wargs2 _ wheq2 whlen2 hbb =>
                rcases vargs_1_of_len1 whlen2 with ⟨vb, rfl⟩; subst wheq2
                -- cond: guard (aborts), need-extension (aborts), else (Some (natop-compute op a b))
                rcases eval_matchE_inv hbb with ⟨vgd, hvgd, hmgd⟩
                cases hmgd with
                | conHit _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab eval_abort_val_false
                | conMiss _ _ _ _ _ _ _ _ hmgd2 =>
                  cases hmgd2 with
                  | conHit _ _ _ _ _ _ _ _ _ _ hne_branch =>
                    rcases eval_matchE_inv hne_branch with ⟨vne, hvne, hmne⟩
                    cases hmne with
                    | conHit _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab eval_abort_val_false
                    | conMiss _ _ _ _ _ _ _ _ hmne2 =>
                      cases hmne2 with
                      | conHit _ _ _ _ _ _ nevargs _ neheq nehlen hcomp =>
                        rw [vargs_nil_of_len0 nehlen] at neheq; subst neheq
                        -- Extract natop-compute result
                        rcases eval_con_inv hcomp with ⟨cvs, hcvs, hcomp'⟩
                        rcases evalList_1_inv hcvs with ⟨vr, rfl, hvr⟩
                        injection hcomp' with hc1; injection hc1 with _ hc2; injection hc2 with hreq _; subst hreq
                        rcases eval_global_inv hvr with ⟨ncvs, ncd, hncvs, hnclook, _, hncbody⟩
                        rw [hp.l_natop_compute] at hnclook; injection hnclook with hncd; subst hncd
                        rcases evalList_3_inv hncvs with ⟨vop3, va3, vb3, rfl, hvop3, hva3, hvb3⟩
                        cases eval_var_eq hvop3 rfl; cases eval_var_eq hva3 rfl; cases eval_var_eq hvb3 rfl
                        -- Extract va = Val.int a and vb = Val.int b from hNonNeg
                        rcases eval_global_inv hvwa with ⟨w1vs, w1d, hw1vs, hw1look, hw1len, hw1b⟩
                        rcases evalList_2_inv hw1vs with ⟨ws1, we0, rfl, hws1, hwe0⟩
                        cases eval_var_eq hws1 rfl
                        rcases eval_global_inv hwe0 with ⟨n0vs, n0d, hn0vs, hn0look, _, hn0b⟩
                        rw [hp.l_nth] at hn0look; injection hn0look with hn0d; subst hn0d
                        rcases evalList_2_inv hn0vs with ⟨na0, ni0, rfl, hna0, hni0⟩
                        cases eval_var_eq hna0 rfl
                        have := eval_int_inv hni0; injection this with hni0'; subst hni0'
                        have he0_eq := eval_nth_0_inv hn0b; subst we0
                        have hwa_call : Eval p [("s", s), ("e", e0)]
                            (Expr.global "whnf-nat-value" [Expr.var "s", Expr.var "e"])
                            (Result.val (Val.con "Some" [va])) :=
                          Eval.global _ _ _ [s, e0] w1d _
                            (EvalList.cons _ _ _ s [e0] (Eval.var _ _ _ rfl)
                              (EvalList.cons _ _ _ e0 [] (Eval.var _ _ _ rfl) (EvalList.nil _)))
                            hw1look hw1len hw1b
                        rcases hNonNeg e0 va hwa_call with ⟨a, rfl⟩
                        rcases eval_global_inv hvwb with ⟨w2vs, w2d, hw2vs, hw2look, hw2len, hw2b⟩
                        rcases evalList_2_inv hw2vs with ⟨ws2, we1, rfl, hws2, hwe1⟩
                        cases eval_var_eq hws2 rfl
                        rcases eval_global_inv hwe1 with ⟨n1vs, n1d, hn1vs, hn1look, _, hn1b⟩
                        rw [hp.l_nth] at hn1look; injection hn1look with hn1d; subst hn1d
                        rcases evalList_2_inv hn1vs with ⟨na1, ni1, rfl, hna1, hni1⟩
                        cases eval_var_eq hna1 rfl
                        have := eval_int_inv hni1; injection this with hni1'; subst hni1'
                        have he1_eq := eval_nth_1_inv hp hn1b; subst we1
                        have hwb_call : Eval p [("s", s), ("e", e1)]
                            (Expr.global "whnf-nat-value" [Expr.var "s", Expr.var "e"])
                            (Result.val (Val.con "Some" [vb])) :=
                          Eval.global _ _ _ [s, e1] w2d _
                            (EvalList.cons _ _ _ s [e1] (Eval.var _ _ _ rfl)
                              (EvalList.cons _ _ _ e1 [] (Eval.var _ _ _ rfl) (EvalList.nil _)))
                            hw2look hw2len hw2b
                        rcases hNonNeg e1 vb hwb_call with ⟨b, rfl⟩
                        have hcomp_eq := O_LIT_2_natop_compute_sound hp op a b r hncbody
                        -- Extract trust-mode invariant (validated OR NatAssume with Ext c ∈ xs) from hvne = False
                        have hTrust : Eval p [("c", info)] fn_constant_validated_p.body (Result.val (Val.con "True" [])) ∨
                            ∃ xs, Eval p [("env", env)] fn_env_mode.body (Result.val (Val.con "NatAssume" [xs])) ∧
                                  Eval p [("x", Val.con "Ext" [c]), ("xs", xs)] fn_member_p.body (Result.val (Val.con "True" [])) := by
                          rcases eval_matchE_inv hvne with ⟨vnotval, hvnotval, hmnotval⟩
                          rcases eval_global_inv hvnotval with ⟨nvvs, nvd, hnvvs, hnvlook, _, hnvb⟩
                          rw [hp.l_not] at hnvlook; injection hnvlook with hnvd; subst hnvd
                          rcases evalList_1_inv hnvvs with ⟨vv, rfl, hvv⟩; cases eval_var_eq hvv rfl
                          rcases eval_not_inv hnvb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact Or.inl hvbody
                          · have hba_ne := matchClause_con_hit rfl hmnotval
                            rcases eval_matchE_inv hba_ne with ⟨valw, hvalw, hmalw⟩
                            cases eval_var_eq hvalw rfl
                            -- Unpack hvallow to connect vallow to env-mode
                            rcases eval_matchE_inv hvallow with ⟨vmode, hvmode, hmmode⟩
                            rcases eval_global_inv hvmode with ⟨mvs, md, hmvs, hmlook, _, hmb⟩
                            rw [hp.l_env_mode] at hmlook; injection hmlook with hmd; subst hmd
                            rcases evalList_1_inv hmvs with ⟨ve2, rfl, hve2⟩; cases eval_var_eq hve2 rfl
                            cases hmmode with
                            | conHit _ _ _ _ _ _ mvargs _ mheq mhlen hbm =>
                              rcases vargs_1_of_len1 mhlen with ⟨xs, rfl⟩; subst mheq
                              rcases eval_con_inv hbm with ⟨svs, hsvs, hbm'⟩
                              rcases evalList_1_inv hsvs with ⟨vxs, rfl, hvxs⟩; cases eval_var_eq hvxs rfl
                              injection hbm' with hbm''; subst hbm''
                              have hbm_mem := matchClause_con_hit rfl hmalw
                              rcases eval_global_inv hbm_mem with ⟨nmvs, nmd, hnmvs, hnmlook, _, hnmb⟩
                              rw [hp.l_not] at hnmlook; injection hnmlook with hnmd; subst hnmd
                              rcases evalList_1_inv hnmvs with ⟨vmem, rfl, hvmem⟩
                              rcases eval_not_inv hnmb with ⟨hmemT, _⟩ | ⟨_, hneT⟩
                              · subst hmemT
                                rcases eval_global_inv hvmem with ⟨memvs, memd, hmemvs, hmemlook, _, hmemb⟩
                                rw [hp.l_member_p] at hmemlook; injection hmemlook with hmemd; subst hmemd
                                rcases evalList_2_inv hmemvs with ⟨vext, vxs', rfl, hvext, hvxs'⟩
                                cases eval_var_eq hvxs' rfl
                                rcases eval_con_inv hvext with ⟨evs, hevs, hvext'⟩
                                rcases evalList_1_inv hevs with ⟨vc', rfl, hvc'⟩; cases eval_var_eq hvc' rfl
                                injection hvext' with hvext''; subst hvext''
                                exact Or.inr ⟨xs, hmb, hmemb⟩
                              · simp at hneT
                            | conMiss _ _ _ _ _ _ _ _ hmmode2 =>
                              have hbd := matchClause_default_inv hmmode2
                              rcases eval_con_inv hbd with ⟨vs0, hvs0, hbd'⟩
                              rw [evalList_nil_inv hvs0] at hbd'; injection hbd' with hbd''; subst hbd''
                              have hmalw2 := matchClause_con_miss (by decide) hmalw
                              have hbn := matchClause_con_hit rfl hmalw2
                              rcases eval_con_inv hbn with ⟨vs0', hvs0', hbn'⟩
                              rw [evalList_nil_inv hvs0'] at hbn'; simp at hbn'
                        exact ⟨env, info, e0, e1, a, b, hsbody, hlbody, rfl, rfl,
                          hNatOk, hBoolOk, hTypedOk, hcomp_eq, hTrust⟩
                      | conMiss _ _ _ _ _ _ _ _ hmne3 => exact absurd hmne3 matchClause_nil_false
                  | conMiss _ _ _ _ _ _ _ _ hmgd3 => exact absurd hmgd3 matchClause_nil_false
              | conMiss _ _ _ _ _ _ _ _ hmwb3 => exact absurd hmwb3 matchClause_nil_false
          | conMiss _ _ _ _ _ _ _ _ hmwa3 => exact absurd hmwa3 matchClause_nil_false
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

end Lean4Lisp.Proofs.O_LIT_1_2
