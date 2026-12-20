-- meta/proofs/O_CORE.lean -- Mechanised Lean 4 proofs of obligations O-STR-1,
-- O-RED-1, O-CONV-1, and O-INF-1 directly over the auto-exported KC AST of
-- kernel/context.kc, kernel/reduce.kc, kernel/defeq.kc, and kernel/infer.kc
-- (KCCoreSlice).
--
-- Proves (sorry-free, checked against Lean4Lisp.Kernel.prog and any kernel
-- program `p : Prog` extending KCCoreSlice via `CoreProg TT p`):
--   O-STR-1 (strengthening & weakening, kernel/context.kc, kernel/expr.kc, ADR-036):
--     1. O_STR_1_fvar_bound:
--          `fvar-bound e` returns an integer `b` strictly above every `(FVar k)`
--          occurring in `e` (and `0 ≤ b` when all free variables have level ≥ 0).
--     2. O_STR_1_scope_local:
--          `scope-local` returns the exact local at level `k` (`0 ≤ k < d`) and
--          never returns a value out of range.
--     3. O_STR_1_scope_push:
--          `scope-push` extends the context at level `d`, preserves `CtxOk`,
--          sets `lookup d = some entry`, and preserves all `< d` lookups.
--     4. O_STR_1_scope_truncate:
--          `scope-truncate s k` produces a prefix context `Γ'` (`CtxPrefix Γ' Γ`),
--          preserves `CtxOk`, keeps every free variable `< k` with identical
--          lookup, and by weakening (`TT.weaken_*`) every judgment derived in the
--          truncated scope holds in the original scope.
--   O-RED-1 (weak-head reduction soundness, kernel/reduce.kc, SPEC §5):
--     5. O_RED_1_head_step_sound:
--          `head-step s e ⇓ (Some e')` implies `TT.DefEq E Δ Γ e e'`
--          (R-BETA, R-ZETA, R-ZETA-FVAR, R-PROJ, R-IOTA/K/ETA, R-QUOT).
--     6. O_RED_1_whnf_core_sound / O_RED_1_reduce_core_sound / O_RED_1_whnf_sound:
--          `whnf-core`, `reduce-core`, and `whnf` preserve `TT.DefEq E Δ Γ`.
--   O-CONV-1 (definitional equality soundness, kernel/defeq.kc, SPEC §6):
--     7. O_CONV_1_defeq_sound:
--          `defeq s a b ⇓ (True)` implies `TT.DefEq E Δ Γ a b` (C-REFL, C-SORT,
--          C-LAM, C-PI, C-RED, C-PROOF-IRREL, C-CONST, C-APP, C-PROJ, C-ETA,
--          C-NATLIT/C-STRLIT, C-ETA-STRUCT, C-UNIT).
--     8. O_CONV_1_ensure_sort_sound / O_CONV_1_ensure_pi_sound / O_CONV_1_ensure_defeq_sound:
--          `ensure-sort`, `ensure-pi`, and `ensure-defeq` witness `DefEq` to
--          `Sort u`, `Pi d b`, and `actual` respectively.
--   O-INF-1 (type inference soundness, kernel/infer.kc, SPEC §4):
--     9. O_INF_1_infer_sound:
--          `infer s e ⇓ T` implies `TT.HasType E Δ Γ e T` (T-VAR, T-SORT,
--          T-CONST, T-PI, T-LAM, T-APP, T-LET, T-NATLIT, T-STRLIT, T-PROJ).
--    10. O_INF_1_check_expr_sound:
--          `check-expr s e T ⇓ _` implies `∃ T', TT.HasType E Δ Γ e T' ∧ TT.DefEq E Δ Γ T' T`.

import KCCoreSlice
import DeclTT

namespace Lean4Lisp.Proofs.O_CORE

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.CoreSlice
export Lean4Lisp.Proofs.DeclTT (encodeValList applyArgs dropList takeList CtxData CtxData.push CtxData.lookup CtxPrefix)

/-! ### 1. Program lookup lemmas (by reflection on `Lean4Lisp.Kernel.prog`) -/

section Lookups
set_option maxRecDepth 4096

theorem lookup_not                 : lookupProg prog "not" = some fn_not := rfl
theorem lookup_int_max             : lookupProg prog "int-max" = some fn_int_max := rfl
theorem lookup_length              : lookupProg prog "length" = some fn_length := rfl
theorem lookup_nth                 : lookupProg prog "nth" = some fn_nth := rfl
theorem lookup_drop                : lookupProg prog "drop" = some fn_drop := rfl
theorem lookup_take                : lookupProg prog "take" = some fn_take := rfl
theorem lookup_zip_pairs           : lookupProg prog "zip-pairs" = some fn_zip_pairs := rfl
theorem lookup_all_p               : lookupProg prog "all?" = some fn_all_p := rfl
theorem lookup_member_p            : lookupProg prog "member?" = some fn_member_p := rfl
theorem lookup_seq                 : lookupProg prog "seq" = some fn_seq := rfl
theorem lookup_scope_env           : lookupProg prog "scope-env" = some fn_scope_env := rfl
theorem lookup_scope_uparams       : lookupProg prog "scope-uparams" = some fn_scope_uparams := rfl
theorem lookup_scope_depth         : lookupProg prog "scope-depth" = some fn_scope_depth := rfl
theorem lookup_scope_push          : lookupProg prog "scope-push" = some fn_scope_push := rfl
theorem lookup_scope_truncate      : lookupProg prog "scope-truncate" = some fn_scope_truncate := rfl
theorem lookup_scope_local         : lookupProg prog "scope-local" = some fn_scope_local := rfl
theorem lookup_local_type          : lookupProg prog "local-type" = some fn_local_type := rfl
theorem lookup_app_head            : lookupProg prog "app-head" = some fn_app_head := rfl
theorem lookup_app_args            : lookupProg prog "app-args" = some fn_app_args := rfl
theorem lookup_app_args_onto       : lookupProg prog "app-args-onto" = some fn_app_args_onto := rfl
theorem lookup_apply_args          : lookupProg prog "apply-args" = some fn_apply_args := rfl
theorem lookup_fvar_bound          : lookupProg prog "fvar-bound" = some fn_fvar_bound := rfl
theorem lookup_bvars_below_p       : lookupProg prog "bvars-below?" = some fn_bvars_below_p := rfl
theorem lookup_has_fvar_p          : lookupProg prog "has-fvar?" = some fn_has_fvar_p := rfl
theorem lookup_literal_p           : lookupProg prog "literal?" = some fn_literal_p := rfl
theorem lookup_instantiate         : lookupProg prog "instantiate" = some fn_instantiate := rfl
theorem lookup_instantiate_many    : lookupProg prog "instantiate-many" = some fn_instantiate_many := rfl
theorem lookup_open_body           : lookupProg prog "open-body" = some fn_open_body := rfl
theorem lookup_abstract            : lookupProg prog "abstract" = some fn_abstract := rfl
theorem lookup_instantiate_levels  : lookupProg prog "instantiate-levels" = some fn_instantiate_levels := rfl
theorem lookup_level_equiv         : lookupProg prog "level-equiv" = some fn_level_equiv := rfl
theorem lookup_env_lookup          : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
theorem lookup_lookup_kind         : lookupProg prog "lookup-kind" = some fn_lookup_kind := rfl
theorem lookup_constant_name       : lookupProg prog "constant-name" = some fn_constant_name := rfl
theorem lookup_constant_kind       : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
theorem lookup_constant_uparams    : lookupProg prog "constant-uparams" = some fn_constant_uparams := rfl
theorem lookup_constant_type       : lookupProg prog "constant-type" = some fn_constant_type := rfl
theorem lookup_constant_value      : lookupProg prog "constant-value" = some fn_constant_value := rfl
theorem lookup_unfolds_p           : lookupProg prog "unfolds?" = some fn_unfolds_p := rfl
theorem lookup_projectable_p       : lookupProg prog "projectable?" = some fn_projectable_p := rfl
theorem lookup_structure_like_p    : lookupProg prog "structure-like?" = some fn_structure_like_p := rfl
theorem lookup_ctor_num_fields     : lookupProg prog "ctor-num-fields" = some fn_ctor_num_fields := rfl
theorem lookup_inductive_prop_p    : lookupProg prog "inductive-prop?" = some fn_inductive_prop_p := rfl
theorem lookup_inductive_v32_p     : lookupProg prog "inductive-v32?" = some fn_inductive_v32_p := rfl
theorem lookup_head_step           : lookupProg prog "head-step" = some fn_head_step := rfl
theorem lookup_beta_step           : lookupProg prog "beta-step" = some fn_beta_step := rfl
theorem lookup_whnf_core           : lookupProg prog "whnf-core" = some fn_whnf_core := rfl
theorem lookup_whnf_core_in        : lookupProg prog "whnf-core-in" = some fn_whnf_core_in := rfl
theorem lookup_reduce_core         : lookupProg prog "reduce-core" = some fn_reduce_core := rfl
theorem lookup_proj_step           : lookupProg prog "proj-step" = some fn_proj_step := rfl
theorem lookup_const_step          : lookupProg prog "const-step" = some fn_const_step := rfl
theorem lookup_iota_step           : lookupProg prog "iota-step" = some fn_iota_step := rfl
theorem lookup_ctor_num_params     : lookupProg prog "ctor-num-params" = some fn_ctor_num_params := rfl
theorem lookup_rec_level_subst     : lookupProg prog "rec-level-subst" = some fn_rec_level_subst := rfl
theorem lookup_find_rule           : lookupProg prog "find-rule" = some fn_find_rule := rfl
theorem lookup_constructor_app_p   : lookupProg prog "constructor-app?" = some fn_constructor_app_p := rfl
theorem lookup_k_major             : lookupProg prog "k-major" = some fn_k_major := rfl
theorem lookup_eta_prop_major      : lookupProg prog "eta-prop-major" = some fn_eta_prop_major := rfl
theorem lookup_eta_major           : lookupProg prog "eta-major" = some fn_eta_major := rfl
theorem lookup_struct_prop_p       : lookupProg prog "struct-prop?" = some fn_struct_prop_p := rfl
theorem lookup_eta_expand          : lookupProg prog "eta-expand" = some fn_eta_expand := rfl
theorem lookup_proj_list           : lookupProg prog "proj-list" = some fn_proj_list := rfl
theorem lookup_quot_step           : lookupProg prog "quot-step" = some fn_quot_step := rfl
theorem lookup_delta_info          : lookupProg prog "delta-info" = some fn_delta_info := rfl
theorem lookup_unfold              : lookupProg prog "unfold" = some fn_unfold := rfl
theorem lookup_whnf                : lookupProg prog "whnf" = some fn_whnf := rfl
theorem lookup_whnf_in             : lookupProg prog "whnf-in" = some fn_whnf_in := rfl
theorem lookup_whnf_expanded       : lookupProg prog "whnf-expanded" = some fn_whnf_expanded := rfl
theorem lookup_defeq               : lookupProg prog "defeq" = some fn_defeq := rfl
theorem lookup_defeq_in            : lookupProg prog "defeq-in" = some fn_defeq_in := rfl
theorem lookup_defeq_reduce        : lookupProg prog "defeq-reduce" = some fn_defeq_reduce := rfl
theorem lookup_beta_zeta           : lookupProg prog "beta-zeta" = some fn_beta_zeta := rfl
theorem lookup_proj_congr_p        : lookupProg prog "proj-congr?" = some fn_proj_congr_p := rfl
theorem lookup_proj_struct_eq_p    : lookupProg prog "proj-struct-eq?" = some fn_proj_struct_eq_p := rfl
theorem lookup_binder_defeq        : lookupProg prog "binder-defeq" = some fn_binder_defeq := rfl
theorem lookup_levels_equiv_p      : lookupProg prog "levels-equiv?" = some fn_levels_equiv_p := rfl
theorem lookup_args_defeq_p        : lookupProg prog "args-defeq?" = some fn_args_defeq_p := rfl
theorem lookup_app_congruence_p    : lookupProg prog "app-congruence?" = some fn_app_congruence_p := rfl
theorem lookup_proposition_p       : lookupProg prog "proposition?" = some fn_proposition_p := rfl
theorem lookup_proof_irrel_p       : lookupProg prog "proof-irrel?" = some fn_proof_irrel_p := rfl
theorem lookup_same_head_const_p   : lookupProg prog "same-head-const?" = some fn_same_head_const_p := rfl
theorem lookup_head_levels         : lookupProg prog "head-levels" = some fn_head_levels := rfl
theorem lookup_lazy_delta          : lookupProg prog "lazy-delta" = some fn_lazy_delta := rfl
theorem lookup_nat_step_now        : lookupProg prog "nat-step-now" = some fn_nat_step_now := rfl
theorem lookup_delta_step          : lookupProg prog "delta-step" = some fn_delta_step := rfl
theorem lookup_delta_class         : lookupProg prog "delta-class" = some fn_delta_class := rfl
theorem lookup_delta_order         : lookupProg prog "delta-order" = some fn_delta_order := rfl
theorem lookup_same_const_equiv_p  : lookupProg prog "same-const-equiv?" = some fn_same_const_equiv_p := rfl
theorem lookup_structural          : lookupProg prog "structural" = some fn_structural := rfl
theorem lookup_structural_rest     : lookupProg prog "structural-rest" = some fn_structural_rest := rfl
theorem lookup_eta_p               : lookupProg prog "eta?" = some fn_eta_p := rfl
theorem lookup_eta_rec_p           : lookupProg prog "eta-rec?" = some fn_eta_rec_p := rfl
theorem lookup_eta_rec_expand_p    : lookupProg prog "eta-rec-expand?" = some fn_eta_rec_expand_p := rfl
theorem lookup_eta_struct_p        : lookupProg prog "eta-struct?" = some fn_eta_struct_p := rfl
theorem lookup_eta_struct_partial_p : lookupProg prog "eta-struct-partial?" = some fn_eta_struct_partial_p := rfl
theorem lookup_projs_defeq_p       : lookupProg prog "projs-defeq?" = some fn_projs_defeq_p := rfl
theorem lookup_unit_like_p         : lookupProg prog "unit-like?" = some fn_unit_like_p := rfl
theorem lookup_unit_like_type_p    : lookupProg prog "unit-like-type?" = some fn_unit_like_type_p := rfl
theorem lookup_unit_like_fields_p  : lookupProg prog "unit-like-fields?" = some fn_unit_like_fields_p := rfl
theorem lookup_infer               : lookupProg prog "infer" = some fn_infer := rfl
theorem lookup_infer_in            : lookupProg prog "infer-in" = some fn_infer_in := rfl
theorem lookup_ensure_sort         : lookupProg prog "ensure-sort" = some fn_ensure_sort := rfl
theorem lookup_ensure_pi           : lookupProg prog "ensure-pi" = some fn_ensure_pi := rfl
theorem lookup_ensure_defeq        : lookupProg prog "ensure-defeq" = some fn_ensure_defeq := rfl
theorem lookup_well_scoped_p       : lookupProg prog "well-scoped?" = some fn_well_scoped_p := rfl
theorem lookup_check_expr          : lookupProg prog "check-expr" = some fn_check_expr := rfl
theorem lookup_infer_sort          : lookupProg prog "infer-sort" = some fn_infer_sort := rfl
theorem lookup_infer_const         : lookupProg prog "infer-const" = some fn_infer_const := rfl
theorem lookup_infer_pi            : lookupProg prog "infer-pi" = some fn_infer_pi := rfl
theorem lookup_infer_lam           : lookupProg prog "infer-lam" = some fn_infer_lam := rfl
theorem lookup_infer_app           : lookupProg prog "infer-app" = some fn_infer_app := rfl
theorem lookup_infer_let           : lookupProg prog "infer-let" = some fn_infer_let := rfl
theorem lookup_infer_proj          : lookupProg prog "infer-proj" = some fn_infer_proj := rfl
theorem lookup_proj_pi             : lookupProg prog "proj-pi" = some fn_proj_pi := rfl
theorem lookup_proj_args           : lookupProg prog "proj-args" = some fn_proj_args := rfl
theorem lookup_proj_fields         : lookupProg prog "proj-fields" = some fn_proj_fields := rfl

-- External literal.kc functions are absent from KCCoreSlice.
theorem lookup_nat_step_none            : lookupProg prog "nat-step" = none := rfl
theorem lookup_nat_lit_expand_none      : lookupProg prog "nat-lit-expand" = none := rfl
theorem lookup_str_lit_expand_none      : lookupProg prog "str-lit-expand" = none := rfl
theorem lookup_literal_defeq_none       : lookupProg prog "literal-defeq" = none := rfl
theorem lookup_nat_shape_p_none         : lookupProg prog "nat-shape?" = none := rfl
theorem lookup_str_shape_p_none         : lookupProg prog "str-shape?" = none := rfl
theorem lookup_str_any_shape_p_none     : lookupProg prog "str-any-shape?" = none := rfl
theorem lookup_str_shape_32_p_none      : lookupProg prog "str-shape-32?" = none := rfl
theorem lookup_byte_array_shape_p_none  : lookupProg prog "byte-array-shape?" = none := rfl
theorem lookup_byte_array_type_none     : lookupProg prog "byte-array-type" = none := rfl
theorem lookup_byte_array_data_expand_none : lookupProg prog "byte-array-data-expand" = none := rfl
theorem lookup_utf8_encode_none         : lookupProg prog "utf8-encode" = none := rfl

end Lookups

/-! ### 2. Height-indexed `EvalN` semantics and equivalence with `KC.Eval` -/

mutual
  /-- Derivation-height-bounded big-step semantics, equivalent to `KC.Eval`.
      Every compound rule increases height by 1, enabling simultaneous induction
      over mutually recursive kernel functions (`whnf-core`, `whnf`, `defeq`, `infer`). -/
  inductive EvalN (p : Prog) : Nat → Env → Expr → Result → Prop where
    | int (n : Nat) (env : Env) (k : Int) :
        EvalN p n env (Expr.int k) (Result.val (Val.int k))
    | var (n : Nat) (env : Env) (x : String) (v : Val) :
        lookupEnv env x = some v →
        EvalN p n env (Expr.var x) (Result.val v)
    | con (n : Nat) (env : Env) (tag : String) (args : List Expr) (vs : List Val) :
        EvalListN p n env args vs →
        EvalN p (n + 1) env (Expr.con tag args) (Result.val (Val.con tag vs))
    | lam (n : Nat) (env : Env) (params : List String) (body : Expr) :
        EvalN p n env (Expr.lam params body) (Result.val (Val.closure params body env))
    | prim (n : Nat) (env : Env) (op : String) (args : List Expr) (vs : List Val) (r : Result) :
        EvalListN p n env args vs →
        evalPrim op vs = r →
        EvalN p (n + 1) env (Expr.prim op args) r
    | global (n : Nat) (env : Env) (g : String) (args : List Expr) (vs : List Val)
        (d : FnDef) (r : Result) :
        EvalListN p n env args vs →
        lookupProg p g = some d →
        d.params.length = vs.length →
        EvalN p n (List.zip d.params vs) d.body r →
        EvalN p (n + 1) env (Expr.global g args) r
    | call (n : Nat) (env : Env) (fn : Expr) (args : List Expr)
        (params : List String) (body : Expr) (cenv : Env) (vs : List Val) (r : Result) :
        EvalN p n env fn (Result.val (Val.closure params body cenv)) →
        EvalListN p n env args vs →
        params.length = vs.length →
        EvalN p n (List.zip params vs ++ cenv) body r →
        EvalN p (n + 1) env (Expr.call fn args) r
    | letE (n : Nat) (env : Env) (x : String) (e1 e2 : Expr) (v : Val) (r : Result) :
        EvalN p n env e1 (Result.val v) →
        EvalN p n ((x, v) :: env) e2 r →
        EvalN p (n + 1) env (Expr.letE x e1 e2) r
    | abort (n : Nat) (env : Env) (te pe : Expr) (tv pv : Val) :
        EvalN p n env te (Result.val tv) →
        EvalN p n env pe (Result.val pv) →
        EvalN p (n + 1) env (Expr.abort te pe) (Result.abort tv pv)
    | matchE (n : Nat) (env : Env) (scrut : Expr) (clauses : List Clause) (v : Val) (r : Result) :
        EvalN p n env scrut (Result.val v) →
        MatchClauseN p n env v clauses r →
        EvalN p (n + 1) env (Expr.matchE scrut clauses) r

  inductive EvalListN (p : Prog) : Nat → Env → List Expr → List Val → Prop where
    | nil (n : Nat) (env : Env) : EvalListN p n env [] []
    | cons (n : Nat) (env : Env) (e : Expr) (es : List Expr) (v : Val) (vs : List Val) :
        EvalN p n env e (Result.val v) →
        EvalListN p n env es vs →
        EvalListN p (n + 1) env (e :: es) (v :: vs)

  inductive MatchClauseN (p : Prog) : Nat → Env → Val → List Clause → Result → Prop where
    | default (n : Nat) (env : Env) (v : Val) (body : Expr) (rest : List Clause) (r : Result) :
        EvalN p n env body r →
        MatchClauseN p (n + 1) env v (Clause.default body :: rest) r
    | conHit (n : Nat) (env : Env) (v : Val) (tag : String) (vars : List String)
        (body : Expr) (rest : List Clause) (vargs : List Val) (r : Result) :
        v = Val.con tag vargs →
        vars.length = vargs.length →
        EvalN p n (List.zip vars vargs ++ env) body r →
        MatchClauseN p (n + 1) env v (Clause.con tag vars body :: rest) r
    | conMiss (n : Nat) (env : Env) (v : Val) (tag : String) (vars : List String)
        (body : Expr) (rest : List Clause) (r : Result) :
        (∀ vargs, v = Val.con tag vargs → vars.length ≠ vargs.length) →
        MatchClauseN p n env v rest r →
        MatchClauseN p (n + 1) env v (Clause.con tag vars body :: rest) r
end

theorem evalN_mono {p : Prog} {n m : Nat} {env : Env} {e : Expr} {r : Result}
    (h : EvalN p n env e r) (hle : n ≤ m) : EvalN p m env e r :=
  @EvalN.rec p
    (fun n env e r _ => ∀ m, n ≤ m → EvalN p m env e r)
    (fun n env es vs _ => ∀ m, n ≤ m → EvalListN p m env es vs)
    (fun n env v cs r _ => ∀ m, n ≤ m → MatchClauseN p m env v cs r)
    (fun _ env k m _ => EvalN.int m env k)
    (fun _ env x v hv m _ => EvalN.var m env x v hv)
    (fun _ env tag args vs _ ih m hle => by
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' => exact EvalN.con m' env tag args vs (ih m' (Nat.le_of_succ_le_succ hle)))
    (fun _ env params body m _ => EvalN.lam m env params body)
    (fun _ env op args vs r _ hp ih m hle => by
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' => exact EvalN.prim m' env op args vs r (ih m' (Nat.le_of_succ_le_succ hle)) hp)
    (fun _ env g args vs d r _ hlook hlen _ ihvs ihb m hle => by
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact EvalN.global m' env g args vs d r (ihvs m' h') hlook hlen (ihb m' h'))
    (fun _ env fn args params body cenv vs r _ _ hlen _ ihfn ihvs ihb m hle => by
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact EvalN.call m' env fn args params body cenv vs r (ihfn m' h') (ihvs m' h') hlen (ihb m' h'))
    (fun _ env x e1 e2 v r _ _ ih1 ih2 m hle => by
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact EvalN.letE m' env x e1 e2 v r (ih1 m' h') (ih2 m' h'))
    (fun _ env te pe tv pv _ _ iht ihp m hle => by
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact EvalN.abort m' env te pe tv pv (iht m' h') (ihp m' h'))
    (fun _ env scrut clauses v r _ _ ihs ihm m hle => by
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact EvalN.matchE m' env scrut clauses v r (ihs m' h') (ihm m' h'))
    (fun _ env m _ => EvalListN.nil m env)
    (fun _ env e es v vs _ _ ihe ihes m hle => by
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact EvalListN.cons m' env e es v vs (ihe m' h') (ihes m' h'))
    (fun _ env v body rest r _ ihb m hle => by
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' =>
        exact MatchClauseN.default m' env v body rest r (ihb m' (Nat.le_of_succ_le_succ hle)))
    (fun _ env v tag vars body rest vargs r heq hlen _ ihb m hle => by
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' =>
        exact MatchClauseN.conHit m' env v tag vars body rest vargs r heq hlen (ihb m' (Nat.le_of_succ_le_succ hle)))
    (fun _ env v tag vars body rest r hmiss _ ihr m hle => by
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' =>
        exact MatchClauseN.conMiss m' env v tag vars body rest r hmiss (ihr m' (Nat.le_of_succ_le_succ hle)))
    n env e r h m hle

private theorem evalListN_mono {p : Prog} {n m : Nat} {env : Env} {es : List Expr} {vs : List Val}
    (h : EvalListN p n env es vs) (hle : n ≤ m) : EvalListN p m env es vs := by
  induction es generalizing n m vs with
  | nil => cases h; exact EvalListN.nil m env
  | cons e rest ih =>
    cases h with
    | cons n' _ _ _ v vs' he hrest =>
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact EvalListN.cons m' env e rest v vs' (evalN_mono he h') (ih hrest h')

private theorem matchClauseN_mono {p : Prog} {n m : Nat} {env : Env} {v : Val}
    {cs : List Clause} {r : Result}
    (h : MatchClauseN p n env v cs r) (hle : n ≤ m) : MatchClauseN p m env v cs r := by
  induction cs generalizing n m with
  | nil => cases h
  | cons c rest ih =>
    cases h with
    | default n' _ _ body _ _ hb =>
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' => exact MatchClauseN.default m' env v body rest r (evalN_mono hb (Nat.le_of_succ_le_succ hle))
    | conHit n' _ _ tag vars body _ vargs _ heq hlen hb =>
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' => exact MatchClauseN.conHit m' env v tag vars body rest vargs r heq hlen (evalN_mono hb (Nat.le_of_succ_le_succ hle))
    | conMiss n' _ _ tag vars body _ _ hmiss hrest =>
      cases m with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' => exact MatchClauseN.conMiss m' env v tag vars body rest r hmiss (ih hrest (Nat.le_of_succ_le_succ hle))

theorem evalN_to_eval {p : Prog} {n : Nat} {env : Env} {e : Expr} {r : Result}
    (h : EvalN p n env e r) : Eval p env e r :=
  @EvalN.rec p
    (fun _ env e r _ => Eval p env e r)
    (fun _ env es vs _ => EvalList p env es vs)
    (fun _ env v cs r _ => MatchClause p env v cs r)
    (fun _ env k => Eval.int env k)
    (fun _ env x v hv => Eval.var env x v hv)
    (fun _ env tag args vs _ ih => Eval.con env tag args vs ih)
    (fun _ env params body => Eval.lam env params body)
    (fun _ env op args vs r _ hp ih => Eval.prim env op args vs r ih hp)
    (fun _ env g args vs d r _ hlook hlen _ ihvs ihb => Eval.global env g args vs d r ihvs hlook hlen ihb)
    (fun _ env fn args params body cenv vs r _ _ hlen _ ihfn ihvs ihb =>
      Eval.call env fn args params body cenv vs r ihfn ihvs hlen ihb)
    (fun _ env x e1 e2 v r _ _ ih1 ih2 => Eval.letE env x e1 e2 v r ih1 ih2)
    (fun _ env te pe tv pv _ _ iht ihp => Eval.abort env te pe tv pv iht ihp)
    (fun _ env scrut clauses v r _ _ ihs ihm => Eval.matchE env scrut clauses v r ihs ihm)
    (fun _ env => EvalList.nil env)
    (fun _ env e es v vs _ _ ihe ihes => EvalList.cons env e es v vs ihe ihes)
    (fun _ env v body rest r _ ihb => MatchClause.default env v body rest r ihb)
    (fun _ env v tag vars body rest vargs r heq hlen _ ihb =>
      MatchClause.conHit env v tag vars body rest vargs r heq hlen ihb)
    (fun _ env v tag vars body rest r hmiss _ ihr =>
      MatchClause.conMiss env v tag vars body rest r hmiss ihr)
    n env e r h

theorem eval_to_evalN {p : Prog} {env : Env} {e : Expr} {r : Result}
    (h : Eval p env e r) : ∃ n, EvalN p n env e r :=
  @Eval.rec p
    (fun env e r _ => ∃ n, EvalN p n env e r)
    (fun env es vs _ => ∃ n, EvalListN p n env es vs)
    (fun env v cs r _ => ∃ n, MatchClauseN p n env v cs r)
    (fun env k => ⟨0, EvalN.int 0 env k⟩)
    (fun env x v hv => ⟨0, EvalN.var 0 env x v hv⟩)
    (fun env tag args vs _ ⟨n, ih⟩ => ⟨n + 1, EvalN.con n env tag args vs ih⟩)
    (fun env params body => ⟨0, EvalN.lam 0 env params body⟩)
    (fun env op args vs r _ hp ⟨n, ih⟩ => ⟨n + 1, EvalN.prim n env op args vs r ih hp⟩)
    (fun env g args vs d r _ hlook hlen _ ⟨n1, ihvs⟩ ⟨n2, ihb⟩ =>
      let m := Nat.max n1 n2
      ⟨m + 1, EvalN.global m env g args vs d r
        (evalListN_mono ihvs (Nat.le_max_left _ _)) hlook hlen
        (evalN_mono ihb (Nat.le_max_right _ _))⟩)
    (fun env fn args params body cenv vs r _ _ hlen _ ⟨n1, ihfn⟩ ⟨n2, ihvs⟩ ⟨n3, ihb⟩ =>
      let m := Nat.max n1 (Nat.max n2 n3)
      ⟨m + 1, EvalN.call m env fn args params body cenv vs r
        (evalN_mono ihfn (Nat.le_max_left _ _))
        (evalListN_mono ihvs (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
        hlen
        (evalN_mono ihb (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))⟩)
    (fun env x e1 e2 v r _ _ ⟨n1, ih1⟩ ⟨n2, ih2⟩ =>
      let m := Nat.max n1 n2
      ⟨m + 1, EvalN.letE m env x e1 e2 v r
        (evalN_mono ih1 (Nat.le_max_left _ _))
        (evalN_mono ih2 (Nat.le_max_right _ _))⟩)
    (fun env te pe tv pv _ _ ⟨n1, iht⟩ ⟨n2, ihp⟩ =>
      let m := Nat.max n1 n2
      ⟨m + 1, EvalN.abort m env te pe tv pv
        (evalN_mono iht (Nat.le_max_left _ _))
        (evalN_mono ihp (Nat.le_max_right _ _))⟩)
    (fun env scrut clauses v r _ _ ⟨n1, ihs⟩ ⟨n2, ihm⟩ =>
      let m := Nat.max n1 n2
      ⟨m + 1, EvalN.matchE m env scrut clauses v r
        (evalN_mono ihs (Nat.le_max_left _ _))
        (matchClauseN_mono ihm (Nat.le_max_right _ _))⟩)
    (fun env => ⟨0, EvalListN.nil 0 env⟩)
    (fun env e es v vs _ _ ⟨n1, ihe⟩ ⟨n2, ihes⟩ =>
      let m := Nat.max n1 n2
      ⟨m + 1, EvalListN.cons m env e es v vs
        (evalN_mono ihe (Nat.le_max_left _ _))
        (evalListN_mono ihes (Nat.le_max_right _ _))⟩)
    (fun env v body rest r _ ⟨n, ihb⟩ => ⟨n + 1, MatchClauseN.default n env v body rest r ihb⟩)
    (fun env v tag vars body rest vargs r heq hlen _ ⟨n, ihb⟩ =>
      ⟨n + 1, MatchClauseN.conHit n env v tag vars body rest vargs r heq hlen ihb⟩)
    (fun env v tag vars body rest r hmiss _ ⟨n, ihr⟩ =>
      ⟨n + 1, MatchClauseN.conMiss n env v tag vars body rest r hmiss ihr⟩)
    env e r h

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

/-! ### 3. `EvalN` inversion helpers and `valEq` soundness -/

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

private theorem evalN_var_inv {p : Prog} {n : Nat} {env : Env} {x : String} {r : Result}
    (h : EvalN p n env (Expr.var x) r) :
    ∃ v, lookupEnv env x = some v ∧ r = Result.val v := by
  cases h with | var _ _ _ v hv => exact ⟨v, hv, rfl⟩

private theorem evalN_var_eq {p : Prog} {n : Nat} {env : Env} {x : String} {v w : Val}
    (h : EvalN p n env (Expr.var x) (Result.val w))
    (hl : lookupEnv env x = some v) : w = v := by
  rcases evalN_var_inv h with ⟨v', hl', he⟩
  rw [hl] at hl'; injection hl' with hv; injection he with he'; rw [he', hv]

private theorem evalN_int_inv {p : Prog} {n : Nat} {env : Env} {k : Int} {r : Result}
    (h : EvalN p n env (Expr.int k) r) : r = Result.val (Val.int k) := by
  cases h; rfl

private theorem evalN_con_inv {p : Prog} {n : Nat} {env : Env} {tag : String} {args : List Expr} {r : Result}
    (h : EvalN p n env (Expr.con tag args) r) :
    ∃ n', n' < n ∧ ∃ vs, EvalListN p n' env args vs ∧ r = Result.val (Val.con tag vs) := by
  cases h with | con n' _ _ _ vs hvs => exact ⟨n', Nat.lt_succ_self n', vs, hvs, rfl⟩

private theorem evalN_prim_inv {p : Prog} {n : Nat} {env : Env} {op : String} {args : List Expr} {r : Result}
    (h : EvalN p n env (Expr.prim op args) r) :
    ∃ n', n' < n ∧ ∃ vs, EvalListN p n' env args vs ∧ evalPrim op vs = r := by
  cases h with | prim n' _ _ _ vs _ hvs hp => exact ⟨n', Nat.lt_succ_self n', vs, hvs, hp⟩

private theorem evalN_global_inv {p : Prog} {n : Nat} {env : Env} {g : String} {args : List Expr} {r : Result}
    (h : EvalN p n env (Expr.global g args) r) :
    ∃ n', n' < n ∧ ∃ vs d, EvalListN p n' env args vs ∧ lookupProg p g = some d ∧
      d.params.length = vs.length ∧ EvalN p n' (List.zip d.params vs) d.body r := by
  cases h with
  | global n' _ _ _ vs d _ hvs hlook hlen hb =>
    exact ⟨n', Nat.lt_succ_self n', vs, d, hvs, hlook, hlen, hb⟩

private theorem evalN_letE_inv {p : Prog} {n : Nat} {env : Env} {x : String} {e1 e2 : Expr} {r : Result}
    (h : EvalN p n env (Expr.letE x e1 e2) r) :
    ∃ n', n' < n ∧ ∃ v, EvalN p n' env e1 (Result.val v) ∧ EvalN p n' ((x, v) :: env) e2 r := by
  cases h with | letE n' _ _ _ _ v _ h1 h2 => exact ⟨n', Nat.lt_succ_self n', v, h1, h2⟩

private theorem evalN_matchE_inv {p : Prog} {n : Nat} {env : Env} {scrut : Expr} {clauses : List Clause} {r : Result}
    (h : EvalN p n env (Expr.matchE scrut clauses) r) :
    ∃ n', n' < n ∧ ∃ v, EvalN p n' env scrut (Result.val v) ∧ MatchClauseN p n' env v clauses r := by
  cases h with | matchE n' _ _ _ v _ hs hm => exact ⟨n', Nat.lt_succ_self n', v, hs, hm⟩

private theorem evalN_abort_val_false {p : Prog} {n : Nat} {env : Env} {te pe : Expr} {v : Val}
    (h : EvalN p n env (Expr.abort te pe) (Result.val v)) : False := by
  cases h

private theorem evalListN_nil_inv {p : Prog} {n : Nat} {env : Env} {vs : List Val}
    (h : EvalListN p n env [] vs) : vs = [] := by
  cases h; rfl

private theorem evalListN_cons_inv {p : Prog} {n : Nat} {env : Env} {e : Expr} {es : List Expr} {vs : List Val}
    (h : EvalListN p n env (e :: es) vs) :
    ∃ n', n' < n ∧ ∃ v vs', vs = v :: vs' ∧ EvalN p n' env e (Result.val v) ∧ EvalListN p n' env es vs' := by
  cases h with | cons n' _ _ _ v vs' he hes => exact ⟨n', Nat.lt_succ_self n', v, vs', rfl, he, hes⟩

private theorem evalListN_1_inv {p : Prog} {n : Nat} {env : Env} {e1 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1] vs) :
    ∃ n', n' < n ∧ ∃ v1, vs = [v1] ∧ EvalN p n' env e1 (Result.val v1) := by
  rcases evalListN_cons_inv h with ⟨n1, hn1, v1, rest, rfl, h1, hrest⟩
  rw [evalListN_nil_inv hrest]
  exact ⟨n1, hn1, v1, rfl, h1⟩

private theorem evalListN_2_inv {p : Prog} {n : Nat} {env : Env} {e1 e2 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2] vs) :
    ∃ n1 n2, n1 < n ∧ n2 < n ∧ ∃ v1 v2, vs = [v1, v2] ∧
      EvalN p n1 env e1 (Result.val v1) ∧ EvalN p n2 env e2 (Result.val v2) := by
  rcases evalListN_cons_inv h with ⟨n1, hn1, v1, rest, rfl, h1, hrest⟩
  rcases evalListN_1_inv hrest with ⟨n2, hn2, v2, rfl, h2⟩
  exact ⟨n1, n2, hn1, Nat.lt_trans hn2 hn1, v1, v2, rfl, h1, h2⟩

private theorem evalListN_3_inv {p : Prog} {n : Nat} {env : Env} {e1 e2 e3 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2, e3] vs) :
    ∃ n1 n2 n3, n1 < n ∧ n2 < n ∧ n3 < n ∧ ∃ v1 v2 v3, vs = [v1, v2, v3] ∧
      EvalN p n1 env e1 (Result.val v1) ∧ EvalN p n2 env e2 (Result.val v2) ∧
      EvalN p n3 env e3 (Result.val v3) := by
  rcases evalListN_cons_inv h with ⟨n1, hn1, v1, rest, rfl, h1, hrest⟩
  rcases evalListN_2_inv hrest with ⟨n2, n3, hn2, hn3, v2, v3, rfl, h2, h3⟩
  exact ⟨n1, n2, n3, hn1, Nat.lt_trans hn2 hn1, Nat.lt_trans hn3 hn1, v1, v2, v3, rfl, h1, h2, h3⟩

private theorem evalListN_4_inv {p : Prog} {n : Nat} {env : Env} {e1 e2 e3 e4 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2, e3, e4] vs) :
    ∃ n1 n2 n3 n4, n1 < n ∧ n2 < n ∧ n3 < n ∧ n4 < n ∧ ∃ v1 v2 v3 v4, vs = [v1, v2, v3, v4] ∧
      EvalN p n1 env e1 (Result.val v1) ∧ EvalN p n2 env e2 (Result.val v2) ∧
      EvalN p n3 env e3 (Result.val v3) ∧ EvalN p n4 env e4 (Result.val v4) := by
  rcases evalListN_cons_inv h with ⟨n1, hn1, v1, rest, rfl, h1, hrest⟩
  rcases evalListN_3_inv hrest with ⟨n2, n3, n4, hn2, hn3, hn4, v2, v3, v4, rfl, h2, h3, h4⟩
  exact ⟨n1, n2, n3, n4, hn1, Nat.lt_trans hn2 hn1, Nat.lt_trans hn3 hn1, Nat.lt_trans hn4 hn1,
    v1, v2, v3, v4, rfl, h1, h2, h3, h4⟩

private theorem evalListN_5_inv {p : Prog} {n : Nat} {env : Env} {e1 e2 e3 e4 e5 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2, e3, e4, e5] vs) :
    ∃ n1 n2 n3 n4 n5, n1 < n ∧ n2 < n ∧ n3 < n ∧ n4 < n ∧ n5 < n ∧
      ∃ v1 v2 v3 v4 v5, vs = [v1, v2, v3, v4, v5] ∧
      EvalN p n1 env e1 (Result.val v1) ∧ EvalN p n2 env e2 (Result.val v2) ∧
      EvalN p n3 env e3 (Result.val v3) ∧ EvalN p n4 env e4 (Result.val v4) ∧
      EvalN p n5 env e5 (Result.val v5) := by
  rcases evalListN_cons_inv h with ⟨n1, hn1, v1, rest, rfl, h1, hrest⟩
  rcases evalListN_4_inv hrest with ⟨n2, n3, n4, n5, hn2, hn3, hn4, hn5, v2, v3, v4, v5, rfl, h2, h3, h4, h5⟩
  exact ⟨n1, n2, n3, n4, n5, hn1, Nat.lt_trans hn2 hn1, Nat.lt_trans hn3 hn1,
    Nat.lt_trans hn4 hn1, Nat.lt_trans hn5 hn1, v1, v2, v3, v4, v5, rfl, h1, h2, h3, h4, h5⟩

private theorem evalListN_7_inv {p : Prog} {n : Nat} {env : Env}
    {e1 e2 e3 e4 e5 e6 e7 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2, e3, e4, e5, e6, e7] vs) :
    ∃ n1 n2 n3 n4 n5 n6 n7,
      n1 < n ∧ n2 < n ∧ n3 < n ∧ n4 < n ∧ n5 < n ∧ n6 < n ∧ n7 < n ∧
      ∃ v1 v2 v3 v4 v5 v6 v7, vs = [v1, v2, v3, v4, v5, v6, v7] ∧
      EvalN p n1 env e1 (Result.val v1) ∧ EvalN p n2 env e2 (Result.val v2) ∧
      EvalN p n3 env e3 (Result.val v3) ∧ EvalN p n4 env e4 (Result.val v4) ∧
      EvalN p n5 env e5 (Result.val v5) ∧ EvalN p n6 env e6 (Result.val v6) ∧
      EvalN p n7 env e7 (Result.val v7) := by
  rcases evalListN_cons_inv h with ⟨n1, hn1, v1, r1, rfl, h1, hr1⟩
  rcases evalListN_cons_inv hr1 with ⟨n2, hn2, v2, r2, rfl, h2, hr2⟩
  rcases evalListN_5_inv hr2 with ⟨n3, n4, n5, n6, n7, hn3, hn4, hn5, hn6, hn7, v3, v4, v5, v6, v7, rfl, h3, h4, h5, h6, h7⟩
  have hn2' := Nat.lt_trans hn2 hn1
  exact ⟨n1, n2, n3, n4, n5, n6, n7, hn1, hn2',
    Nat.lt_trans hn3 hn2', Nat.lt_trans hn4 hn2', Nat.lt_trans hn5 hn2',
    Nat.lt_trans hn6 hn2', Nat.lt_trans hn7 hn2',
    v1, v2, v3, v4, v5, v6, v7, rfl, h1, h2, h3, h4, h5, h6, h7⟩

private theorem matchClauseN_con_hit {p : Prog} {n : Nat} {env : Env} {tag : String} {vars : List String}
    {body : Expr} {rest : List Clause} {vargs : List Val} {r : Result}
    (hlen : vars.length = vargs.length)
    (h : MatchClauseN p n env (Val.con tag vargs) (Clause.con tag vars body :: rest) r) :
    ∃ n', n' < n ∧ EvalN p n' (List.zip vars vargs ++ env) body r := by
  cases h with
  | conHit n' _ _ _ _ _ _ _ _ heq _ hb =>
    injection heq with _ hv; subst hv; exact ⟨n', Nat.lt_succ_self n', hb⟩
  | conMiss _ _ _ _ _ _ _ _ hmiss _ =>
    exact absurd hlen (hmiss vargs rfl)

private theorem matchClauseN_con_miss {p : Prog} {n : Nat} {env : Env} {t1 t2 : String} {vargs : List Val}
    {vars : List String} {body : Expr} {rest : List Clause} {r : Result}
    (hne : t1 ≠ t2)
    (h : MatchClauseN p n env (Val.con t1 vargs) (Clause.con t2 vars body :: rest) r) :
    ∃ n', n' < n ∧ MatchClauseN p n' env (Val.con t1 vargs) rest r := by
  cases h with
  | conHit _ _ _ _ _ _ _ _ _ heq _ _ =>
    injection heq with ht; exact absurd ht hne
  | conMiss n' _ _ _ _ _ _ _ _ hrest => exact ⟨n', Nat.lt_succ_self n', hrest⟩

private theorem matchClauseN_default_inv {p : Prog} {n : Nat} {env : Env} {v : Val} {body : Expr}
    {rest : List Clause} {r : Result}
    (h : MatchClauseN p n env v (Clause.default body :: rest) r) :
    ∃ n', n' < n ∧ EvalN p n' env body r := by
  cases h with | default n' _ _ _ _ _ hb => exact ⟨n', Nat.lt_succ_self n', hb⟩

private theorem matchClauseN_nil_false {p : Prog} {n : Nat} {env : Env} {v : Val} {r : Result}
    (h : MatchClauseN p n env v [] r) : False := by
  cases h

private theorem vargs_0 {vargs : List Val} (h : ([] : List String).length = vargs.length) :
    vargs = [] := by
  cases vargs with | nil => rfl | cons _ _ => simp at h

private theorem vargs_1 {x : String} {vargs : List Val}
    (h : ([x] : List String).length = vargs.length) : ∃ v1, vargs = [v1] := by
  cases vargs with
  | nil => simp at h
  | cons v1 r => cases r with | nil => exact ⟨v1, rfl⟩ | cons _ _ => simp at h

private theorem vargs_2 {x y : String} {vargs : List Val}
    (h : ([x, y] : List String).length = vargs.length) : ∃ v1 v2, vargs = [v1, v2] := by
  cases vargs with
  | nil => simp at h
  | cons v1 r1 =>
    cases r1 with
    | nil => simp at h
    | cons v2 r2 => cases r2 with | nil => exact ⟨v1, v2, rfl⟩ | cons _ _ => simp at h

private theorem vargs_3 {x y z : String} {vargs : List Val}
    (h : ([x, y, z] : List String).length = vargs.length) : ∃ v1 v2 v3, vargs = [v1, v2, v3] := by
  cases vargs with
  | nil => simp at h
  | cons v1 r1 =>
    cases r1 with
    | nil => simp at h
    | cons v2 r2 =>
      cases r2 with
      | nil => simp at h
      | cons v3 r3 => cases r3 with | nil => exact ⟨v1, v2, v3, rfl⟩ | cons _ _ => simp at h

private theorem vargs_4 {a b c d : String} {vargs : List Val}
    (h : ([a, b, c, d] : List String).length = vargs.length) : ∃ v1 v2 v3 v4, vargs = [v1, v2, v3, v4] := by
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
        | cons v4 r4 => cases r4 with | nil => exact ⟨v1, v2, v3, v4, rfl⟩ | cons _ _ => simp at h

private theorem vargs_7 {a b c d e f g : String} {vargs : List Val}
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
                cases r7 with | nil => exact ⟨v1, v2, v3, v4, v5, v6, v7, rfl⟩ | cons _ _ => simp at h

private theorem evalN_and_true_inv {p : Prog} {n : Nat} {env : Env} {e1 e2 : Expr}
    (h : EvalN p n env
      (Expr.matchE e1 [Clause.con "True" [] e2, Clause.con "False" [] (Expr.con "False" [])])
      (Result.val (Val.con "True" []))) :
    ∃ n1 n2, n1 < n ∧ n2 < n ∧
      EvalN p n1 env e1 (Result.val (Val.con "True" [])) ∧
      EvalN p n2 env e2 (Result.val (Val.con "True" [])) := by
  rcases evalN_matchE_inv h with ⟨n1, hn1, v1, hv1, hm1⟩
  cases hm1 with
  | conHit n2 _ _ _ _ _ _ vargs _ heq hlen hb =>
    rw [vargs_0 hlen] at heq; subst heq
    exact ⟨n2 + 1, n2, hn1, Nat.lt_trans (Nat.lt_succ_self n2) hn1, hv1, hb⟩
  | conMiss _ _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hb =>
      rcases evalN_con_inv hb with ⟨_, _, vs, hvs, hr⟩
      rw [evalListN_nil_inv hvs] at hr; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClauseN_nil_false

private theorem evalN_or_true_inv {p : Prog} {n : Nat} {env : Env} {e1 e2 : Expr}
    (h : EvalN p n env
      (Expr.matchE e1 [Clause.con "True" [] (Expr.con "True" []), Clause.con "False" [] e2])
      (Result.val (Val.con "True" []))) :
    (∃ n1, n1 < n ∧ EvalN p n1 env e1 (Result.val (Val.con "True" []))) ∨
    (∃ n1 n2, n1 < n ∧ n2 < n ∧
      EvalN p n1 env e1 (Result.val (Val.con "False" [])) ∧
      EvalN p n2 env e2 (Result.val (Val.con "True" []))) := by
  rcases evalN_matchE_inv h with ⟨n1, hn1, v1, hv1, hm1⟩
  cases hm1 with
  | conHit n2 _ _ _ _ _ _ vargs _ heq hlen _ =>
    rw [vargs_0 hlen] at heq; subst heq
    exact Or.inl ⟨n2 + 1, hn1, hv1⟩
  | conMiss n1' _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit n2 _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_0 hlen] at heq; subst heq
      exact Or.inr ⟨n2 + 2, n2, hn1, Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self n2) (Nat.lt_succ_self (n2 + 1))) hn1, hv1, hb⟩
    | conMiss _ _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClauseN_nil_false

private theorem evalN_equal_true_inv {p : Prog} {n : Nat} {env : Env} {e1 e2 : Expr}
    (h : EvalN p n env (Expr.prim "equal" [e1, e2]) (Result.val (Val.con "True" []))) :
    ∃ n1 n2, n1 < n ∧ n2 < n ∧ ∃ v1 v2,
      EvalN p n1 env e1 (Result.val v1) ∧ EvalN p n2 env e2 (Result.val v2) ∧ v1 = v2 := by
  rcases evalN_prim_inv h with ⟨n', hn', vs, hvs, hp⟩
  rcases evalListN_2_inv hvs with ⟨n1, n2, hn1, hn2, v1, v2, rfl, h1, h2⟩
  simp only [evalPrim] at hp
  cases heq : valEq v1 v2 with
  | none => rw [heq] at hp; simp [typeError] at hp
  | some b =>
    rw [heq] at hp
    cases b with
    | false => simp [boolVal] at hp
    | true =>
      exact ⟨n1, n2, Nat.lt_trans hn1 hn', Nat.lt_trans hn2 hn', v1, v2, h1, h2, valEq_eq_some_true v1 v2 heq⟩

private theorem evalN_int_eq_true_inv {p : Prog} {n : Nat} {env : Env} {e1 e2 : Expr}
    (h : EvalN p n env (Expr.prim "=" [e1, e2]) (Result.val (Val.con "True" []))) :
    ∃ n1 n2, n1 < n ∧ n2 < n ∧ ∃ a b : Int,
      EvalN p n1 env e1 (Result.val (Val.int a)) ∧
      EvalN p n2 env e2 (Result.val (Val.int b)) ∧ a = b := by
  rcases evalN_prim_inv h with ⟨n', hn', vs, hvs, hp⟩
  rcases evalListN_2_inv hvs with ⟨n1, n2, hn1, hn2, v1, v2, rfl, h1, h2⟩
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
      | true =>
        exact ⟨n1, n2, Nat.lt_trans hn1 hn', Nat.lt_trans hn2 hn', a, b, h1, h2, eq_of_beq hab⟩

private theorem evalN_int_lt_inv {p : Prog} {n : Nat} {env : Env} {e1 e2 : Expr} {r : Val}
    (h : EvalN p n env (Expr.prim "<" [e1, e2]) (Result.val r)) :
    ∃ n1 n2, n1 < n ∧ n2 < n ∧ ∃ a b : Int,
      EvalN p n1 env e1 (Result.val (Val.int a)) ∧
      EvalN p n2 env e2 (Result.val (Val.int b)) ∧
      r = boolVal (decide (a < b)) := by
  rcases evalN_prim_inv h with ⟨n', hn', vs, hvs, hp⟩
  rcases evalListN_2_inv hvs with ⟨n1, n2, hn1, hn2, v1, v2, rfl, h1, h2⟩
  cases v1 with
  | con _ _ => simp [evalPrim, typeError] at hp
  | closure _ _ _ => simp [evalPrim, typeError] at hp
  | int a =>
    cases v2 with
    | con _ _ => simp [evalPrim, typeError] at hp
    | closure _ _ _ => simp [evalPrim, typeError] at hp
    | int b =>
      simp only [evalPrim, Result.val.injEq] at hp
      exact ⟨n1, n2, Nat.lt_trans hn1 hn', Nat.lt_trans hn2 hn', a, b, h1, h2, hp.symm⟩

private theorem evalN_int_add_inv {p : Prog} {n : Nat} {env : Env} {e1 e2 : Expr} {r : Val}
    (h : EvalN p n env (Expr.prim "+" [e1, e2]) (Result.val r)) :
    ∃ n1 n2, n1 < n ∧ n2 < n ∧ ∃ a b : Int,
      EvalN p n1 env e1 (Result.val (Val.int a)) ∧
      EvalN p n2 env e2 (Result.val (Val.int b)) ∧ r = Val.int (a + b) := by
  rcases evalN_prim_inv h with ⟨n', hn', vs, hvs, hp⟩
  rcases evalListN_2_inv hvs with ⟨n1, n2, hn1, hn2, v1, v2, rfl, h1, h2⟩
  cases v1 with
  | con _ _ => simp [evalPrim, typeError] at hp
  | closure _ _ _ => simp [evalPrim, typeError] at hp
  | int a =>
    cases v2 with
    | con _ _ => simp [evalPrim, typeError] at hp
    | closure _ _ _ => simp [evalPrim, typeError] at hp
    | int b =>
      simp only [evalPrim, Result.val.injEq] at hp
      exact ⟨n1, n2, Nat.lt_trans hn1 hn', Nat.lt_trans hn2 hn', a, b, h1, h2, hp.symm⟩

private theorem evalN_int_sub_inv {p : Prog} {n : Nat} {env : Env} {e1 e2 : Expr} {r : Val}
    (h : EvalN p n env (Expr.prim "-" [e1, e2]) (Result.val r)) :
    ∃ n1 n2, n1 < n ∧ n2 < n ∧ ∃ a b : Int,
      EvalN p n1 env e1 (Result.val (Val.int a)) ∧
      EvalN p n2 env e2 (Result.val (Val.int b)) ∧ r = Val.int (a - b) := by
  rcases evalN_prim_inv h with ⟨n', hn', vs, hvs, hp⟩
  rcases evalListN_2_inv hvs with ⟨n1, n2, hn1, hn2, v1, v2, rfl, h1, h2⟩
  cases v1 with
  | con _ _ => simp [evalPrim, typeError] at hp
  | closure _ _ _ => simp [evalPrim, typeError] at hp
  | int a =>
    cases v2 with
    | con _ _ => simp [evalPrim, typeError] at hp
    | closure _ _ _ => simp [evalPrim, typeError] at hp
    | int b =>
      simp only [evalPrim, Result.val.injEq] at hp
      exact ⟨n1, n2, Nat.lt_trans hn1 hn', Nat.lt_trans hn2 hn', a, b, h1, h2, hp.symm⟩

private theorem evalN_not_inv {p : Prog} {n : Nat} {v r : Val}
    (h : EvalN p n [("b", v)] fn_not.body (Result.val r)) :
    (v = Val.con "True" [] ∧ r = Val.con "False" []) ∨
    (v = Val.con "False" [] ∧ r = Val.con "True" []) := by
  unfold fn_not at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, vb, hvb, hmb⟩
  cases evalN_var_eq hvb rfl
  cases hmb with
  | conHit _ _ _ _ _ _ _ vargs _ heq hlen hb =>
    rw [vargs_0 hlen] at heq; subst heq
    rcases evalN_con_inv hb with ⟨_, _, vs, hvs, hr⟩
    rw [evalListN_nil_inv hvs] at hr; injection hr with hr'; subst hr'
    exact Or.inl ⟨rfl, rfl⟩
  | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
    cases hmb2 with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_0 hlen] at heq; subst heq
      rcases evalN_con_inv hb with ⟨_, _, vs, hvs, hr⟩
      rw [evalListN_nil_inv hvs] at hr; injection hr with hr'; subst hr'
      exact Or.inr ⟨rfl, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ _ hmb3 => exact absurd hmb3 matchClauseN_nil_false

private theorem evalN_int_max_inv {p : Prog} {n : Nat} {a b : Int} {r : Val}
    (h : EvalN p n [("a", Val.int a), ("b", Val.int b)] fn_int_max.body (Result.val r)) :
    r = Val.int (if a < b then b else a) := by
  unfold fn_int_max at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, vc, hvc, hmc⟩
  rcases evalN_int_lt_inv hvc with ⟨_, _, _, _, a', b', h1, h2, hvc_eq⟩
  have ha := evalN_var_eq h1 rfl; injection ha with ha'; subst ha'
  have hb := evalN_var_eq h2 rfl; injection hb with hb'; subst hb'
  subst hvc_eq
  by_cases hlt : a' < b'
  · simp only [hlt, decide_true, boolVal] at hmc ⊢
    rcases matchClauseN_con_hit rfl hmc with ⟨_, _, hb'⟩
    exact evalN_var_eq hb' rfl
  · simp only [hlt, decide_false, boolVal] at hmc ⊢
    rcases matchClauseN_con_miss (by decide) hmc with ⟨_, _, hmc2⟩
    rcases matchClauseN_con_hit rfl hmc2 with ⟨_, _, hb'⟩
    exact evalN_var_eq hb' rfl

private theorem evalN_seq_inv {p : Prog} {n : Nat} {a b r : Val}
    (h : EvalN p n [("a", a), ("b", b)] fn_seq.body (Result.val r)) : r = b := by
  unfold fn_seq at h; dsimp only at h
  exact evalN_var_eq h rfl

/-! ### 4. Values, Contexts, `TypeTheory` judgment interface, and `CoreProg` -/

/-- Encode a judgment scope `(Scope E Δ (Ctx d entries))`. -/
def mkScope (E Δ : Val) (Γ : CtxData) : Val :=
  Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]]

/-- Every `(FVar k)` occurring in `e` satisfies `k < b`. -/
inductive AllFVarsBelow (b : Int) : Val → Prop where
  | fvar {k : Int} : k < b → AllFVarsBelow b (Val.con "FVar" [Val.int k])
  | app {f a : Val} : AllFVarsBelow b f → AllFVarsBelow b a → AllFVarsBelow b (Val.con "App" [f, a])
  | lam {d body : Val} : AllFVarsBelow b d → AllFVarsBelow b body → AllFVarsBelow b (Val.con "Lam" [d, body])
  | pi {d body : Val} : AllFVarsBelow b d → AllFVarsBelow b body → AllFVarsBelow b (Val.con "Pi" [d, body])
  | letE {t v body : Val} : AllFVarsBelow b t → AllFVarsBelow b v → AllFVarsBelow b body →
      AllFVarsBelow b (Val.con "Let" [t, v, body])
  | proj {sn i x : Val} : AllFVarsBelow b x → AllFVarsBelow b (Val.con "Proj" [sn, i, x])
  | other {v : Val} :
      (∀ k, v ≠ Val.con "FVar" [k]) →
      (∀ f a, v ≠ Val.con "App" [f, a]) →
      (∀ d body, v ≠ Val.con "Lam" [d, body]) →
      (∀ d body, v ≠ Val.con "Pi" [d, body]) →
      (∀ t v' body, v ≠ Val.con "Let" [t, v', body]) →
      (∀ sn i x, v ≠ Val.con "Proj" [sn, i, x]) →
      AllFVarsBelow b v

theorem allFVarsBelow_mono {b1 b2 : Int} {e : Val} (hle : b1 ≤ b2)
    (h : AllFVarsBelow b1 e) : AllFVarsBelow b2 e := by
  induction h with
  | fvar hk => exact AllFVarsBelow.fvar (Int.lt_of_lt_of_le hk hle)
  | app _ _ ihf iha => exact AllFVarsBelow.app ihf iha
  | lam _ _ ihd ihb => exact AllFVarsBelow.lam ihd ihb
  | pi _ _ ihd ihb => exact AllFVarsBelow.pi ihd ihb
  | letE _ _ _ iht ihv ihb => exact AllFVarsBelow.letE iht ihv ihb
  | proj _ ihx => exact AllFVarsBelow.proj ihx
  | other h1 h2 h3 h4 h5 h6 => exact AllFVarsBelow.other h1 h2 h3 h4 h5 h6

/-- Well-formed local entry at depth `d`: type (and value) only reference free
    variables of level `< d` (ENC-4). -/
def LocalOk (d : Int) (entry : Val) : Prop :=
  (∃ ty, entry = Val.con "LocalDecl" [ty] ∧ AllFVarsBelow d ty) ∨
  (∃ ty v, entry = Val.con "LocalDef" [ty, v] ∧ AllFVarsBelow d ty ∧ AllFVarsBelow d v)

/-- Well-formedness of a local context `Γ` (ENC-4, `doc/proofs/O-CORE.md` Lemma 1.3):
    `Γ.depth = Γ.entries.length`, and every entry at level `j` only uses free
    variables `< j`. -/
inductive EntriesOk : List Val → Prop where
  | nil : EntriesOk []
  | cons {entry : Val} {rest : List Val} :
      EntriesOk rest → LocalOk (rest.length : Int) entry → EntriesOk (entry :: rest)

def CtxOk (Γ : CtxData) : Prop :=
  Γ.depth = (Γ.entries.length : Int) ∧ EntriesOk Γ.entries

theorem entriesOk_drop : ∀ (n : Nat) (xs : List Val), EntriesOk xs → EntriesOk (xs.drop n)
  | 0, _, h => h
  | _ + 1, [], _ => EntriesOk.nil
  | n + 1, _ :: rest, EntriesOk.cons hrest _ => entriesOk_drop n rest hrest

/-- Inductive telescope relation for `proj-args` (`T-PROJ`, SPEC §4.9):
    instantiates each parameter `a` in `args` into the constructor type `ctype`. -/
inductive ProjArgsRel (p : Prog) (DefEq : Val → Val → CtxData → Val → Val → Prop)
    (E Δ : Val) (Γ : CtxData) : Val → List Val → Val → Prop where
  | nil (ctype : Val) : ProjArgsRel p DefEq E Δ Γ ctype [] ctype
  | cons {ctype d b a next res : Val} {rest : List Val} :
      DefEq E Δ Γ ctype (Val.con "Pi" [d, b]) →
      Eval p [("body", b), ("v", a)] fn_instantiate.body (Result.val next) →
      ProjArgsRel p DefEq E Δ Γ next rest res →
      ProjArgsRel p DefEq E Δ Γ ctype (a :: rest) res

/-- Inductive telescope relation for `proj-fields` (`T-PROJ`, SPEC §4.9):
    steps through fields `j .. i`, substituting `(Proj sn j x)` and enforcing
    the proposition restriction when `isProp = true`. -/
inductive ProjFieldsRel (p : Prog)
    (HasType : Val → Val → CtxData → Val → Val → Prop)
    (DefEq : Val → Val → CtxData → Val → Val → Prop)
    (E Δ : Val) (Γ : CtxData) (sn x : Val) (isProp : Bool) : Int → Int → Val → Val → Prop where
  | step {j i : Int} {r d b next res : Val} :
      j < i →
      DefEq E Δ Γ r (Val.con "Pi" [d, b]) →
      (isProp = true →
        Eval p [("e", b), ("off", Val.int 0)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∨
        ∃ td u, HasType E Δ Γ d td ∧ DefEq E Δ Γ td (Val.con "Sort" [u]) ∧
          Eval p [("a", u), ("b", Val.con "Zero" [])] fn_level_equiv.body (Result.val (Val.con "True" []))) →
      Eval p [("body", b), ("v", Val.con "Proj" [sn, Val.int j, x])] fn_instantiate.body (Result.val next) →
      ProjFieldsRel p HasType DefEq E Δ Γ sn x isProp (j + 1) i next res →
      ProjFieldsRel p HasType DefEq E Δ Γ sn x isProp j i r res
  | stop {j i : Int} {r d b : Val} :
      ¬ (j < i) →
      DefEq E Δ Γ r (Val.con "Pi" [d, b]) →
      (isProp = true →
        ∃ td u, HasType E Δ Γ d td ∧ DefEq E Δ Γ td (Val.con "Sort" [u]) ∧
          Eval p [("a", u), ("b", Val.con "Zero" [])] fn_level_equiv.body (Result.val (Val.con "True" []))) →
      ProjFieldsRel p HasType DefEq E Δ Γ sn x isProp j i r d

/-- Inductive Π-eta spine relation for `eta-rec-expand?` (format 3.2.0, Lean PR #15374):
    peels matching Π-binders from `rty` and `oty`, applying `f` and `g` to fresh `FVar`s
    until they become definitionally equal. -/
inductive PiEtaRel (p : Prog) (DefEq : Val → Val → CtxData → Val → Val → Prop)
    (E Δ : Val) : CtxData → Val → Val → Val → Val → Prop where
  | base {Γ : CtxData} {rty oty f g : Val} :
      DefEq E Δ Γ f g →
      PiEtaRel p DefEq E Δ Γ rty oty f g
  | step {Γ : CtxData} {rty oty f g df bf dg bg obf obg : Val} :
      DefEq E Δ Γ rty (Val.con "Pi" [df, bf]) →
      DefEq E Δ Γ oty (Val.con "Pi" [dg, bg]) →
      DefEq E Δ Γ df dg →
      Eval p [("body", bf), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val obf) →
      Eval p [("body", bg), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val obg) →
      PiEtaRel p DefEq E Δ (Γ.push (Val.con "LocalDecl" [df])) obf obg
        (Val.con "App" [f, Val.con "FVar" [Val.int Γ.depth]])
        (Val.con "App" [g, Val.con "FVar" [Val.int Γ.depth]]) →
      PiEtaRel p DefEq E Δ Γ rty oty f g

/-- Inductive partial structure-constructor eta relation for `eta-struct-partial?`
    (format 3.2.0, Lean PR #15373): peels Π-binders of a partially applied constructor
    `c.{ls} targs` until fully applied (`targs.length = np + nf`), then equates each
    projection of `x` with the corresponding field argument. -/
inductive EtaStructPartialRel (p : Prog) (DefEq : Val → Val → CtxData → Val → Val → Prop)
    (E Δ sname c ls : Val) (np nf : Int) : CtxData → Val → Val → List Val → Prop where
  | zero {Γ : CtxData} {ty x : Val} {targs : List Val} :
      (targs.length : Int) = np + nf →
      (∀ (j : Nat) (b : Val), (dropList np targs)[j]? = some b →
        DefEq E Δ Γ (Val.con "Proj" [sname, Val.int (j : Int), x]) b) →
      EtaStructPartialRel p DefEq E Δ sname c ls np nf Γ ty x targs
  | step {Γ : CtxData} {ty d b ob x : Val} {targs : List Val} :
      (targs.length : Int) < np + nf →
      DefEq E Δ Γ ty (Val.con "Pi" [d, b]) →
      Eval p [("body", b), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val ob) →
      EtaStructPartialRel p DefEq E Δ sname c ls np nf (Γ.push (Val.con "LocalDecl" [d])) ob
        (Val.con "App" [x, Val.con "FVar" [Val.int Γ.depth]])
        (targs ++ [Val.con "FVar" [Val.int Γ.depth]]) →
      EtaStructPartialRel p DefEq E Δ sname c ls np nf Γ ty x targs

mutual
  /-- Inductive generalized unit-like type relation for `unit-like-type?`
      (format 3.2.0, Lean PR #15372/#16896). -/
  inductive UnitLikeTypeRel (p : Prog)
      (HasType : Val → Val → CtxData → Val → Val → Prop)
      (DefEq : Val → Val → CtxData → Val → Val → Prop)
      (E Δ : Val) : CtxData → Val → Prop where
    | pi {Γ : CtxData} {ty d b ob : Val} :
        DefEq E Δ Γ ty (Val.con "Pi" [d, b]) →
        Eval p [("body", b), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val ob) →
        UnitLikeTypeRel p HasType DefEq E Δ (Γ.push (Val.con "LocalDecl" [d])) ob →
        UnitLikeTypeRel p HasType DefEq E Δ Γ ty
    | structZero {Γ : CtxData} {ty w n ls ind cinfo : Val} {targs : List Val} :
        DefEq E Δ Γ ty w →
        w = applyArgs (Val.con "Const" [n, ls]) targs →
        Eval p [("env", E), ("name", n)] fn_structure_like_p.body
          (Result.val (Val.con "Some" [Val.con "MkPair" [ind, cinfo]])) →
        Eval p [("c", cinfo)] fn_ctor_num_fields.body (Result.val (Val.int 0)) →
        UnitLikeTypeRel p HasType DefEq E Δ Γ ty
    | structFields {Γ : CtxData} {ty w n ls cinfo cus ctype subst ctyInst r0 : Val}
        {p0 nf : Int} {nidx all ctors isRec flags lvl : Val} {args lsL cusL : List Val} :
        DefEq E Δ Γ ty w →
        w = applyArgs (Val.con "Const" [n, ls]) args →
        Eval p [("env", E), ("name", n)] fn_structure_like_p.body
          (Result.val (Val.con "Some" [Val.con "MkPair"
            [Val.con "InductiveK" [Val.int p0, nidx, all, ctors, isRec, flags, lvl], cinfo]])) →
        Eval p [("c", cinfo)] fn_ctor_num_fields.body (Result.val (Val.int nf)) →
        (args.length : Int) = p0 →
        Eval p [("c", cinfo)] fn_constant_uparams.body (Result.val cus) →
        ls = encodeValList lsL → cus = encodeValList cusL → lsL.length = cusL.length →
        Eval p [("c", cinfo)] fn_constant_type.body (Result.val ctype) →
        Eval p [("xs", cus), ("ys", ls)] fn_zip_pairs.body (Result.val subst) →
        Eval p [("e", ctype), ("subst", subst)] fn_instantiate_levels.body (Result.val ctyInst) →
        ProjArgsRel p DefEq E Δ Γ ctyInst args r0 →
        UnitLikeFieldsRel p HasType DefEq E Δ Γ 0 nf r0 →
        UnitLikeTypeRel p HasType DefEq E Δ Γ ty

  /-- Inductive field telescope check for `unit-like-fields?` (format 3.2.0). -/
  inductive UnitLikeFieldsRel (p : Prog)
      (HasType : Val → Val → CtxData → Val → Val → Prop)
      (DefEq : Val → Val → CtxData → Val → Val → Prop)
      (E Δ : Val) : CtxData → Int → Int → Val → Prop where
    | done {Γ : CtxData} {j nf : Int} {r : Val} :
        ¬ (j < nf) →
        UnitLikeFieldsRel p HasType DefEq E Δ Γ j nf r
    | stepProp {Γ : CtxData} {j nf : Int} {r d b td u ob : Val} :
        j < nf →
        DefEq E Δ Γ r (Val.con "Pi" [d, b]) →
        HasType E Δ Γ d td →
        DefEq E Δ Γ td (Val.con "Sort" [u]) →
        Eval p [("a", u), ("b", Val.con "Zero" [])] fn_level_equiv.body
          (Result.val (Val.con "True" [])) →
        Eval p [("body", b), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val ob) →
        UnitLikeFieldsRel p HasType DefEq E Δ (Γ.push (Val.con "LocalDecl" [d])) (j + 1) nf ob →
        UnitLikeFieldsRel p HasType DefEq E Δ Γ j nf r
    | stepUnit {Γ : CtxData} {j nf : Int} {r d b ob : Val} :
        j < nf →
        DefEq E Δ Γ r (Val.con "Pi" [d, b]) →
        UnitLikeTypeRel p HasType DefEq E Δ Γ d →
        Eval p [("body", b), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val ob) →
        UnitLikeFieldsRel p HasType DefEq E Δ (Γ.push (Val.con "LocalDecl" [d])) (j + 1) nf ob →
        UnitLikeFieldsRel p HasType DefEq E Δ Γ j nf r
end

/-- Mathematical type-theory judgment interface (`SPECIFICATION.md §4–§6`,
    `doc/proofs/O-CORE.md`). Every inference, conversion, and reduction rule of
    Lean 4's kernel is represented explicitly. -/
structure TypeTheory (p : Prog) where
  HasType : Val → Val → CtxData → Val → Val → Prop
  DefEq   : Val → Val → CtxData → Val → Val → Prop
  Reduces : Val → Val → CtxData → Val → Val → Prop

  -- Weakening (A-META / O-STR-1)
  weaken_hastype : ∀ {E Δ Γ' Γ e T}, CtxPrefix Γ' Γ → HasType E Δ Γ' e T → HasType E Δ Γ e T
  weaken_defeq   : ∀ {E Δ Γ' Γ a b}, CtxPrefix Γ' Γ → DefEq E Δ Γ' a b → DefEq E Δ Γ a b

  -- Equivalence and reduction inclusion (SPEC §6.1)
  defeq_refl       : ∀ {E Δ Γ a}, DefEq E Δ Γ a a
  defeq_symm       : ∀ {E Δ Γ a b}, DefEq E Δ Γ a b → DefEq E Δ Γ b a
  defeq_trans      : ∀ {E Δ Γ a b c}, DefEq E Δ Γ a b → DefEq E Δ Γ b c → DefEq E Δ Γ a c
  defeq_of_reduces : ∀ {E Δ Γ a b}, Reduces E Δ Γ a b → DefEq E Δ Γ a b

  -- Reduction rules (SPEC §5.1)
  r_beta : ∀ {E Δ Γ d b a res},
      Eval p [("body", b), ("v", a)] fn_instantiate.body (Result.val res) →
      Reduces E Δ Γ (Val.con "App" [Val.con "Lam" [d, b], a]) res
  r_beta_many : ∀ {E Δ : Val} {Γ : CtxData} {ds : List Val} {body : Val} {as : List Val} {res : Val},
      ds.length = as.length →
      (∀ a ∈ as, Eval p [("e", a), ("off", Val.int 0)] fn_bvars_below_p.body (Result.val (Val.con "True" []))) →
      Eval p [("body", body), ("vals", encodeValList as.reverse)] fn_instantiate_many.body (Result.val res) →
      Reduces E Δ Γ (applyArgs (ds.foldr (fun d b => Val.con "Lam" [d, b]) body) as) res
  r_zeta : ∀ {E Δ Γ t v b res},
      Eval p [("body", b), ("v", v)] fn_instantiate.body (Result.val res) →
      Reduces E Δ Γ (Val.con "Let" [t, v, b]) res
  r_zeta_fvar : ∀ {E Δ Γ k t v},
      Γ.lookup k = some (Val.con "LocalDef" [t, v]) →
      Reduces E Δ Γ (Val.con "FVar" [Val.int k]) v
  r_delta : ∀ {E Δ : Val} {Γ : CtxData} {name ls c us v subst res : Val} {lsL usL : List Val},
      Eval p [("env", E), ("name", name)] fn_env_lookup.body (Result.val (Val.con "Some" [c])) →
      Eval p [("c", c)] fn_unfolds_p.body (Result.val (Val.con "True" [])) →
      Eval p [("c", c)] fn_constant_uparams.body (Result.val us) →
      Eval p [("c", c)] fn_constant_value.body (Result.val v) →
      ls = encodeValList lsL → us = encodeValList usL → lsL.length = usL.length →
      Eval p [("xs", us), ("ys", ls)] fn_zip_pairs.body (Result.val subst) →
      Eval p [("e", v), ("subst", subst)] fn_instantiate_levels.body (Result.val res) →
      Reduces E Δ Γ (Val.con "Const" [name, ls]) res
  r_proj : ∀ {E Δ : Val} {Γ : CtxData} {sn c ls cidx : Val} {i np nf : Int} {wargs : List Val} {r : Val},
      Eval p [("env", E), ("name", c)] fn_lookup_kind.body
        (Result.val (Val.con "Some" [Val.con "CtorK" [sn, cidx, Val.int np, Val.int nf]])) →
      (wargs.length : Int) = np + nf →
      i < nf → 0 ≤ np + i → wargs[(np + i).toNat]? = some r →
      Reduces E Δ Γ (Val.con "Proj" [sn, Val.int i, applyArgs (Val.con "Const" [c, ls]) wargs]) r
  r_iota_k : ∀ {E Δ : Val} {Γ : CtxData} {induct c' ls' m mt mtype kterm kt : Val}
      {np p0 nidx all isRec isRefl lvl : Val} {margs : List Val},
      HasType E Δ Γ m mt →
      DefEq E Δ Γ mt mtype →
      mtype = applyArgs (Val.con "Const" [induct, ls']) margs →
      Eval p [("env", E), ("name", induct)] fn_lookup_kind.body
        (Result.val (Val.con "Some" [Val.con "InductiveK"
          [p0, nidx, all, Val.con "Cons" [c', Val.con "Nil" []], isRec, isRefl, lvl]])) →
      (∃ npI : Int, np = Val.int npI ∧ npI ≤ (margs.length : Int) ∧
        kterm = applyArgs (Val.con "Const" [c', ls']) (takeList npI margs)) →
      HasType E Δ Γ kterm kt →
      DefEq E Δ Γ kt mtype →
      DefEq E Δ Γ m kterm
  r_iota_eta : ∀ {E Δ : Val} {Γ : CtxData} {induct major mt mtype cinfo cname ls' : Val}
      {p0 : Int} {nidx all ctors isRec isRefl lvl : Val} {nf : Int} {ps projs : List Val},
      Eval p [("env", E), ("name", induct)] fn_structure_like_p.body
        (Result.val (Val.con "Some" [Val.con "MkPair"
          [Val.con "InductiveK" [Val.int p0, nidx, all, ctors, isRec, isRefl, lvl], cinfo]])) →
      HasType E Δ Γ major mt →
      DefEq E Δ Γ mt mtype →
      mtype = applyArgs (Val.con "Const" [induct, ls']) ps →
      (ps.length : Int) = p0 →
      (Eval p [("k", Val.con "InductiveK" [Val.int p0, nidx, all, ctors, isRec, isRefl, lvl])]
          fn_inductive_v32_p.body (Result.val (Val.con "True" [])) ∨
       Eval p [("s", mkScope E Δ Γ), ("ty", mtype)]
          fn_struct_prop_p.body (Result.val (Val.con "False" []))) →
      Eval p [("c", cinfo)] fn_constant_name.body (Result.val cname) →
      Eval p [("c", cinfo)] fn_ctor_num_fields.body (Result.val (Val.int nf)) →
      Eval p [("sname", induct), ("i", Val.int 0), ("n", Val.int nf), ("e", major)]
        fn_proj_list.body (Result.val (encodeValList projs)) →
      DefEq E Δ Γ major (applyArgs (applyArgs (Val.con "Const" [cname, ls']) ps) projs)
  r_iota : ∀ {E Δ : Val} {Γ : CtxData} {c ls induct cn cls rules kflag rhs subst rhsInst : Val}
      {np nidx nmot nmin nf cnp : Int} {args margs : List Val} {m : Val},
      Eval p [("env", E), ("name", c)] fn_lookup_kind.body
        (Result.val (Val.con "Some" [Val.con "RecK"
          [induct, Val.int np, Val.int nidx, Val.int nmot, Val.int nmin, rules, kflag]])) →
      let mi := np + (nmot + (nmin + nidx))
      let pre := np + (nmot + nmin)
      0 ≤ mi → mi < (args.length : Int) → args[mi.toNat]? = some m →
      DefEq E Δ Γ m (applyArgs (Val.con "Const" [cn, cls]) margs) →
      Eval p [("cn", cn), ("rules", rules)] fn_find_rule.body
        (Result.val (Val.con "Some" [Val.con "Rule" [cn, Val.int nf, rhs]])) →
      Eval p [("s", mkScope E Δ Γ), ("cn", cn)] fn_ctor_num_params.body (Result.val (Val.int cnp)) →
      (margs.length : Int) = cnp + nf →
      Eval p [("s", mkScope E Δ Γ), ("c", c), ("ls", ls)] fn_rec_level_subst.body (Result.val subst) →
      Eval p [("e", rhs), ("subst", subst)] fn_instantiate_levels.body (Result.val rhsInst) →
      Reduces E Δ Γ (applyArgs (Val.con "Const" [c, ls]) args)
        (applyArgs
          (applyArgs
            (applyArgs rhsInst (takeList pre args))
            (dropList cnp margs))
          (dropList (mi + 1) args))
  r_quot : ∀ {E Δ : Val} {Γ : CtxData} {c ls q qc qls m f a : Val} {pos : Int} {args margs : List Val},
      Eval p [("env", E), ("name", c)] fn_lookup_kind.body
        (Result.val (Val.con "Some" [Val.con "QuotK" [q]])) →
      ((q = Val.con "QLift" [] ∧ pos = 5) ∨ (q = Val.con "QInd" [] ∧ pos = 4)) →
      pos < (args.length : Int) →
      args[pos.toNat]? = some m →
      args[3]? = some f →
      DefEq E Δ Γ m (applyArgs (Val.con "Const" [qc, qls]) margs) →
      Eval p [("env", E), ("name", qc)] fn_lookup_kind.body
        (Result.val (Val.con "Some" [Val.con "QuotK" [Val.con "QCtor" []]])) →
      margs.length = 3 → margs[2]? = some a →
      Reduces E Δ Γ (applyArgs (Val.con "Const" [c, ls]) args)
        (applyArgs (Val.con "App" [f, a]) (args.drop (pos + 1).toNat))

  -- Conversion rules (SPEC §6.1)
  c_sort : ∀ {E Δ Γ u v},
      Eval p [("a", u), ("b", v)] fn_level_equiv.body (Result.val (Val.con "True" [])) →
      DefEq E Δ Γ (Val.con "Sort" [u]) (Val.con "Sort" [v])
  c_const : ∀ {E Δ Γ n ls ms},
      Eval p [("ls1", ls), ("ls2", ms)] fn_levels_equiv_p.body (Result.val (Val.con "True" [])) →
      DefEq E Δ Γ (Val.con "Const" [n, ls]) (Val.con "Const" [n, ms])
  c_app : ∀ {E Δ Γ f g a b},
      DefEq E Δ Γ f g → DefEq E Δ Γ a b →
      DefEq E Δ Γ (Val.con "App" [f, a]) (Val.con "App" [g, b])
  c_lam : ∀ {E Δ Γ da ba db bb oa ob},
      DefEq E Δ Γ da db →
      Eval p [("body", ba), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val oa) →
      Eval p [("body", bb), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val ob) →
      DefEq E Δ (Γ.push (Val.con "LocalDecl" [da])) oa ob →
      DefEq E Δ Γ (Val.con "Lam" [da, ba]) (Val.con "Lam" [db, bb])
  c_pi : ∀ {E Δ Γ da ba db bb oa ob},
      DefEq E Δ Γ da db →
      Eval p [("body", ba), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val oa) →
      Eval p [("body", bb), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val ob) →
      DefEq E Δ (Γ.push (Val.con "LocalDecl" [da])) oa ob →
      DefEq E Δ Γ (Val.con "Pi" [da, ba]) (Val.con "Pi" [db, bb])
  c_proj : ∀ {E Δ Γ sn i xa xb},
      DefEq E Δ Γ xa xb →
      DefEq E Δ Γ (Val.con "Proj" [sn, i, xa]) (Val.con "Proj" [sn, i, xb])
  c_proof_irrel : ∀ {E Δ Γ a b ta tta tb u},
      HasType E Δ Γ a ta →
      HasType E Δ Γ ta tta →
      DefEq E Δ Γ tta (Val.con "Sort" [u]) →
      Eval p [("a", u), ("b", Val.con "Zero" [])] fn_level_equiv.body (Result.val (Val.con "True" [])) →
      HasType E Δ Γ b tb →
      DefEq E Δ Γ ta tb →
      DefEq E Δ Γ a b
  c_eta : ∀ {E Δ Γ da ba f ft fdom fcod oa ob},
      HasType E Δ Γ f ft →
      DefEq E Δ Γ ft (Val.con "Pi" [fdom, fcod]) →
      DefEq E Δ Γ da fdom →
      Eval p [("body", ba), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val oa) →
      Eval p [("body", Val.con "App" [f, Val.con "BVar" [Val.int 0]]), ("k", Val.int Γ.depth)]
        fn_open_body.body (Result.val ob) →
      DefEq E Δ (Γ.push (Val.con "LocalDecl" [da])) oa ob →
      DefEq E Δ Γ (Val.con "Lam" [da, ba]) f
  c_eta_struct : ∀ {E Δ : Val} {Γ : CtxData} {x t c ls sname cidx pair tt ty tx : Val} {np nf : Int} {args : List Val},
      t = applyArgs (Val.con "Const" [c, ls]) args →
      Eval p [("env", E), ("name", c)] fn_lookup_kind.body
        (Result.val (Val.con "Some" [Val.con "CtorK" [sname, cidx, Val.int np, Val.int nf]])) →
      Eval p [("env", E), ("name", sname)] fn_structure_like_p.body (Result.val (Val.con "Some" [pair])) →
      (args.length : Int) = np + nf →
      HasType E Δ Γ t tt → DefEq E Δ Γ tt ty →
      ((∃ ind cinfo, pair = Val.con "MkPair" [ind, cinfo] ∧
          Eval p [("k", ind)] fn_inductive_v32_p.body (Result.val (Val.con "True" []))) ∨
       Eval p [("s", mkScope E Δ Γ), ("ty", ty)]
          fn_struct_prop_p.body (Result.val (Val.con "False" []))) →
      HasType E Δ Γ x tx → DefEq E Δ Γ tx ty →
      (∀ (j : Nat) (b : Val), (dropList np args)[j]? = some b →
        DefEq E Δ Γ (Val.con "Proj" [sname, Val.int (j : Int), x]) b) →
      DefEq E Δ Γ x t
  c_unit : ∀ {E Δ : Val} {Γ : CtxData} {a b ta0 ta tb n ls ind cinfo : Val} {targs : List Val},
      HasType E Δ Γ a ta0 → DefEq E Δ Γ ta0 ta →
      ta = applyArgs (Val.con "Const" [n, ls]) targs →
      Eval p [("env", E), ("name", n)] fn_structure_like_p.body
        (Result.val (Val.con "Some" [Val.con "MkPair" [ind, cinfo]])) →
      Eval p [("c", cinfo)] fn_ctor_num_fields.body (Result.val (Val.int 0)) →
      HasType E Δ Γ b tb → DefEq E Δ Γ ta tb →
      DefEq E Δ Γ a b
  c_eta_pi : ∀ {E Δ : Val} {Γ : CtxData} {f g ft gt : Val},
      HasType E Δ Γ f ft →
      HasType E Δ Γ g gt →
      PiEtaRel p DefEq E Δ Γ ft gt f g →
      DefEq E Δ Γ f g
  c_eta_struct_partial : ∀ {E Δ : Val} {Γ : CtxData} {x t c ls sname cidx pair ty tx : Val}
      {np nf : Int} {args : List Val},
      t = applyArgs (Val.con "Const" [c, ls]) args →
      Eval p [("env", E), ("name", c)] fn_lookup_kind.body
        (Result.val (Val.con "Some" [Val.con "CtorK" [sname, cidx, Val.int np, Val.int nf]])) →
      Eval p [("env", E), ("name", sname)] fn_structure_like_p.body (Result.val (Val.con "Some" [pair])) →
      (args.length : Int) < np + nf →
      HasType E Δ Γ t ty →
      HasType E Δ Γ x tx → DefEq E Δ Γ tx ty →
      EtaStructPartialRel p DefEq E Δ sname c ls np nf Γ ty x args →
      DefEq E Δ Γ x t
  c_unit_like : ∀ {E Δ : Val} {Γ : CtxData} {a b ta tb : Val},
      HasType E Δ Γ a ta →
      UnitLikeTypeRel p HasType DefEq E Δ Γ ta →
      HasType E Δ Γ b tb →
      DefEq E Δ Γ ta tb →
      DefEq E Δ Γ a b

  -- Typing rules (SPEC §4)
  t_var : ∀ {E Δ Γ k entry ty},
      Γ.lookup k = some entry →
      (entry = Val.con "LocalDecl" [ty] ∨ ∃ v, entry = Val.con "LocalDef" [ty, v]) →
      HasType E Δ Γ (Val.con "FVar" [Val.int k]) ty
  t_sort : ∀ {E Δ Γ l},
      Eval p [("s", mkScope E Δ Γ), ("l", l)] fn_well_scoped_p.body (Result.val (Val.con "True" [])) →
      HasType E Δ Γ (Val.con "Sort" [l]) (Val.con "Sort" [Val.con "Succ" [l]])
  t_const : ∀ {E Δ : Val} {Γ : CtxData} {c ls info us ty subst res : Val} {lsL usL : List Val},
      Eval p [("env", E), ("name", c)] fn_env_lookup.body (Result.val (Val.con "Some" [info])) →
      Eval p [("c", info)] fn_constant_uparams.body (Result.val us) →
      Eval p [("c", info)] fn_constant_type.body (Result.val ty) →
      ls = encodeValList lsL → us = encodeValList usL → lsL.length = usL.length →
      (∀ l ∈ lsL, Eval p [("s", mkScope E Δ Γ), ("l", l)] fn_well_scoped_p.body (Result.val (Val.con "True" []))) →
      Eval p [("xs", us), ("ys", ls)] fn_zip_pairs.body (Result.val subst) →
      Eval p [("e", ty), ("subst", subst)] fn_instantiate_levels.body (Result.val res) →
      HasType E Δ Γ (Val.con "Const" [c, ls]) res
  t_pi : ∀ {E Δ Γ d b dt u ob bt v},
      HasType E Δ Γ d dt → DefEq E Δ Γ dt (Val.con "Sort" [u]) →
      Eval p [("body", b), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val ob) →
      HasType E Δ (Γ.push (Val.con "LocalDecl" [d])) ob bt →
      DefEq E Δ (Γ.push (Val.con "LocalDecl" [d])) bt (Val.con "Sort" [v]) →
      HasType E Δ Γ (Val.con "Pi" [d, b]) (Val.con "Sort" [Val.con "IMax" [u, v]])
  t_lam : ∀ {E Δ Γ d b dt u ob bodyType absBT},
      HasType E Δ Γ d dt → DefEq E Δ Γ dt (Val.con "Sort" [u]) →
      Eval p [("body", b), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val ob) →
      HasType E Δ (Γ.push (Val.con "LocalDecl" [d])) ob bodyType →
      Eval p [("e", bodyType), ("k", Val.int Γ.depth)] fn_abstract.body (Result.val absBT) →
      HasType E Δ Γ (Val.con "Lam" [d, b]) (Val.con "Pi" [d, absBT])
  t_app : ∀ {E Δ Γ f a ft dom cod argType res},
      HasType E Δ Γ f ft → DefEq E Δ Γ ft (Val.con "Pi" [dom, cod]) →
      HasType E Δ Γ a argType → DefEq E Δ Γ dom argType →
      Eval p [("body", cod), ("v", a)] fn_instantiate.body (Result.val res) →
      HasType E Δ Γ (Val.con "App" [f, a]) res
  t_let : ∀ {E Δ Γ t v b tt u valType ob bodyType absBT res},
      HasType E Δ Γ t tt → DefEq E Δ Γ tt (Val.con "Sort" [u]) →
      HasType E Δ Γ v valType → DefEq E Δ Γ t valType →
      Eval p [("body", b), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val ob) →
      HasType E Δ (Γ.push (Val.con "LocalDef" [t, v])) ob bodyType →
      Eval p [("e", bodyType), ("k", Val.int Γ.depth)] fn_abstract.body (Result.val absBT) →
      Eval p [("body", absBT), ("v", v)] fn_instantiate.body (Result.val res) →
      HasType E Δ Γ (Val.con "Let" [t, v, b]) res
  t_proj : ∀ {E Δ : Val} {Γ : CtxData} {sn x xt st ls cinfo ctype ctyInst r0 res : Val}
      {i p0 nf : Int} {nidx all ctors isRec isRefl lvl cus subst : Val}
      {args lsL cusL : List Val} {isProp : Bool},
      HasType E Δ Γ x xt → DefEq E Δ Γ xt st →
      st = applyArgs (Val.con "Const" [sn, ls]) args →
      Eval p [("env", E), ("name", sn)] fn_projectable_p.body
        (Result.val (Val.con "Some" [Val.con "MkPair"
          [Val.con "InductiveK" [Val.int p0, nidx, all, ctors, isRec, isRefl, lvl], cinfo]])) →
      (args.length : Int) = p0 →
      Eval p [("c", cinfo)] fn_ctor_num_fields.body (Result.val (Val.int nf)) →
      i < nf →
      Eval p [("c", cinfo)] fn_constant_uparams.body (Result.val cus) →
      ls = encodeValList lsL → cus = encodeValList cusL → lsL.length = cusL.length →
      Eval p [("c", cinfo)] fn_constant_type.body (Result.val ctype) →
      Eval p [("xs", cus), ("ys", ls)] fn_zip_pairs.body (Result.val subst) →
      Eval p [("e", ctype), ("subst", subst)] fn_instantiate_levels.body (Result.val ctyInst) →
      ProjArgsRel p DefEq E Δ Γ ctyInst args r0 →
      ProjFieldsRel p HasType DefEq E Δ Γ sn x isProp 0 i r0 res →
      HasType E Δ Γ (Val.con "Proj" [sn, Val.int i, x]) res
  t_conv : ∀ {E Δ Γ e T' T},
      HasType E Δ Γ e T' → DefEq E Δ Γ T' T → HasType E Δ Γ e T

/-- Modular program interface for any KC program `p` extending `KCCoreSlice`
    with the separately discharged `literal.kc` contracts (`O-LIT-1/2`). -/
structure CoreProg (p : Prog) (TT : TypeTheory p) (WFVal : Val → Prop) : Prop where
  l_not                 : lookupProg p "not" = some fn_not
  l_int_max             : lookupProg p "int-max" = some fn_int_max
  l_length              : lookupProg p "length" = some fn_length
  l_nth                 : lookupProg p "nth" = some fn_nth
  l_drop                : lookupProg p "drop" = some fn_drop
  l_take                : lookupProg p "take" = some fn_take
  l_zip_pairs           : lookupProg p "zip-pairs" = some fn_zip_pairs
  l_all_p               : lookupProg p "all?" = some fn_all_p
  l_member_p            : lookupProg p "member?" = some fn_member_p
  l_seq                 : lookupProg p "seq" = some fn_seq
  l_scope_env           : lookupProg p "scope-env" = some fn_scope_env
  l_scope_uparams       : lookupProg p "scope-uparams" = some fn_scope_uparams
  l_scope_depth         : lookupProg p "scope-depth" = some fn_scope_depth
  l_scope_push          : lookupProg p "scope-push" = some fn_scope_push
  l_scope_truncate      : lookupProg p "scope-truncate" = some fn_scope_truncate
  l_scope_local         : lookupProg p "scope-local" = some fn_scope_local
  l_local_type          : lookupProg p "local-type" = some fn_local_type
  l_app_head            : lookupProg p "app-head" = some fn_app_head
  l_app_args            : lookupProg p "app-args" = some fn_app_args
  l_app_args_onto       : lookupProg p "app-args-onto" = some fn_app_args_onto
  l_apply_args          : lookupProg p "apply-args" = some fn_apply_args
  l_fvar_bound          : lookupProg p "fvar-bound" = some fn_fvar_bound
  l_bvars_below_p       : lookupProg p "bvars-below?" = some fn_bvars_below_p
  l_has_fvar_p          : lookupProg p "has-fvar?" = some fn_has_fvar_p
  l_literal_p           : lookupProg p "literal?" = some fn_literal_p
  l_instantiate         : lookupProg p "instantiate" = some fn_instantiate
  l_instantiate_many    : lookupProg p "instantiate-many" = some fn_instantiate_many
  l_open_body           : lookupProg p "open-body" = some fn_open_body
  l_abstract            : lookupProg p "abstract" = some fn_abstract
  l_instantiate_levels  : lookupProg p "instantiate-levels" = some fn_instantiate_levels
  l_level_equiv         : lookupProg p "level-equiv" = some fn_level_equiv
  l_env_lookup          : lookupProg p "env-lookup" = some fn_env_lookup
  l_lookup_kind         : lookupProg p "lookup-kind" = some fn_lookup_kind
  l_constant_name       : lookupProg p "constant-name" = some fn_constant_name
  l_constant_kind       : lookupProg p "constant-kind" = some fn_constant_kind
  l_constant_uparams    : lookupProg p "constant-uparams" = some fn_constant_uparams
  l_constant_type       : lookupProg p "constant-type" = some fn_constant_type
  l_constant_value      : lookupProg p "constant-value" = some fn_constant_value
  l_unfolds_p           : lookupProg p "unfolds?" = some fn_unfolds_p
  l_projectable_p       : lookupProg p "projectable?" = some fn_projectable_p
  l_structure_like_p    : lookupProg p "structure-like?" = some fn_structure_like_p
  l_ctor_num_fields     : lookupProg p "ctor-num-fields" = some fn_ctor_num_fields
  l_inductive_prop_p    : lookupProg p "inductive-prop?" = some fn_inductive_prop_p
  l_inductive_v32_p     : lookupProg p "inductive-v32?" = some fn_inductive_v32_p
  l_head_step           : lookupProg p "head-step" = some fn_head_step
  l_beta_step           : lookupProg p "beta-step" = some fn_beta_step
  l_whnf_core           : lookupProg p "whnf-core" = some fn_whnf_core
  l_whnf_core_in        : lookupProg p "whnf-core-in" = some fn_whnf_core_in
  l_reduce_core         : lookupProg p "reduce-core" = some fn_reduce_core
  l_proj_step           : lookupProg p "proj-step" = some fn_proj_step
  l_const_step          : lookupProg p "const-step" = some fn_const_step
  l_iota_step           : lookupProg p "iota-step" = some fn_iota_step
  l_ctor_num_params     : lookupProg p "ctor-num-params" = some fn_ctor_num_params
  l_rec_level_subst     : lookupProg p "rec-level-subst" = some fn_rec_level_subst
  l_find_rule           : lookupProg p "find-rule" = some fn_find_rule
  l_constructor_app_p   : lookupProg p "constructor-app?" = some fn_constructor_app_p
  l_k_major             : lookupProg p "k-major" = some fn_k_major
  l_eta_prop_major      : lookupProg p "eta-prop-major" = some fn_eta_prop_major
  l_eta_major           : lookupProg p "eta-major" = some fn_eta_major
  l_struct_prop_p       : lookupProg p "struct-prop?" = some fn_struct_prop_p
  l_eta_expand          : lookupProg p "eta-expand" = some fn_eta_expand
  l_proj_list           : lookupProg p "proj-list" = some fn_proj_list
  l_quot_step           : lookupProg p "quot-step" = some fn_quot_step
  l_delta_info          : lookupProg p "delta-info" = some fn_delta_info
  l_unfold              : lookupProg p "unfold" = some fn_unfold
  l_whnf                : lookupProg p "whnf" = some fn_whnf
  l_whnf_in             : lookupProg p "whnf-in" = some fn_whnf_in
  l_whnf_expanded       : lookupProg p "whnf-expanded" = some fn_whnf_expanded
  l_defeq               : lookupProg p "defeq" = some fn_defeq
  l_defeq_in            : lookupProg p "defeq-in" = some fn_defeq_in
  l_defeq_reduce        : lookupProg p "defeq-reduce" = some fn_defeq_reduce
  l_beta_zeta           : lookupProg p "beta-zeta" = some fn_beta_zeta
  l_proj_congr_p        : lookupProg p "proj-congr?" = some fn_proj_congr_p
  l_proj_struct_eq_p    : lookupProg p "proj-struct-eq?" = some fn_proj_struct_eq_p
  l_binder_defeq        : lookupProg p "binder-defeq" = some fn_binder_defeq
  l_levels_equiv_p      : lookupProg p "levels-equiv?" = some fn_levels_equiv_p
  l_args_defeq_p        : lookupProg p "args-defeq?" = some fn_args_defeq_p
  l_app_congruence_p    : lookupProg p "app-congruence?" = some fn_app_congruence_p
  l_proposition_p       : lookupProg p "proposition?" = some fn_proposition_p
  l_proof_irrel_p       : lookupProg p "proof-irrel?" = some fn_proof_irrel_p
  l_same_head_const_p   : lookupProg p "same-head-const?" = some fn_same_head_const_p
  l_head_levels         : lookupProg p "head-levels" = some fn_head_levels
  l_lazy_delta          : lookupProg p "lazy-delta" = some fn_lazy_delta
  l_nat_step_now        : lookupProg p "nat-step-now" = some fn_nat_step_now
  l_delta_step          : lookupProg p "delta-step" = some fn_delta_step
  l_delta_class         : lookupProg p "delta-class" = some fn_delta_class
  l_delta_order         : lookupProg p "delta-order" = some fn_delta_order
  l_same_const_equiv_p  : lookupProg p "same-const-equiv?" = some fn_same_const_equiv_p
  l_structural          : lookupProg p "structural" = some fn_structural
  l_structural_rest     : lookupProg p "structural-rest" = some fn_structural_rest
  l_eta_p               : lookupProg p "eta?" = some fn_eta_p
  l_eta_rec_p           : lookupProg p "eta-rec?" = some fn_eta_rec_p
  l_eta_rec_expand_p    : lookupProg p "eta-rec-expand?" = some fn_eta_rec_expand_p
  l_eta_struct_p        : lookupProg p "eta-struct?" = some fn_eta_struct_p
  l_eta_struct_partial_p : lookupProg p "eta-struct-partial?" = some fn_eta_struct_partial_p
  l_projs_defeq_p       : lookupProg p "projs-defeq?" = some fn_projs_defeq_p
  l_unit_like_p         : lookupProg p "unit-like?" = some fn_unit_like_p
  l_unit_like_type_p    : lookupProg p "unit-like-type?" = some fn_unit_like_type_p
  l_unit_like_fields_p  : lookupProg p "unit-like-fields?" = some fn_unit_like_fields_p
  l_infer               : lookupProg p "infer" = some fn_infer
  l_infer_in            : lookupProg p "infer-in" = some fn_infer_in
  l_ensure_sort         : lookupProg p "ensure-sort" = some fn_ensure_sort
  l_ensure_pi           : lookupProg p "ensure-pi" = some fn_ensure_pi
  l_ensure_defeq        : lookupProg p "ensure-defeq" = some fn_ensure_defeq
  l_well_scoped_p       : lookupProg p "well-scoped?" = some fn_well_scoped_p
  l_check_expr          : lookupProg p "check-expr" = some fn_check_expr
  l_infer_sort          : lookupProg p "infer-sort" = some fn_infer_sort
  l_infer_const         : lookupProg p "infer-const" = some fn_infer_const
  l_infer_pi            : lookupProg p "infer-pi" = some fn_infer_pi
  l_infer_lam           : lookupProg p "infer-lam" = some fn_infer_lam
  l_infer_app           : lookupProg p "infer-app" = some fn_infer_app
  l_infer_let           : lookupProg p "infer-let" = some fn_infer_let
  l_infer_proj          : lookupProg p "infer-proj" = some fn_infer_proj
  l_proj_pi             : lookupProg p "proj-pi" = some fn_proj_pi
  l_proj_args           : lookupProg p "proj-args" = some fn_proj_args
  l_proj_fields         : lookupProg p "proj-fields" = some fn_proj_fields
  -- Value well-formedness invariant (e.g. `ENC-1` non-negative `NatLit` / `StrLit`
  -- preservation, or `fun _ => True` for abstract instantiations).
  wf_int : ∀ n, WFVal (Val.int n)
  wf_con : ∀ tag args, tag ≠ "NatLit" → tag ≠ "StrLit" → tag ≠ "ByteArrayLit" →
      (∀ v ∈ args, WFVal v) → WFVal (Val.con tag args)
  wf_con_mem : ∀ {tag args v}, WFVal (Val.con tag args) → v ∈ args → WFVal v
  wf_eval : ∀ {n g d args r},
      lookupProg p g = some d →
      (g = "scope-env" ∨ g = "scope-push" ∨ g = "scope-local" ∨ g = "scope-truncate" ∨ g = "local-type" ∨
       g = "env-lookup" ∨ g = "lookup-kind" ∨ g = "constant-type" ∨ g = "constant-value" ∨ g = "constant-name" ∨
       g = "constant-uparams" ∨ g = "projectable?" ∨
       g = "app-head" ∨ g = "app-args" ∨ g = "apply-args" ∨ g = "nth" ∨ g = "take" ∨ g = "drop" ∨
       g = "open-body" ∨ g = "instantiate" ∨ g = "abstract" ∨ g = "instantiate-levels" ∨
       g = "zip-pairs" ∨ g = "rec-level-subst" ∨ g = "find-rule" ∨ g = "proj-list" ∨
       g = "k-major" ∨ g = "eta-major" ∨ g = "eta-expand" ∨ g = "whnf-expanded" ∨
       g = "head-step" ∨ g = "delta-info" ∨ g = "unfold" ∨ g = "nat-step" ∨ g = "nat-step-now" ∨
       g = "whnf-core" ∨ g = "whnf" ∨ g = "reduce-core" ∨ g = "infer" ∨
       g = "ensure-sort" ∨ g = "ensure-pi" ∨ g = "proj-pi" ∨ g = "proj-args" ∨ g = "proj-fields") →
      (∀ v ∈ args, WFVal v) →
      EvalN p n (d.params.zip args) d.body (Result.val r) →
      WFVal r
  wf_nat_lit_expand : ∀ {n d E nv e},
      lookupProg p "nat-lit-expand" = some d →
      d.params.length = 2 →
      WFVal E → WFVal (Val.con "NatLit" [nv]) →
      EvalN p n (d.params.zip [E, nv]) d.body (Result.val (Val.con "Some" [e])) →
      WFVal e
  wf_str_lit_expand : ∀ {n d E cs e},
      lookupProg p "str-lit-expand" = some d →
      d.params.length = 2 →
      WFVal E → WFVal (Val.con "StrLit" [cs]) →
      EvalN p n (d.params.zip [E, cs]) d.body (Result.val (Val.con "Some" [e])) →
      WFVal e
  -- Modular contracts for kernel/literal.kc (height-indexed so mutual calls back
  -- into `whnf`/`defeq` break the cycle cleanly without circular assumptions).
  natStepSound : ∀ {m E Δ Γ e r d},
      lookupProg p "nat-step" = some d →
      d.params.length = 2 →
      WFVal (mkScope E Δ Γ) → WFVal e →
      (∀ {m' E' Δ' Γ' x y}, m' < m →
        WFVal (mkScope E' Δ' Γ') → WFVal x →
        EvalN p m' [("s", mkScope E' Δ' Γ'), ("e", x)] fn_whnf.body (Result.val y) →
        TT.DefEq E' Δ' Γ' x y) →
      EvalN p m (List.zip d.params [mkScope E Δ Γ, e]) d.body (Result.val (Val.con "Some" [r])) →
      TT.DefEq E Δ Γ e r
  natLitExpandSound : ∀ {E Δ Γ n e d},
      lookupProg p "nat-lit-expand" = some d →
      d.params.length = 2 →
      WFVal (Val.con "NatLit" [n]) →
      Eval p (List.zip d.params [E, n]) d.body (Result.val (Val.con "Some" [e])) →
      TT.DefEq E Δ Γ (Val.con "NatLit" [n]) e
  strLitExpandSound : ∀ {E Δ Γ cs e d},
      lookupProg p "str-lit-expand" = some d →
      d.params.length = 2 →
      Eval p (List.zip d.params [E, cs]) d.body (Result.val (Val.con "Some" [e])) →
      TT.DefEq E Δ Γ (Val.con "StrLit" [cs]) e
  literalDefeqSound : ∀ {m E Δ Γ a b d},
      lookupProg p "literal-defeq" = some d →
      d.params.length = 3 →
      WFVal (mkScope E Δ Γ) → WFVal a → WFVal b →
      (∀ {m' E' Δ' Γ' x y}, m' < m →
        WFVal (mkScope E' Δ' Γ') → WFVal x → WFVal y →
        EvalN p m' [("s", mkScope E' Δ' Γ'), ("a", x), ("b", y)] fn_defeq.body
          (Result.val (Val.con "True" [])) →
        TT.DefEq E' Δ' Γ' x y) →
      EvalN p m (List.zip d.params [mkScope E Δ Γ, a, b]) d.body (Result.val (Val.con "True" [])) →
      TT.DefEq E Δ Γ a b
  natShapeSound : ∀ {E Δ Γ n nt d1 d2},
      lookupProg p "nat-shape?" = some d1 →
      d1.params.length = 1 →
      Eval p (List.zip d1.params [E]) d1.body (Result.val (Val.con "True" [])) →
      lookupProg p "nat-type" = some d2 →
      d2.params.length = 0 →
      Eval p [] d2.body (Result.val nt) →
      TT.HasType E Δ Γ (Val.con "NatLit" [n]) nt
  strShapeSound : ∀ {E Δ Γ cs d1},
      lookupProg p "str-any-shape?" = some d1 →
      d1.params.length = 1 →
      Eval p (List.zip d1.params [E]) d1.body (Result.val (Val.con "True" [])) →
      TT.HasType E Δ Γ (Val.con "StrLit" [cs])
        (Val.con "Const" [Val.con "Str" [Val.con "Anon" [],
          Val.con "Cons" [Val.int 83, Val.con "Cons" [Val.int 116,
          Val.con "Cons" [Val.int 114, Val.con "Cons" [Val.int 105,
          Val.con "Cons" [Val.int 110, Val.con "Cons" [Val.int 103,
          Val.con "Nil" []]]]]]]], Val.con "Nil" []])
  byteArrayShapeSound : ∀ {E Δ Γ bs bt d1 d2},
      lookupProg p "byte-array-shape?" = some d1 →
      d1.params.length = 1 →
      Eval p (List.zip d1.params [E]) d1.body (Result.val (Val.con "True" [])) →
      lookupProg p "byte-array-type" = some d2 →
      d2.params.length = 0 →
      Eval p [] d2.body (Result.val bt) →
      TT.HasType E Δ Γ (Val.con "ByteArrayLit" [bs]) bt
  byteArrayProjSound : ∀ {E Δ Γ bs r d1 d2},
      lookupProg p "byte-array-shape?" = some d1 →
      d1.params.length = 1 →
      Eval p (List.zip d1.params [E]) d1.body (Result.val (Val.con "True" [])) →
      lookupProg p "byte-array-data-expand" = some d2 →
      d2.params.length = 1 →
      Eval p (List.zip d2.params [bs]) d2.body (Result.val r) →
      TT.DefEq E Δ Γ
        (Val.con "Proj" [DeclTT.declNameByteArray, Val.int 0, Val.con "ByteArrayLit" [bs]]) r
  str32ProjSound : ∀ {E Δ Γ cs bs d1 d2},
      lookupProg p "str-shape-32?" = some d1 →
      d1.params.length = 1 →
      Eval p (List.zip d1.params [E]) d1.body (Result.val (Val.con "True" [])) →
      lookupProg p "utf8-encode" = some d2 →
      d2.params.length = 1 →
      Eval p (List.zip d2.params [cs]) d2.body (Result.val bs) →
      TT.DefEq E Δ Γ
        (Val.con "Proj" [DeclTT.declNameString, Val.int 0, Val.con "StrLit" [cs]])
        (Val.con "ByteArrayLit" [bs])

/-- `Lean4Lisp.Kernel.prog` (KCCoreSlice) satisfies `CoreProg` for every `TT`. -/
theorem coreProg_KCCoreSlice (TT : TypeTheory prog) : CoreProg prog TT (fun _ => True) where
  l_not                 := lookup_not
  l_int_max             := lookup_int_max
  l_length              := lookup_length
  l_nth                 := lookup_nth
  l_drop                := lookup_drop
  l_take                := lookup_take
  l_zip_pairs           := lookup_zip_pairs
  l_all_p               := lookup_all_p
  l_member_p            := lookup_member_p
  l_seq                 := lookup_seq
  l_scope_env           := lookup_scope_env
  l_scope_uparams       := lookup_scope_uparams
  l_scope_depth         := lookup_scope_depth
  l_scope_push          := lookup_scope_push
  l_scope_truncate      := lookup_scope_truncate
  l_scope_local         := lookup_scope_local
  l_local_type          := lookup_local_type
  l_app_head            := lookup_app_head
  l_app_args            := lookup_app_args
  l_app_args_onto       := lookup_app_args_onto
  l_apply_args          := lookup_apply_args
  l_fvar_bound          := lookup_fvar_bound
  l_bvars_below_p       := lookup_bvars_below_p
  l_has_fvar_p          := lookup_has_fvar_p
  l_literal_p           := lookup_literal_p
  l_instantiate         := lookup_instantiate
  l_instantiate_many    := lookup_instantiate_many
  l_open_body           := lookup_open_body
  l_abstract            := lookup_abstract
  l_instantiate_levels  := lookup_instantiate_levels
  l_level_equiv         := lookup_level_equiv
  l_env_lookup          := lookup_env_lookup
  l_lookup_kind         := lookup_lookup_kind
  l_constant_name       := lookup_constant_name
  l_constant_kind       := lookup_constant_kind
  l_constant_uparams    := lookup_constant_uparams
  l_constant_type       := lookup_constant_type
  l_constant_value      := lookup_constant_value
  l_unfolds_p           := lookup_unfolds_p
  l_projectable_p       := lookup_projectable_p
  l_structure_like_p    := lookup_structure_like_p
  l_ctor_num_fields     := lookup_ctor_num_fields
  l_inductive_prop_p    := lookup_inductive_prop_p
  l_inductive_v32_p     := lookup_inductive_v32_p
  l_head_step           := lookup_head_step
  l_beta_step           := lookup_beta_step
  l_whnf_core           := lookup_whnf_core
  l_whnf_core_in        := lookup_whnf_core_in
  l_reduce_core         := lookup_reduce_core
  l_proj_step           := lookup_proj_step
  l_const_step          := lookup_const_step
  l_iota_step           := lookup_iota_step
  l_ctor_num_params     := lookup_ctor_num_params
  l_rec_level_subst     := lookup_rec_level_subst
  l_find_rule           := lookup_find_rule
  l_constructor_app_p   := lookup_constructor_app_p
  l_k_major             := lookup_k_major
  l_eta_prop_major      := lookup_eta_prop_major
  l_eta_major           := lookup_eta_major
  l_struct_prop_p       := lookup_struct_prop_p
  l_eta_expand          := lookup_eta_expand
  l_proj_list           := lookup_proj_list
  l_quot_step           := lookup_quot_step
  l_delta_info          := lookup_delta_info
  l_unfold              := lookup_unfold
  l_whnf                := lookup_whnf
  l_whnf_in             := lookup_whnf_in
  l_whnf_expanded       := lookup_whnf_expanded
  l_defeq               := lookup_defeq
  l_defeq_in            := lookup_defeq_in
  l_defeq_reduce        := lookup_defeq_reduce
  l_beta_zeta           := lookup_beta_zeta
  l_proj_congr_p        := lookup_proj_congr_p
  l_proj_struct_eq_p    := lookup_proj_struct_eq_p
  l_binder_defeq        := lookup_binder_defeq
  l_levels_equiv_p      := lookup_levels_equiv_p
  l_args_defeq_p        := lookup_args_defeq_p
  l_app_congruence_p    := lookup_app_congruence_p
  l_proposition_p       := lookup_proposition_p
  l_proof_irrel_p       := lookup_proof_irrel_p
  l_same_head_const_p   := lookup_same_head_const_p
  l_head_levels         := lookup_head_levels
  l_lazy_delta          := lookup_lazy_delta
  l_nat_step_now        := lookup_nat_step_now
  l_delta_step          := lookup_delta_step
  l_delta_class         := lookup_delta_class
  l_delta_order         := lookup_delta_order
  l_same_const_equiv_p  := lookup_same_const_equiv_p
  l_structural          := lookup_structural
  l_structural_rest     := lookup_structural_rest
  l_eta_p               := lookup_eta_p
  l_eta_rec_p           := lookup_eta_rec_p
  l_eta_rec_expand_p    := lookup_eta_rec_expand_p
  l_eta_struct_p        := lookup_eta_struct_p
  l_eta_struct_partial_p := lookup_eta_struct_partial_p
  l_projs_defeq_p       := lookup_projs_defeq_p
  l_unit_like_p         := lookup_unit_like_p
  l_unit_like_type_p    := lookup_unit_like_type_p
  l_unit_like_fields_p  := lookup_unit_like_fields_p
  l_infer               := lookup_infer
  l_infer_in            := lookup_infer_in
  l_ensure_sort         := lookup_ensure_sort
  l_ensure_pi           := lookup_ensure_pi
  l_ensure_defeq        := lookup_ensure_defeq
  l_well_scoped_p       := lookup_well_scoped_p
  l_check_expr          := lookup_check_expr
  l_infer_sort          := lookup_infer_sort
  l_infer_const         := lookup_infer_const
  l_infer_pi            := lookup_infer_pi
  l_infer_lam           := lookup_infer_lam
  l_infer_app           := lookup_infer_app
  l_infer_let           := lookup_infer_let
  l_infer_proj          := lookup_infer_proj
  l_proj_pi             := lookup_proj_pi
  l_proj_args           := lookup_proj_args
  l_proj_fields         := lookup_proj_fields
  wf_int                := fun _ => trivial
  wf_con                := fun _ _ _ _ _ _ => trivial
  wf_con_mem            := fun _ _ => trivial
  wf_eval               := fun _ _ _ _ => trivial
  wf_nat_lit_expand     := fun _ _ _ _ _ => trivial
  wf_str_lit_expand     := fun _ _ _ _ _ => trivial
  natStepSound          := fun h => by rw [lookup_nat_step_none] at h; cases h
  natLitExpandSound     := fun h => by rw [lookup_nat_lit_expand_none] at h; cases h
  strLitExpandSound     := fun h => by rw [lookup_str_lit_expand_none] at h; cases h
  literalDefeqSound     := fun h => by rw [lookup_literal_defeq_none] at h; cases h
  natShapeSound         := fun h => by rw [lookup_nat_shape_p_none] at h; cases h
  strShapeSound         := fun h => by rw [lookup_str_any_shape_p_none] at h; cases h
  byteArrayShapeSound   := fun h => by rw [lookup_byte_array_shape_p_none] at h; cases h
  byteArrayProjSound    := fun h => by rw [lookup_byte_array_shape_p_none] at h; cases h
  str32ProjSound        := fun h => by rw [lookup_str_shape_32_p_none] at h; cases h

/-! ### 5. List helpers, application spines, and O-STR-1 (`context.kc`, `expr.kc`) -/

private theorem evalN_length_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ {n : Nat} {xs r : Val},
      EvalN p n [("xs", xs)] fn_length.body (Result.val r) →
      ∃ ls : List Val, xs = encodeValList ls ∧ r = Val.int (ls.length : Int) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs r h
    unfold fn_length at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨n1, hn1, vx, hvx, hmx⟩
    cases evalN_var_eq hvx rfl
    cases hmx with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_0 hlen] at heq; subst heq
      have hr := evalN_int_inv hb; injection hr with hr'; subst hr'
      exact ⟨[], rfl, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ _ hmx2 =>
      cases hmx2 with
      | conHit n2 _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2 hlen with ⟨h0, t0, rfl⟩; subst heq
        rcases evalN_int_add_inv hb with ⟨_, n4, _, hn4, a, b, h1, h2, hr⟩
        have ha := evalN_int_inv h1; injection ha with ha'; injection ha' with ha''; subst ha''
        rcases evalN_global_inv h2 with ⟨n5, hn5, gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [hp.l_length] at hglook; injection hglook with hgd; subst hgd
        rcases evalListN_1_inv hgvs with ⟨_, _, vt, rfl, hvt⟩
        cases evalN_var_eq hvt rfl
        have hn5lt : n5 < n := Nat.lt_trans hn5 (Nat.lt_trans hn4 (Nat.lt_trans (Nat.lt_succ_self n2) (Nat.lt_trans (Nat.lt_succ_self _) hn1)))
        rcases ih n5 hn5lt hgbody with ⟨ls, rfl, hls⟩
        injection hls with hls'; subst hls'
        refine ⟨h0 :: ls, rfl, ?_⟩
        rw [hr]; simp [Int.add_comm]
      | conMiss _ _ _ _ _ _ _ _ _ hmx3 => exact absurd hmx3 matchClauseN_nil_false

private theorem evalN_nth_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ {n : Nat} {ls : List Val} {i : Int} {r : Val},
      EvalN p n [("xs", encodeValList ls), ("i", Val.int i)] fn_nth.body (Result.val r) →
      0 ≤ i ∧ ls[i.toNat]? = some r := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ls i r h
    unfold fn_nth at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨n1, hn1, vx, hvx, hmx⟩
    cases evalN_var_eq hvx rfl
    cases ls with
    | nil =>
      rcases matchClauseN_con_miss (by decide) hmx with ⟨_, _, hmx2⟩
      exact absurd hmx2 matchClauseN_nil_false
    | cons x rest =>
      rcases matchClauseN_con_hit rfl hmx with ⟨n2, hn2, hb⟩
      rcases evalN_matchE_inv hb with ⟨n3, hn3, vc, hvc, hmc⟩
      rcases evalN_prim_inv hvc with ⟨_, _, pvs, hpvs, hprim⟩
      rcases evalListN_2_inv hpvs with ⟨_, _, _, _, v1, v2, rfl, h1, h2⟩
      cases evalN_var_eq h1 rfl
      have hv2 := evalN_int_inv h2; injection hv2 with hv2'; subst hv2'
      simp only [evalPrim, Result.val.injEq] at hprim; subst hprim
      by_cases hi0 : i = 0
      · subst hi0
        simp only [beq_self_eq_true, boolVal] at hmc
        rcases matchClauseN_con_hit rfl hmc with ⟨_, _, hbx⟩
        cases evalN_var_eq hbx rfl
        exact ⟨Int.le_refl 0, rfl⟩
      · have hbeq : (i == 0) = false := beq_false_of_ne hi0
        simp only [hbeq, boolVal] at hmc
        rcases matchClauseN_con_miss (by decide) hmc with ⟨n4, hn4, hmc2⟩
        rcases matchClauseN_con_hit rfl hmc2 with ⟨n5, hn5, hrec⟩
        rcases evalN_global_inv hrec with ⟨n6, hn6, gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [hp.l_nth] at hglook; injection hglook with hgd; subst hgd
        rcases evalListN_2_inv hgvs with ⟨_, _, _, _, g1, g2, rfl, hg1, hg2⟩
        cases evalN_var_eq hg1 rfl
        rcases evalN_int_sub_inv hg2 with ⟨_, _, _, _, a, b, hs1, hs2, hsub⟩
        have ha := evalN_var_eq hs1 rfl; injection ha with ha'; cases ha'
        have hb0 := evalN_int_inv hs2; injection hb0 with hb0'; injection hb0' with hb0''; cases hb0''
        subst hsub
        have hn6lt : n6 < n :=
          Nat.lt_trans hn6 (Nat.lt_trans hn5 (Nat.lt_trans hn4 (Nat.lt_trans hn3 (Nat.lt_trans hn2 hn1))))
        rcases ih n6 hn6lt hgbody with ⟨hge, hget⟩
        have htoNat : i.toNat = (i - 1).toNat + 1 := by omega
        refine ⟨by omega, ?_⟩
        rw [htoNat]; simpa using hget

private theorem evalN_drop_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ {n : Nat} {k : Int} {ls : List Val} {r : Val},
      EvalN p n [("n", Val.int k), ("xs", encodeValList ls)] fn_drop.body (Result.val r) →
      r = encodeValList (dropList k ls) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k ls r h
    unfold fn_drop at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨n1, hn1, vc, hvc, hmc⟩
    rcases evalN_prim_inv hvc with ⟨_, _, pvs, hpvs, hprim⟩
    rcases evalListN_2_inv hpvs with ⟨_, _, _, _, v1, v2, rfl, h1, h2⟩
    cases evalN_var_eq h1 rfl
    have hv2 := evalN_int_inv h2; injection hv2 with hv2'; subst hv2'
    simp only [evalPrim, Result.val.injEq] at hprim; subst hprim
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, boolVal] at hmc
      rcases matchClauseN_con_hit rfl hmc with ⟨_, _, hb⟩
      rw [evalN_var_eq hb rfl]; rfl
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      simp only [hbeq, boolVal] at hmc
      rcases matchClauseN_con_miss (by decide) hmc with ⟨n2, hn2, hmc2⟩
      rcases matchClauseN_con_hit rfl hmc2 with ⟨n3, hn3, hb⟩
      rcases evalN_matchE_inv hb with ⟨n4, hn4, vx, hvx, hmx⟩
      cases evalN_var_eq hvx rfl
      cases ls with
      | nil =>
        rcases matchClauseN_con_hit rfl hmx with ⟨_, _, hnil⟩
        rcases evalN_con_inv hnil with ⟨_, _, nvs, hnvs, hr⟩
        rw [evalListN_nil_inv hnvs] at hr; injection hr with hr'; subst hr'
        simp [dropList, encodeValList]
      | cons x rest =>
        rcases matchClauseN_con_miss (by decide) hmx with ⟨n5, hn5, hmx2⟩
        rcases matchClauseN_con_hit rfl hmx2 with ⟨n6, hn6, hrec⟩
        rcases evalN_global_inv hrec with ⟨n7, hn7, gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [hp.l_drop] at hglook; injection hglook with hgd; subst hgd
        rcases evalListN_2_inv hgvs with ⟨_, _, _, _, g1, g2, rfl, hg1, hg2⟩
        cases evalN_var_eq hg2 rfl
        rcases evalN_int_sub_inv hg1 with ⟨_, _, _, _, a, b, hs1, hs2, hsub⟩
        have ha := evalN_var_eq hs1 rfl; injection ha with ha'; cases ha'
        have hb0 := evalN_int_inv hs2; injection hb0 with hb0'; injection hb0' with hb0''; cases hb0''
        subst hsub
        have hn7lt : n7 < n :=
          Nat.lt_trans hn7 (Nat.lt_trans hn6 (Nat.lt_trans hn5 (Nat.lt_trans hn4
            (Nat.lt_trans hn3 (Nat.lt_trans hn2 hn1)))))
        have hih := ih n7 hn7lt hgbody
        rw [hih]
        unfold dropList
        by_cases hneg : k < 0
        · have hneg' : k - 1 < 0 := by omega
          simp [hneg, hneg']
        · have hpos : ¬ (k - 1 < 0) := by omega
          have htoNat : k.toNat = (k - 1).toNat + 1 := by omega
          simp only [hneg, hpos, ite_false]; rw [htoNat]; rfl

private theorem evalN_take_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ {n : Nat} {k : Int} {ls : List Val} {r : Val},
      EvalN p n [("n", Val.int k), ("xs", encodeValList ls)] fn_take.body (Result.val r) →
      r = encodeValList (takeList k ls) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k ls r h
    unfold fn_take at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨n1, hn1, vc, hvc, hmc⟩
    rcases evalN_prim_inv hvc with ⟨_, _, pvs, hpvs, hprim⟩
    rcases evalListN_2_inv hpvs with ⟨_, _, _, _, v1, v2, rfl, h1, h2⟩
    cases evalN_var_eq h1 rfl
    have hv2 := evalN_int_inv h2; injection hv2 with hv2'; subst hv2'
    simp only [evalPrim, Result.val.injEq] at hprim; subst hprim
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, boolVal] at hmc
      rcases matchClauseN_con_hit rfl hmc with ⟨_, _, hb⟩
      rcases evalN_con_inv hb with ⟨_, _, nvs, hnvs, hr⟩
      rw [evalListN_nil_inv hnvs] at hr; injection hr
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      simp only [hbeq, boolVal] at hmc
      rcases matchClauseN_con_miss (by decide) hmc with ⟨n2, hn2, hmc2⟩
      rcases matchClauseN_con_hit rfl hmc2 with ⟨n3, hn3, hb⟩
      rcases evalN_matchE_inv hb with ⟨n4, hn4, vx, hvx, hmx⟩
      cases evalN_var_eq hvx rfl
      cases ls with
      | nil =>
        rcases matchClauseN_con_hit rfl hmx with ⟨_, _, hnil⟩
        rcases evalN_con_inv hnil with ⟨_, _, nvs, hnvs, hr⟩
        rw [evalListN_nil_inv hnvs] at hr; injection hr with hr'; rw [hr']
        simp [takeList, encodeValList]
      | cons x rest =>
        rcases matchClauseN_con_miss (by decide) hmx with ⟨n5, hn5, hmx2⟩
        rcases matchClauseN_con_hit rfl hmx2 with ⟨n6, hn6, hcons⟩
        rcases evalN_con_inv hcons with ⟨n7, hn7, cvs, hcvs, hr⟩
        rcases evalListN_2_inv hcvs with ⟨_, n8, _, hn8, c1, c2, rfl, hc1, hc2⟩
        cases evalN_var_eq hc1 rfl
        rcases evalN_global_inv hc2 with ⟨n9, hn9, gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [hp.l_take] at hglook; injection hglook with hgd; subst hgd
        rcases evalListN_2_inv hgvs with ⟨_, _, _, _, g1, g2, rfl, hg1, hg2⟩
        cases evalN_var_eq hg2 rfl
        rcases evalN_int_sub_inv hg1 with ⟨_, _, _, _, a, b, hs1, hs2, hsub⟩
        have ha := evalN_var_eq hs1 rfl; injection ha with ha'; cases ha'
        have hb0 := evalN_int_inv hs2; injection hb0 with hb0'; injection hb0' with hb0''; cases hb0''
        subst hsub
        have hn9lt : n9 < n :=
          Nat.lt_trans hn9 (Nat.lt_trans hn8 (Nat.lt_trans hn7 (Nat.lt_trans hn6
            (Nat.lt_trans hn5 (Nat.lt_trans hn4 (Nat.lt_trans hn3 (Nat.lt_trans hn2 hn1)))))))
        have hih := ih n9 hn9lt hgbody
        injection hr with hr'; subst hr'; rw [hih]
        unfold takeList
        by_cases hneg : k < 0
        · have hneg' : k - 1 < 0 := by omega
          simp [hneg, hneg', encodeValList]
        · have hpos : ¬ (k - 1 < 0) := by omega
          have htoNat : k.toNat = (k - 1).toNat + 1 := by omega
          simp only [hneg, hpos, ite_false]; rw [htoNat]; rfl

private theorem evalN_proj_list_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ {n : Nat} {sn e : Val} {i m : Int} {r : Val},
      EvalN p n [("sname", sn), ("i", Val.int i), ("n", Val.int m), ("e", e)]
        fn_proj_list.body (Result.val r) →
      ∃ ps : List Val, r = encodeValList ps := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro sn e i m r h
    unfold fn_proj_list at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨n1, hn1, vc, hvc, hmc⟩
    rcases evalN_int_lt_inv hvc with ⟨_, _, _, _, a, b, h1, h2, hvc_eq⟩
    have ha := evalN_var_eq h1 rfl; injection ha with ha'; subst ha'
    have hb := evalN_var_eq h2 rfl; injection hb with hb'; subst hb'
    subst hvc_eq
    by_cases hlt : a < b
    · simp only [hlt, decide_true, boolVal] at hmc
      rcases matchClauseN_con_hit rfl hmc with ⟨n2, hn2, hcons⟩
      rcases evalN_con_inv hcons with ⟨n3, hn3, cvs, hcvs, hr⟩
      rcases evalListN_2_inv hcvs with ⟨_, n4, _, hn4, c1, c2, rfl, _, hc2⟩
      rcases evalN_global_inv hc2 with ⟨n5, hn5, gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_proj_list] at hglook; injection hglook with hgd; subst hgd
      rcases evalListN_4_inv hgvs with ⟨_, _, _, _, _, _, _, _, g1, g2, g3, g4, rfl, hg1, hg2, hg3, hg4⟩
      cases evalN_var_eq hg1 rfl; cases evalN_var_eq hg3 rfl; cases evalN_var_eq hg4 rfl
      rcases evalN_int_add_inv hg2 with ⟨_, _, _, _, a', b', ha1, hb1, hadd⟩
      have ha' := evalN_var_eq ha1 rfl; injection ha' with ha''; subst ha''
      have hb' := evalN_int_inv hb1; injection hb' with hb''; injection hb'' with hb'''; subst hb'''
      subst hadd
      have hn5lt : n5 < n :=
        Nat.lt_trans hn5 (Nat.lt_trans hn4 (Nat.lt_trans hn3 (Nat.lt_trans hn2 hn1)))
      rcases ih n5 hn5lt hgbody with ⟨ps, rfl⟩
      injection hr with hr'; subst hr'
      exact ⟨c1 :: ps, rfl⟩
    · simp only [hlt, decide_false, boolVal] at hmc
      rcases matchClauseN_con_miss (by decide) hmc with ⟨_, _, hmc2⟩
      rcases matchClauseN_con_hit rfl hmc2 with ⟨_, _, hnil⟩
      rcases evalN_con_inv hnil with ⟨_, _, nvs, hnvs, hr⟩
      rw [evalListN_nil_inv hnvs] at hr; injection hr with hr'; subst hr'
      exact ⟨[], rfl⟩

private theorem evalN_all_well_scoped_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {s : Val} {cenv : Env} (hs : lookupEnv cenv "s" = some s) :
    ∀ {n : Nat} {ls : List Val},
      EvalN p n
        [("p", Val.closure ["l"] (Expr.global "well-scoped?" [Expr.var "s", Expr.var "l"]) cenv),
         ("xs", encodeValList ls)]
        fn_all_p.body (Result.val (Val.con "True" [])) →
      ∀ l ∈ ls, Eval p [("s", s), ("l", l)] fn_well_scoped_p.body (Result.val (Val.con "True" [])) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ls h
    unfold fn_all_p at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨n1, hn1, vx, hvx, hmx⟩
    cases evalN_var_eq hvx rfl
    cases ls with
    | nil => intro _ hm; cases hm
    | cons x rest =>
      rcases matchClauseN_con_miss (by decide) hmx with ⟨n2, hn2, hmx2⟩
      rcases matchClauseN_con_hit rfl hmx2 with ⟨n3, hn3, hb⟩
      rcases evalN_matchE_inv hb with ⟨n4, hn4, vc, hvc, hmc⟩
      cases hvc with
      | call n5 _ _ _ _ _ _ vs _ hfn hargs _ hcall =>
        have hfn' := evalN_var_eq hfn rfl
        injection hfn' with hp' hb' hc'; subst hp'; subst hb'; subst hc'
        rcases evalListN_1_inv hargs with ⟨_, _, vx', rfl, hvx'⟩
        cases evalN_var_eq hvx' rfl
        rcases evalN_global_inv hcall with ⟨_, _, gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [hp.l_well_scoped_p] at hglook; injection hglook with hgd; subst hgd
        rcases evalListN_2_inv hgvs with ⟨_, _, _, _, gs, gl, rfl, hgs, hgl⟩
        have hgs_eq : gs = s := evalN_var_eq hgs (by simpa [lookupEnv] using hs)
        have hgl_eq : gl = x := evalN_var_eq hgl rfl
        subst hgs_eq; subst hgl_eq
        cases hmc with
        | conHit n6 _ _ _ _ _ _ vargs _ heq hlen hrec =>
          rw [vargs_0 hlen] at heq; subst heq
          rcases evalN_global_inv hrec with ⟨n7, hn7, rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [hp.l_all_p] at hrlook; injection hrlook with hrd; subst hrd
          rcases evalListN_2_inv hrvs with ⟨_, _, _, _, rp, rxs, rfl, hrp, hrxs⟩
          cases evalN_var_eq hrp rfl; cases evalN_var_eq hrxs rfl
          have hn7lt : n7 < n :=
            Nat.lt_trans hn7 (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_trans hn4 (Nat.lt_trans hn3 (Nat.lt_trans hn2 hn1))))
          intro l hl
          cases hl with
          | head => exact evalN_to_eval hgbody
          | tail _ hm => exact ih n7 hn7lt hrbody l hm
        | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
          cases hmc2 with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
            rcases evalN_con_inv hfalse with ⟨_, _, fvs, hfvs, hfr⟩
            rw [evalListN_nil_inv hfvs] at hfr; simp at hfr
          | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false

-- Spine lemmas (doc/proofs/O-CORE.md Lemma 1.1)

private theorem applyArgs_append (f : Val) (xs ys : List Val) :
    applyArgs f (xs ++ ys) = applyArgs (applyArgs f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (Val.con "App" [f, a])

private theorem evalN_app_args_onto_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ {n : Nat} {e : Val} {acc : List Val} {r : Val},
      EvalN p n [("e", e), ("acc", encodeValList acc)] fn_app_args_onto.body (Result.val r) →
      ∃ h xs, r = encodeValList (xs ++ acc) ∧ e = applyArgs h xs ∧
        (∀ f a, h ≠ Val.con "App" [f, a]) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e acc r h
    unfold fn_app_args_onto at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨n1, hn1, ve, hve, hme⟩
    cases evalN_var_eq hve rfl
    cases hme with
    | conHit n2 _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_2 hlen with ⟨f, a, rfl⟩; subst heq
      rcases evalN_global_inv hb with ⟨n3, hn3, gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_app_args_onto] at hglook; injection hglook with hgd; subst hgd
      rcases evalListN_2_inv hgvs with ⟨_, _, _, _, g1, g2, rfl, hg1, hg2⟩
      cases evalN_var_eq hg1 rfl
      rcases evalN_con_inv hg2 with ⟨_, _, cvs, hcvs, hcr⟩
      rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
      cases evalN_var_eq hc1 rfl; cases evalN_var_eq hc2 rfl
      injection hcr with hcr'; subst hcr'
      have hn3lt : n3 < n := Nat.lt_trans hn3 (Nat.lt_trans (Nat.lt_succ_self n2) hn1)
      rcases ih n3 hn3lt (acc := a :: acc) hgbody with ⟨hd, xs, hr, hf, hnot⟩
      refine ⟨hd, xs ++ [a], ?_, ?_, hnot⟩
      · rw [hr, List.append_assoc]; rfl
      · rw [applyArgs_append, ← hf]; rfl
    | conMiss _ _ _ _ _ _ _ _ hmiss hme2 =>
      rcases matchClauseN_default_inv hme2 with ⟨_, _, hb⟩
      cases evalN_var_eq hb rfl
      refine ⟨e, [], rfl, rfl, ?_⟩
      intro f a hfa
      exact hmiss [f, a] hfa rfl

private theorem evalN_app_args_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} {e r : Val}
    (h : EvalN p n [("e", e)] fn_app_args.body (Result.val r)) :
    ∃ hd xs, r = encodeValList xs ∧ e = applyArgs hd xs ∧ (∀ f a, hd ≠ Val.con "App" [f, a]) := by
  unfold fn_app_args at h; dsimp only at h
  rcases evalN_global_inv h with ⟨_, _, gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hp.l_app_args_onto] at hglook; injection hglook with hgd; subst hgd
  rcases evalListN_2_inv hgvs with ⟨_, _, _, _, g1, g2, rfl, hg1, hg2⟩
  cases evalN_var_eq hg1 rfl
  rcases evalN_con_inv hg2 with ⟨_, _, nvs, hnvs, hnr⟩
  rw [evalListN_nil_inv hnvs] at hnr; injection hnr with hnr'; subst hnr'
  rcases evalN_app_args_onto_inv hp (acc := []) hgbody with ⟨hd, xs, hr, he, hnot⟩
  rw [List.append_nil] at hr
  exact ⟨hd, xs, hr, he, hnot⟩

private theorem evalN_app_head_unique {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ {n : Nat} {hd h' : Val} {xs : List Val},
      (∀ f a, hd ≠ Val.con "App" [f, a]) →
      EvalN p n [("e", applyArgs hd xs)] fn_app_head.body (Result.val h') →
      h' = hd := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hd h' xs hnot h
    cases hxs : xs.reverse with
    | nil =>
      have : xs = [] := List.reverse_eq_nil_iff.mp hxs
      subst this
      unfold fn_app_head at h; dsimp only at h
      rcases evalN_matchE_inv h with ⟨_, _, ve, hve, hme⟩
      cases evalN_var_eq hve rfl
      cases hme with
      | conHit _ _ _ _ _ _ _ vargs _ heq hlen _ =>
        rcases vargs_2 hlen with ⟨f, a, rfl⟩
        exact absurd heq (hnot f a)
      | conMiss _ _ _ _ _ _ _ _ _ hme2 =>
        rcases matchClauseN_default_inv hme2 with ⟨_, _, hb⟩
        exact evalN_var_eq hb rfl
    | cons a revRest =>
      have hxs' : xs = revRest.reverse ++ [a] := by
        have := congrArg List.reverse hxs
        simpa using this
      rw [hxs', applyArgs_append] at h
      dsimp only [applyArgs] at h
      unfold fn_app_head at h; dsimp only at h
      rcases evalN_matchE_inv h with ⟨n1, hn1, ve, hve, hme⟩
      cases evalN_var_eq hve rfl
      rcases matchClauseN_con_hit rfl hme with ⟨n2, hn2, hb⟩
      rcases evalN_global_inv hb with ⟨n3, hn3, gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_app_head] at hglook; injection hglook with hgd; subst hgd
      rcases evalListN_1_inv hgvs with ⟨_, _, gf, rfl, hgf⟩
      cases evalN_var_eq hgf rfl
      exact ih n3 (Nat.lt_trans hn3 (Nat.lt_trans hn2 hn1)) hnot hgbody

private theorem evalN_app_head_exists {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ {n : Nat} {e hd : Val},
      EvalN p n [("e", e)] fn_app_head.body (Result.val hd) →
      ∃ xs, e = applyArgs hd xs ∧ (∀ f a, hd ≠ Val.con "App" [f, a]) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e hd h
    unfold fn_app_head at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨n1, hn1, ve, hve, hme⟩
    cases evalN_var_eq hve rfl
    cases hme with
    | conHit n2 _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_2 hlen with ⟨f, a, rfl⟩; subst heq
      rcases evalN_global_inv hb with ⟨n3, hn3, gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_app_head] at hglook; injection hglook with hgd; subst hgd
      rcases evalListN_1_inv hgvs with ⟨_, _, gf, rfl, hgf⟩
      cases evalN_var_eq hgf rfl
      rcases ih n3 (Nat.lt_trans hn3 (Nat.lt_trans (Nat.lt_succ_self n2) hn1)) hgbody with ⟨xs, rfl, hnot⟩
      exact ⟨xs ++ [a], by rw [applyArgs_append]; rfl, hnot⟩
    | conMiss _ _ _ _ _ _ _ _ hmiss hme2 =>
      rcases matchClauseN_default_inv hme2 with ⟨_, _, hb⟩
      cases evalN_var_eq hb rfl
      exact ⟨[], rfl, fun f a hfa => hmiss [f, a] hfa rfl⟩

private theorem evalN_apply_args_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ {n : Nat} {f r : Val} {xs : List Val},
      EvalN p n [("f", f), ("args", encodeValList xs)] fn_apply_args.body (Result.val r) →
      r = applyArgs f xs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f r xs h
    unfold fn_apply_args at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨n1, hn1, va, hva, hma⟩
    cases evalN_var_eq hva rfl
    cases xs with
    | nil =>
      rcases matchClauseN_con_hit rfl hma with ⟨_, _, hb⟩
      exact evalN_var_eq hb rfl
    | cons a rest =>
      rcases matchClauseN_con_miss (by decide) hma with ⟨n2, hn2, hma2⟩
      rcases matchClauseN_con_hit rfl hma2 with ⟨n3, hn3, hb⟩
      rcases evalN_global_inv hb with ⟨n4, hn4, gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_apply_args] at hglook; injection hglook with hgd; subst hgd
      rcases evalListN_2_inv hgvs with ⟨_, _, _, _, g1, g2, rfl, hg1, hg2⟩
      cases evalN_var_eq hg2 rfl
      rcases evalN_con_inv hg1 with ⟨_, _, avs, havs, har⟩
      rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
      cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl
      injection har with har'; subst har'
      simpa [applyArgs] using ih n4 (Nat.lt_trans hn4 (Nat.lt_trans hn3 (Nat.lt_trans hn2 hn1))) hgbody

private theorem defeq_applyArgs {p : Prog} {TT : TypeTheory p} {E Δ : Val} {Γ : CtxData}
    {f g : Val} (args : List Val) (h : TT.DefEq E Δ Γ f g) :
    TT.DefEq E Δ Γ (applyArgs f args) (applyArgs g args) := by
  induction args generalizing f g with
  | nil => exact h
  | cons a rest ih => exact ih (TT.c_app h TT.defeq_refl)

private inductive PairwiseDefEq {p : Prog} (TT : TypeTheory p) (E Δ : Val) (Γ : CtxData) :
    List Val → List Val → Prop where
  | nil : PairwiseDefEq TT E Δ Γ [] []
  | cons {x y : Val} {xs ys : List Val} :
      TT.DefEq E Δ Γ x y → PairwiseDefEq TT E Δ Γ xs ys →
      PairwiseDefEq TT E Δ Γ (x :: xs) (y :: ys)

private theorem defeq_applyArgs_pairwise {p : Prog} {TT : TypeTheory p} {E Δ : Val} {Γ : CtxData}
    {f g : Val} {xs ys : List Val} (hf : TT.DefEq E Δ Γ f g)
    (hargs : PairwiseDefEq TT E Δ Γ xs ys) :
    TT.DefEq E Δ Γ (applyArgs f xs) (applyArgs g ys) := by
  induction hargs generalizing f g with
  | nil => exact hf
  | cons hab _ ih => exact ih (TT.c_app hf hab)

-- Scope accessors (`kernel/context.kc`)

private theorem evalN_scope_env_inv {p : Prog} {n : Nat} {E Δ : Val} {Γ : CtxData} {r : Val}
    (h : EvalN p n [("s", mkScope E Δ Γ)] fn_scope_env.body (Result.val r)) : r = E := by
  unfold fn_scope_env at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, vs, hvs, hms⟩
  cases evalN_var_eq hvs rfl
  rcases matchClauseN_con_hit rfl hms with ⟨_, _, hb⟩
  exact evalN_var_eq hb rfl

private theorem evalN_scope_depth_inv {p : Prog} {n : Nat} {E Δ : Val} {Γ : CtxData} {r : Val}
    (h : EvalN p n [("s", mkScope E Δ Γ)] fn_scope_depth.body (Result.val r)) :
    r = Val.int Γ.depth := by
  unfold fn_scope_depth at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, vs, hvs, hms⟩
  cases evalN_var_eq hvs rfl
  rcases matchClauseN_con_hit rfl hms with ⟨_, _, hb⟩
  rcases evalN_matchE_inv hb with ⟨_, _, vc, hvc, hmc⟩
  cases evalN_var_eq hvc rfl
  rcases matchClauseN_con_hit rfl hmc with ⟨_, _, hbd⟩
  exact evalN_var_eq hbd rfl

private theorem evalN_local_type_inv {p : Prog} {n : Nat} {entry r : Val}
    (h : EvalN p n [("entry", entry)] fn_local_type.body (Result.val r)) :
    entry = Val.con "LocalDecl" [r] ∨ ∃ v, entry = Val.con "LocalDef" [r, v] := by
  unfold fn_local_type at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, ve, hve, hme⟩
  cases evalN_var_eq hve rfl
  cases hme with
  | conHit _ _ _ _ _ _ _ vargs _ heq hlen hb =>
    rcases vargs_1 hlen with ⟨ty, rfl⟩; subst heq
    cases evalN_var_eq hb rfl
    exact Or.inl rfl
  | conMiss _ _ _ _ _ _ _ _ _ hme2 =>
    cases hme2 with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_2 hlen with ⟨ty, v, rfl⟩; subst heq
      cases evalN_var_eq hb rfl
      exact Or.inr ⟨v, rfl⟩
    | conMiss _ _ _ _ _ _ _ _ _ hme3 => exact absurd hme3 matchClauseN_nil_false

-- O-STR-1: fvar-bound, scope-local, scope-push, scope-truncate (ADR-036)

private theorem evalN_fvar_bound_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ {n : Nat} {e v : Val},
      EvalN p n [("e", e)] fn_fvar_bound.body (Result.val v) →
      ∃ b : Int, v = Val.int b ∧ AllFVarsBelow b e := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e v h
    unfold fn_fvar_bound at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨n1, hn1, ve, hve, hme⟩
    cases evalN_var_eq hve rfl
    cases hme with
    | conHit _ _ _ _ _ _ _ vargs _ heq hlen hb => -- FVar k
      rcases vargs_1 hlen with ⟨kv, rfl⟩; subst heq
      rcases evalN_int_add_inv hb with ⟨_, _, _, _, a, b, h1, h2, hr⟩
      have ha := evalN_var_eq h1 rfl; subst ha
      have hb0 := evalN_int_inv h2; injection hb0 with hb0'; injection hb0' with hb0''; subst hb0''
      exact ⟨a + 1, hr, AllFVarsBelow.fvar (by omega)⟩
    | conMiss _ _ _ _ _ _ _ _ hm1 hme2 =>
      cases hme2 with
      | conHit n2 _ _ _ _ _ _ vargs _ heq hlen hb => -- App f a
        rcases vargs_2 hlen with ⟨f, a, rfl⟩; subst heq
        rcases evalN_global_inv hb with ⟨n3, hn3, gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [hp.l_int_max] at hglook; injection hglook with hgd; subst hgd
        rcases evalListN_2_inv hgvs with ⟨n4, n5, hn4, hn5, g1, g2, rfl, hg1, hg2⟩
        rcases evalN_global_inv hg1 with ⟨n4', hn4', fvs, fd, hfvs, hflook, _, hfbody⟩
        rw [hp.l_fvar_bound] at hflook; injection hflook with hfd; subst hfd
        rcases evalListN_1_inv hfvs with ⟨_, _, vf, rfl, hvf⟩; cases evalN_var_eq hvf rfl
        rcases evalN_global_inv hg2 with ⟨n5', hn5', avs, ad, havs, halook, _, habody⟩
        rw [hp.l_fvar_bound] at halook; injection halook with had; subst had
        rcases evalListN_1_inv havs with ⟨_, _, va, rfl, hva⟩; cases evalN_var_eq hva rfl
        have hn2lt : n2 < n := Nat.lt_trans (Nat.lt_succ_self n2) (Nat.lt_trans (Nat.lt_succ_self _) hn1)
        rcases ih n4' (Nat.lt_trans hn4' (Nat.lt_trans hn4 (Nat.lt_trans hn3 hn2lt))) hfbody with ⟨bf, rfl, hbf⟩
        rcases ih n5' (Nat.lt_trans hn5' (Nat.lt_trans hn5 (Nat.lt_trans hn3 hn2lt))) habody with ⟨ba, rfl, hba⟩
        have hmax := evalN_int_max_inv hgbody
        refine ⟨if bf < ba then ba else bf, hmax, AllFVarsBelow.app ?_ ?_⟩
        · exact allFVarsBelow_mono (by split <;> omega) hbf
        · exact allFVarsBelow_mono (by split <;> omega) hba
      | conMiss _ _ _ _ _ _ _ _ hm2 hme3 =>
        cases hme3 with
        | conHit n2 _ _ _ _ _ _ vargs _ heq hlen hb => -- Lam d b
          rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
          rcases evalN_global_inv hb with ⟨n3, hn3, gvs, gd, hgvs, hglook, _, hgbody⟩
          rw [hp.l_int_max] at hglook; injection hglook with hgd; subst hgd
          rcases evalListN_2_inv hgvs with ⟨n4, n5, hn4, hn5, g1, g2, rfl, hg1, hg2⟩
          rcases evalN_global_inv hg1 with ⟨n4', hn4', fvs, fd, hfvs, hflook, _, hfbody⟩
          rw [hp.l_fvar_bound] at hflook; injection hflook with hfd; subst hfd
          rcases evalListN_1_inv hfvs with ⟨_, _, vf, rfl, hvf⟩; cases evalN_var_eq hvf rfl
          rcases evalN_global_inv hg2 with ⟨n5', hn5', avs, ad, havs, halook, _, habody⟩
          rw [hp.l_fvar_bound] at halook; injection halook with had; subst had
          rcases evalListN_1_inv havs with ⟨_, _, va, rfl, hva⟩; cases evalN_var_eq hva rfl
          have hn2lt : n2 < n := Nat.lt_trans (Nat.lt_succ_self n2) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hn1))
          rcases ih n4' (Nat.lt_trans hn4' (Nat.lt_trans hn4 (Nat.lt_trans hn3 hn2lt))) hfbody with ⟨bd, rfl, hbd⟩
          rcases ih n5' (Nat.lt_trans hn5' (Nat.lt_trans hn5 (Nat.lt_trans hn3 hn2lt))) habody with ⟨bb, rfl, hbb⟩
          have hmax := evalN_int_max_inv hgbody
          refine ⟨if bd < bb then bb else bd, hmax, AllFVarsBelow.lam ?_ ?_⟩
          · exact allFVarsBelow_mono (by split <;> omega) hbd
          · exact allFVarsBelow_mono (by split <;> omega) hbb
        | conMiss _ _ _ _ _ _ _ _ hm3 hme4 =>
          cases hme4 with
          | conHit n2 _ _ _ _ _ _ vargs _ heq hlen hb => -- Pi d b
            rcases vargs_2 hlen with ⟨d, b, rfl⟩; subst heq
            rcases evalN_global_inv hb with ⟨n3, hn3, gvs, gd, hgvs, hglook, _, hgbody⟩
            rw [hp.l_int_max] at hglook; injection hglook with hgd; subst hgd
            rcases evalListN_2_inv hgvs with ⟨n4, n5, hn4, hn5, g1, g2, rfl, hg1, hg2⟩
            rcases evalN_global_inv hg1 with ⟨n4', hn4', fvs, fd, hfvs, hflook, _, hfbody⟩
            rw [hp.l_fvar_bound] at hflook; injection hflook with hfd; subst hfd
            rcases evalListN_1_inv hfvs with ⟨_, _, vf, rfl, hvf⟩; cases evalN_var_eq hvf rfl
            rcases evalN_global_inv hg2 with ⟨n5', hn5', avs, ad, havs, halook, _, habody⟩
            rw [hp.l_fvar_bound] at halook; injection halook with had; subst had
            rcases evalListN_1_inv havs with ⟨_, _, va, rfl, hva⟩; cases evalN_var_eq hva rfl
            have hn2lt : n2 < n :=
              Nat.lt_trans (Nat.lt_succ_self n2) (Nat.lt_trans (Nat.lt_succ_self _)
                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hn1)))
            rcases ih n4' (Nat.lt_trans hn4' (Nat.lt_trans hn4 (Nat.lt_trans hn3 hn2lt))) hfbody with ⟨bd, rfl, hbd⟩
            rcases ih n5' (Nat.lt_trans hn5' (Nat.lt_trans hn5 (Nat.lt_trans hn3 hn2lt))) habody with ⟨bb, rfl, hbb⟩
            have hmax := evalN_int_max_inv hgbody
            refine ⟨if bd < bb then bb else bd, hmax, AllFVarsBelow.pi ?_ ?_⟩
            · exact allFVarsBelow_mono (by split <;> omega) hbd
            · exact allFVarsBelow_mono (by split <;> omega) hbb
          | conMiss _ _ _ _ _ _ _ _ hm4 hme5 =>
            cases hme5 with
            | conHit n2 _ _ _ _ _ _ vargs _ heq hlen hb => -- Let t v b
              rcases vargs_3 hlen with ⟨t, val, body, rfl⟩; subst heq
              rcases evalN_global_inv hb with ⟨n3, hn3, gvs, gd, hgvs, hglook, _, hgbody⟩
              rw [hp.l_int_max] at hglook; injection hglook with hgd; subst hgd
              rcases evalListN_2_inv hgvs with ⟨n4, n5, hn4, hn5, g1, g2, rfl, hg1, hg2⟩
              rcases evalN_global_inv hg1 with ⟨n4', hn4', tvs, td, htvs, htlook, _, htbody⟩
              rw [hp.l_fvar_bound] at htlook; injection htlook with htd; subst htd
              rcases evalListN_1_inv htvs with ⟨_, _, vt, rfl, hvt⟩; cases evalN_var_eq hvt rfl
              rcases evalN_global_inv hg2 with ⟨n5', hn5', mvs, md, hmvs, hmlook, _, hmbody⟩
              rw [hp.l_int_max] at hmlook; injection hmlook with hmd; subst hmd
              rcases evalListN_2_inv hmvs with ⟨n6, n7, hn6, hn7, m1, m2, rfl, hm1', hm2'⟩
              rcases evalN_global_inv hm1' with ⟨n6', hn6', vvs, vd, hvvs, hvlook, _, hvbody⟩
              rw [hp.l_fvar_bound] at hvlook; injection hvlook with hvd; subst hvd
              rcases evalListN_1_inv hvvs with ⟨_, _, vv, rfl, hvv⟩; cases evalN_var_eq hvv rfl
              rcases evalN_global_inv hm2' with ⟨n7', hn7', bvs, bd0, hbvs, hblook, _, hbbody⟩
              rw [hp.l_fvar_bound] at hblook; injection hblook with hbd0; subst hbd0
              rcases evalListN_1_inv hbvs with ⟨_, _, vb, rfl, hvb⟩; cases evalN_var_eq hvb rfl
              have hn2lt : n2 < n :=
                Nat.lt_trans (Nat.lt_succ_self n2) (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) hn1))))
              have hn5lt : n5' < n := Nat.lt_trans hn5' (Nat.lt_trans hn5 (Nat.lt_trans hn3 hn2lt))
              rcases ih n4' (Nat.lt_trans hn4' (Nat.lt_trans hn4 (Nat.lt_trans hn3 hn2lt))) htbody with ⟨bt, rfl, hbt⟩
              rcases ih n6' (Nat.lt_trans hn6' (Nat.lt_trans hn6 hn5lt)) hvbody with ⟨bv, rfl, hbv⟩
              rcases ih n7' (Nat.lt_trans hn7' (Nat.lt_trans hn7 hn5lt)) hbbody with ⟨bb, rfl, hbb⟩
              have hmax2 := evalN_int_max_inv hmbody; subst hmax2
              have hmax1 := evalN_int_max_inv hgbody
              refine ⟨if bt < (if bv < bb then bb else bv) then (if bv < bb then bb else bv) else bt,
                hmax1, AllFVarsBelow.letE ?_ ?_ ?_⟩
              · exact allFVarsBelow_mono (by split <;> omega) hbt
              · exact allFVarsBelow_mono (by split <;> split <;> omega) hbv
              · exact allFVarsBelow_mono (by split <;> split <;> omega) hbb
            | conMiss _ _ _ _ _ _ _ _ hm5 hme6 =>
              cases hme6 with
              | conHit n2 _ _ _ _ _ _ vargs _ heq hlen hb => -- Proj s i x
                rcases vargs_3 hlen with ⟨sn, i, x, rfl⟩; subst heq
                rcases evalN_global_inv hb with ⟨n3, hn3, gvs, gd, hgvs, hglook, _, hgbody⟩
                rw [hp.l_fvar_bound] at hglook; injection hglook with hgd; subst hgd
                rcases evalListN_1_inv hgvs with ⟨_, _, vx, rfl, hvx⟩; cases evalN_var_eq hvx rfl
                have hn2lt : n2 < n :=
                  Nat.lt_trans (Nat.lt_succ_self n2) (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hn1)))))
                rcases ih n3 (Nat.lt_trans hn3 hn2lt) hgbody with ⟨bx, rfl, hbx⟩
                exact ⟨bx, rfl, AllFVarsBelow.proj hbx⟩
              | conMiss _ _ _ _ _ _ _ _ hm6 hme7 =>
                rcases matchClauseN_default_inv hme7 with ⟨_, _, hb⟩
                have hr := evalN_int_inv hb; injection hr with hr'; subst hr'
                exact ⟨0, rfl, AllFVarsBelow.other
                  (fun k hk => hm1 [k] hk rfl)
                  (fun f a hfa => hm2 [f, a] hfa rfl)
                  (fun d b hdb => hm3 [d, b] hdb rfl)
                  (fun d b hdb => hm4 [d, b] hdb rfl)
                  (fun t v' b htv => hm5 [t, v', b] htv rfl)
                  (fun sn i x hsn => hm6 [sn, i, x] hsn rfl)⟩

/-- **O-STR-1 (`fvar-bound`, `kernel/expr.kc`):**
    `fvar-bound e` returns an integer `b` strictly greater than the level of
    every `(FVar k)` occurring in `e`. -/
theorem O_STR_1_fvar_bound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {e v : Val} (h : Eval p [("e", e)] fn_fvar_bound.body (Result.val v)) :
    ∃ b : Int, v = Val.int b ∧ AllFVarsBelow b e := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact evalN_fvar_bound_inv hp hn

private theorem evalN_scope_local_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} {E Δ : Val} {Γ : CtxData} {k : Int} {v : Val}
    (h : EvalN p n [("s", mkScope E Δ Γ), ("k", Val.int k)] fn_scope_local.body (Result.val v)) :
    0 ≤ k ∧ k < Γ.depth ∧ Γ.lookup k = some v := by
  unfold fn_scope_local at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, vs, hvs, hms⟩
  cases evalN_var_eq hvs rfl
  rcases matchClauseN_con_hit rfl hms with ⟨_, _, hb1⟩
  rcases evalN_matchE_inv hb1 with ⟨_, _, vc, hvc, hmc⟩
  cases evalN_var_eq hvc rfl
  rcases matchClauseN_con_hit rfl hmc with ⟨_, _, hb2⟩
  rcases evalN_matchE_inv hb2 with ⟨_, _, vb, hvb, hmb⟩
  cases hmb with
  | conHit _ _ _ _ _ _ _ vargs _ heq hlen hnth =>
    rw [vargs_0 hlen] at heq; subst heq
    rcases evalN_and_true_inv hvb with ⟨_, _, _, _, hnot, hlt⟩
    rcases evalN_global_inv hnot with ⟨_, _, nvs, nd, hnvs, hnlook, _, hnbody⟩
    rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalListN_1_inv hnvs with ⟨_, _, vn, rfl, hvn⟩
    rcases evalN_int_lt_inv hvn with ⟨_, _, _, _, a1, b1, ha1, hb1', hvn_eq⟩
    have ha1' := evalN_var_eq ha1 rfl; injection ha1' with ha1''; cases ha1''
    have hb1'' := evalN_int_inv hb1'; injection hb1'' with hb1'''; injection hb1''' with hb1''''; cases hb1''''
    have hvn_f : vn = Val.con "False" [] := by
      rcases evalN_not_inv hnbody with ⟨_, hcontra⟩ | ⟨hf, _⟩
      · simp at hcontra
      · exact hf
    have hk_ge : 0 ≤ k := by
      rw [hvn_f] at hvn_eq
      by_cases hlt0 : k < 0
      · simp [hlt0, boolVal] at hvn_eq
      · omega
    rcases evalN_int_lt_inv hlt with ⟨_, _, _, _, a2, b2, ha2, hb2', hlt_eq⟩
    have ha2' := evalN_var_eq ha2 rfl; injection ha2' with ha2''; cases ha2''
    have hb2'' := evalN_var_eq hb2' rfl; injection hb2'' with hb2'''; cases hb2'''
    have hk_lt : k < Γ.depth := by
      by_cases hlt1 : k < Γ.depth
      · exact hlt1
      · simp [hlt1, boolVal] at hlt_eq
    rcases evalN_global_inv hnth with ⟨_, _, gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_nth] at hglook; injection hglook with hgd; subst hgd
    rcases evalListN_2_inv hgvs with ⟨_, _, _, _, g1, g2, rfl, hg1, hg2⟩
    cases evalN_var_eq hg1 rfl
    rcases evalN_int_sub_inv hg2 with ⟨_, _, _, _, s1, s2, hs1, hs2, hsub⟩
    rcases evalN_int_sub_inv hs1 with ⟨_, _, _, _, d1, o1, hd1, ho1, hsub1⟩
    have hd1' := evalN_var_eq hd1 rfl; injection hd1' with hd1''; subst hd1''
    have ho1' := evalN_int_inv ho1; injection ho1' with ho1''; injection ho1'' with ho1'''; subst ho1'''
    injection hsub1 with hsub1'; subst hsub1'
    have hs2' := evalN_var_eq hs2 rfl; injection hs2' with hs2''; subst hs2''
    subst hsub
    rcases evalN_nth_inv hp hgbody with ⟨_, hget⟩
    refine ⟨hk_ge, hk_lt, ?_⟩
    simp only [CtxData.lookup, hk_ge, hk_lt, and_self, ite_true]
    exact hget
  | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
    cases hmb2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
    | conMiss _ _ _ _ _ _ _ _ _ hmb3 => exact absurd hmb3 matchClauseN_nil_false

/-- **O-STR-1 (`scope-local`, `kernel/context.kc`):**
    `scope-local s k` returns the exact local entry at level `k` (`0 ≤ k < depth`)
    and never returns a value for out-of-range `k`. -/
theorem O_STR_1_scope_local {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {k : Int} {v : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("k", Val.int k)] fn_scope_local.body (Result.val v)) :
    0 ≤ k ∧ k < Γ.depth ∧ Γ.lookup k = some v := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact evalN_scope_local_inv hp hn

private theorem evalN_scope_push_inv {p : Prog} {n : Nat} {E Δ : Val} {Γ : CtxData} {entry r : Val}
    (h : EvalN p n [("s", mkScope E Δ Γ), ("entry", entry)] fn_scope_push.body (Result.val r)) :
    r = mkScope E Δ (Γ.push entry) := by
  unfold fn_scope_push at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, vs, hvs, hms⟩
  cases evalN_var_eq hvs rfl
  rcases matchClauseN_con_hit rfl hms with ⟨_, _, hb1⟩
  rcases evalN_matchE_inv hb1 with ⟨_, _, vc, hvc, hmc⟩
  cases evalN_var_eq hvc rfl
  rcases matchClauseN_con_hit rfl hmc with ⟨_, _, hb2⟩
  rcases evalN_con_inv hb2 with ⟨_, _, svs, hsvs, hsr⟩
  rcases evalListN_3_inv hsvs with ⟨_, _, _, _, _, _, s1, s2, s3, rfl, hs1, hs2, hs3⟩
  cases evalN_var_eq hs1 rfl; cases evalN_var_eq hs2 rfl
  rcases evalN_con_inv hs3 with ⟨_, _, cvs, hcvs, hcr⟩
  rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
  rcases evalN_int_add_inv hc1 with ⟨_, _, _, _, a, b, ha, hb, hadd⟩
  have ha' := evalN_var_eq ha rfl; injection ha' with ha''; subst ha''
  have hb' := evalN_int_inv hb; injection hb' with hb''; injection hb'' with hb'''; subst hb'''
  subst hadd
  rcases evalN_con_inv hc2 with ⟨_, _, evs, hevs, her⟩
  rcases evalListN_2_inv hevs with ⟨_, _, _, _, e1, e2, rfl, he1, he2⟩
  cases evalN_var_eq he1 rfl; cases evalN_var_eq he2 rfl
  injection her with her'; subst her'
  injection hcr with hcr'; subst hcr'
  injection hsr

/-- **O-STR-1 (`scope-push`, `kernel/context.kc`):**
    `scope-push s entry` pushes `entry` at fresh level `Γ.depth`, preserves `CtxOk`,
    binds `Γ.depth` to `entry`, and preserves every existing level `j < Γ.depth`. -/
theorem O_STR_1_scope_push {p : Prog} {E Δ : Val} {Γ : CtxData} {entry r : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("entry", entry)] fn_scope_push.body (Result.val r)) :
    r = mkScope E Δ (Γ.push entry) ∧
    (CtxOk Γ → LocalOk Γ.depth entry → CtxOk (Γ.push entry)) ∧
    (0 ≤ Γ.depth → (Γ.push entry).lookup Γ.depth = some entry) ∧
    (∀ j : Int, j < Γ.depth → (Γ.push entry).lookup j = Γ.lookup j) := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  refine ⟨evalN_scope_push_inv hn, ?_, ?_, ?_⟩
  · intro ⟨hdep, hok⟩ hloc
    refine ⟨by simp [CtxData.push, hdep], EntriesOk.cons hok ?_⟩
    rw [← hdep]; exact hloc
  · intro hge
    simp only [CtxData.push, CtxData.lookup]
    have hlt : Γ.depth < Γ.depth + 1 := by omega
    simp only [hge, hlt, and_self, ite_true]
    have h0 : (Γ.depth + 1 - 1 - Γ.depth).toNat = 0 := by omega
    rw [h0]; rfl
  · intro j hj
    simp only [CtxData.push, CtxData.lookup]
    by_cases hj0 : 0 ≤ j
    · have hj1 : j < Γ.depth + 1 := by omega
      simp only [hj0, hj, hj1, and_self, ite_true]
      have hidx : (Γ.depth + 1 - 1 - j).toNat = (Γ.depth - 1 - j).toNat + 1 := by omega
      rw [hidx]; rfl
    · simp [hj0]

private theorem evalN_scope_truncate_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} {E Δ : Val} {Γ : CtxData} {k : Int} {r : Val}
    (h : EvalN p n [("s", mkScope E Δ Γ), ("k", Val.int k)] fn_scope_truncate.body (Result.val r)) :
    ∃ Γ' : CtxData,
      r = mkScope E Δ Γ' ∧
      CtxPrefix Γ' Γ ∧
      (0 ≤ k → CtxOk Γ → CtxOk Γ' ∧ ∀ j : Int, 0 ≤ j → j < k → Γ'.lookup j = Γ.lookup j) := by
  unfold fn_scope_truncate at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, vs, hvs, hms⟩
  cases evalN_var_eq hvs rfl
  rcases matchClauseN_con_hit rfl hms with ⟨_, _, hb1⟩
  rcases evalN_matchE_inv hb1 with ⟨_, _, vc, hvc, hmc⟩
  cases evalN_var_eq hvc rfl
  rcases matchClauseN_con_hit rfl hmc with ⟨_, _, hb2⟩
  rcases evalN_matchE_inv hb2 with ⟨_, _, vb, hvb, hmb⟩
  rcases evalN_int_lt_inv hvb with ⟨_, _, _, _, a, b, ha, hb, hvb_eq⟩
  have ha' := evalN_var_eq ha rfl; injection ha' with ha''; cases ha''
  have hb' := evalN_var_eq hb rfl; injection hb' with hb''; cases hb''
  subst hvb_eq
  by_cases hlt : k < Γ.depth
  · simp only [hlt, decide_true, boolVal] at hmb
    rcases matchClauseN_con_hit rfl hmb with ⟨_, _, hcon⟩
    rcases evalN_con_inv hcon with ⟨_, _, svs, hsvs, hsr⟩
    rcases evalListN_3_inv hsvs with ⟨_, _, _, _, _, _, s1, s2, s3, rfl, hs1, hs2, hs3⟩
    cases evalN_var_eq hs1 rfl; cases evalN_var_eq hs2 rfl
    rcases evalN_con_inv hs3 with ⟨_, _, cvs, hcvs, hcr⟩
    rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
    cases evalN_var_eq hc1 rfl
    rcases evalN_global_inv hc2 with ⟨_, _, dvs, dd, hdvs, hdlook, _, hdbody⟩
    rw [hp.l_drop] at hdlook; injection hdlook with hdd; subst hdd
    rcases evalListN_2_inv hdvs with ⟨_, _, _, _, d1, d2, rfl, hd1, hd2⟩
    cases evalN_var_eq hd2 rfl
    rcases evalN_int_sub_inv hd1 with ⟨_, _, _, _, x1, x2, hx1, hx2, hsub⟩
    have hx1' := evalN_var_eq hx1 rfl; injection hx1' with hx1''; cases hx1''
    have hx2' := evalN_var_eq hx2 rfl; injection hx2' with hx2''; cases hx2''
    subst hsub
    have hdrop := evalN_drop_inv hp hdbody
    have hpos : ¬ (Γ.depth - k < 0) := by omega
    simp only [dropList, hpos, ite_false] at hdrop
    subst hdrop
    injection hcr with hcr'; subst hcr'
    injection hsr with hsr'; subst hsr'
    refine ⟨⟨k, Γ.entries.drop (Γ.depth - k).toNat⟩, rfl, ?_, ?_⟩
    · exact Or.inr ⟨(Γ.depth - k).toNat, rfl, by dsimp only; omega⟩
    · intro hk0 ⟨hdep, hok⟩
      refine ⟨⟨?_, entriesOk_drop _ _ hok⟩, ?_⟩
      · simp [List.length_drop]; omega
      · intro j hj0 hjk
        have hjb : j < Γ.depth := by omega
        simp only [CtxData.lookup, hj0, hjk, hjb, and_self, ite_true]
        rw [List.getElem?_drop]
        have hidx : (Γ.depth - k).toNat + (k - 1 - j).toNat = (Γ.depth - 1 - j).toNat := by omega
        rw [hidx]
  · simp only [hlt, decide_false, boolVal] at hmb
    rcases matchClauseN_con_miss (by decide) hmb with ⟨_, _, hmb2⟩
    rcases matchClauseN_con_hit rfl hmb2 with ⟨_, _, hret⟩
    cases evalN_var_eq hret rfl
    exact ⟨Γ, rfl, Or.inl rfl, fun _ hok => ⟨hok, fun _ _ _ => rfl⟩⟩

/-- **O-STR-1 (`scope-truncate`, `kernel/context.kc`, ADR-036):**
    `scope-truncate s k` produces a prefix context `Γ'` (`CtxPrefix Γ' Γ`),
    preserves `CtxOk`, keeps every free variable `< k` with identical lookup,
    and by weakening (`TT.weaken_defeq`, `TT.weaken_hastype`) every judgment
    derived in `Γ'` holds in `Γ`. -/
theorem O_STR_1_scope_truncate {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {k : Int} {r : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("k", Val.int k)] fn_scope_truncate.body (Result.val r)) :
    ∃ Γ' : CtxData,
      r = mkScope E Δ Γ' ∧
      CtxPrefix Γ' Γ ∧
      (0 ≤ k → CtxOk Γ → CtxOk Γ' ∧ ∀ j : Int, 0 ≤ j → j < k → Γ'.lookup j = Γ.lookup j) ∧
      (∀ a b, TT.DefEq E Δ Γ' a b → TT.DefEq E Δ Γ a b) ∧
      (∀ e T, TT.HasType E Δ Γ' e T → TT.HasType E Δ Γ e T) := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  rcases evalN_scope_truncate_inv hp hn with ⟨Γ', hr, hpre, hok⟩
  exact ⟨Γ', hr, hpre, hok, fun _ _ hd => TT.weaken_defeq hpre hd, fun _ _ ht => TT.weaken_hastype hpre ht⟩

/-! ### 6. Simultaneous soundness of O-RED-1, O-CONV-1, and O-INF-1 -/

/-- Simultaneous soundness invariant at derivation height `< n` for the four
    mutually recursive core judgments (`whnf-core`, `whnf`, `defeq`, `infer`). -/
private theorem wf_args1 {WFVal : Val → Prop}
    {a : Val} (ha : WFVal a) : ∀ v ∈ [a], WFVal v := fun _ hv => by
  cases hv with | head => exact ha | tail _ h0 => cases h0

private theorem wf_args2 {WFVal : Val → Prop}
    {a b : Val} (ha : WFVal a) (hb : WFVal b) : ∀ v ∈ [a, b], WFVal v := fun _ hv => by
  cases hv with | head => exact ha | tail _ hv1 => cases hv1 with | head => exact hb | tail _ h0 => cases h0

private theorem wf_args3 {WFVal : Val → Prop}
    {a b c : Val} (ha : WFVal a) (hb : WFVal b) (hc : WFVal c) : ∀ v ∈ [a, b, c], WFVal v := fun _ hv => by
  cases hv with
  | head => exact ha
  | tail _ hv1 => cases hv1 with | head => exact hb | tail _ hv2 => cases hv2 with | head => exact hc | tail _ h0 => cases h0

private theorem wf_con0 {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {tag : String} (h1 : tag ≠ "NatLit") (h2 : tag ≠ "StrLit") (h3 : tag ≠ "ByteArrayLit" := by decide) :
    WFVal (Val.con tag []) :=
  hp.wf_con tag [] h1 h2 h3 (fun _ h => by cases h)

private theorem wf_con1 {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {tag : String} (h1 : tag ≠ "NatLit") (h2 : tag ≠ "StrLit") {a : Val} (ha : WFVal a)
    (h3 : tag ≠ "ByteArrayLit" := by decide) :
    WFVal (Val.con tag [a]) :=
  hp.wf_con tag [a] h1 h2 h3 (wf_args1 ha)

private theorem wf_con2 {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {tag : String} (h1 : tag ≠ "NatLit") (h2 : tag ≠ "StrLit") {a b : Val} (ha : WFVal a) (hb : WFVal b)
    (h3 : tag ≠ "ByteArrayLit" := by decide) :
    WFVal (Val.con tag [a, b]) :=
  hp.wf_con tag [a, b] h1 h2 h3 (wf_args2 ha hb)

private theorem wf_con3 {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {tag : String} (h1 : tag ≠ "NatLit") (h2 : tag ≠ "StrLit") {a b c : Val}
    (ha : WFVal a) (hb : WFVal b) (hc : WFVal c) (h3 : tag ≠ "ByteArrayLit" := by decide) :
    WFVal (Val.con tag [a, b, c]) :=
  hp.wf_con tag [a, b, c] h1 h2 h3 (wf_args3 ha hb hc)

private theorem wf_mem0 {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {tag : String} {a : Val} {rest : List Val} (h : WFVal (Val.con tag (a :: rest))) : WFVal a :=
  hp.wf_con_mem h (List.Mem.head _)

private theorem wf_mem1 {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {tag : String} {a b : Val} {rest : List Val} (h : WFVal (Val.con tag (a :: b :: rest))) : WFVal b :=
  hp.wf_con_mem h (List.Mem.tail _ (List.Mem.head _))

private theorem wf_mem2 {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {tag : String} {a b c : Val} {rest : List Val} (h : WFVal (Val.con tag (a :: b :: c :: rest))) : WFVal c :=
  hp.wf_con_mem h (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

private theorem wf_applyArgs {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {f : Val} {args : List Val} (hf : WFVal f) (ha : ∀ a ∈ args, WFVal a) : WFVal (applyArgs f args) := by
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    exact ih (wf_con2 hp (by decide) (by decide) hf (ha a (List.Mem.head _)))
      (fun x hx => ha x (List.Mem.tail _ hx))

private theorem wf_applyArgs_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {f : Val} {args : List Val} (h : WFVal (applyArgs f args)) :
    WFVal f ∧ ∀ a ∈ args, WFVal a := by
  induction args generalizing f with
  | nil => exact ⟨h, fun _ hm => by cases hm⟩
  | cons a rest ih =>
    rcases ih h with ⟨hfa, hrest⟩
    exact ⟨wf_mem0 hp hfa, fun x hx => by
      cases hx with
      | head => exact wf_mem1 hp hfa
      | tail _ hx' => exact hrest x hx'⟩

private theorem wf_encodeValList_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {xs : List Val} (h : WFVal (encodeValList xs)) : ∀ v ∈ xs, WFVal v := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons x rest ih =>
    intro v hv
    cases hv with
    | head => exact wf_mem0 hp h
    | tail _ hv' => exact ih (wf_mem1 hp h) v hv'

private theorem wf_encodeValList {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {xs : List Val} (h : ∀ v ∈ xs, WFVal v) : WFVal (encodeValList xs) := by
  induction xs with
  | nil => exact wf_con0 hp (by decide) (by decide)
  | cons x rest ih =>
    exact wf_con2 hp (by decide) (by decide) (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

private theorem wf_scope_push {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {entry : Val}
    (hs : WFVal (mkScope E Δ Γ)) (he : WFVal entry) :
    WFVal (mkScope E Δ (Γ.push entry)) := by
  have hE : WFVal E := wf_mem0 hp hs
  have hΔ : WFVal Δ := wf_mem1 hp hs
  have hctx : WFVal (Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]) := wf_mem2 hp hs
  have hent : WFVal (encodeValList Γ.entries) := wf_mem1 hp hctx
  exact wf_con3 hp (by decide) (by decide) hE hΔ
    (wf_con2 hp (by decide) (by decide) (hp.wf_int _)
      (wf_con2 hp (by decide) (by decide) he hent))

private theorem wf_takeList {WFVal : Val → Prop} {k : Int} {xs : List Val}
    (h : ∀ v ∈ xs, WFVal v) : ∀ v ∈ takeList k xs, WFVal v := by
  unfold takeList
  split
  · exact h
  · intro v hv; exact h v (List.mem_of_mem_take hv)

private theorem wf_dropList {WFVal : Val → Prop} {k : Int} {xs : List Val}
    (h : ∀ v ∈ xs, WFVal v) : ∀ v ∈ dropList k xs, WFVal v := by
  unfold dropList
  split
  · intro _ hm; cases hm
  · intro v hv; exact h v (List.mem_of_mem_drop hv)

structure CoreSound {p : Prog} (TT : TypeTheory p) (WFVal : Val → Prop) (n : Nat) : Prop where
  whnfCore : ∀ {m : Nat}, m < n → ∀ {E Δ : Val} {Γ : CtxData} {e e' : Val},
      WFVal (mkScope E Δ Γ) → WFVal e →
      EvalN p m [("s", mkScope E Δ Γ), ("e", e)] fn_whnf_core.body (Result.val e') →
      TT.DefEq E Δ Γ e e'
  whnf     : ∀ {m : Nat}, m < n → ∀ {E Δ : Val} {Γ : CtxData} {e e' : Val},
      WFVal (mkScope E Δ Γ) → WFVal e →
      EvalN p m [("s", mkScope E Δ Γ), ("e", e)] fn_whnf.body (Result.val e') →
      TT.DefEq E Δ Γ e e'
  defeq    : ∀ {m : Nat}, m < n → ∀ {E Δ : Val} {Γ : CtxData} {a b : Val},
      WFVal (mkScope E Δ Γ) → WFVal a → WFVal b →
      EvalN p m [("s", mkScope E Δ Γ), ("a", a), ("b", b)] fn_defeq.body
        (Result.val (Val.con "True" [])) →
      TT.DefEq E Δ Γ a b
  infer    : ∀ {m : Nat}, m < n → ∀ {E Δ : Val} {Γ : CtxData} {e T : Val},
      WFVal (mkScope E Δ Γ) → WFVal e →
      EvalN p m [("s", mkScope E Δ Γ), ("e", e)] fn_infer.body (Result.val T) →
      TT.HasType E Δ Γ e T

/-! #### 6a. Reduction soundness (`kernel/reduce.kc`, O-RED-1) -/

private theorem evalN_declEncodeIntList {p : Prog} :
    ∀ {n : Nat} {env : Env} {cs : List Int} {v : Val},
      EvalN p n env (cs.foldr (fun c acc => Expr.con "Cons" [Expr.int c, acc]) (Expr.con "Nil" [])) (Result.val v) →
      v = DeclTT.declEncodeIntList cs
  | _, _, [], _, h => by
      rcases evalN_con_inv h with ⟨_, _, vs, hvs, hr⟩
      rw [evalListN_nil_inv hvs] at hr; injection hr
  | _, _, c :: rest, _, h => by
      rcases evalN_con_inv h with ⟨_, _, vs, hvs, hr⟩
      rcases evalListN_2_inv hvs with ⟨_, _, _, _, v1, v2, rfl, h1, h2⟩
      have h1' := evalN_int_inv h1; injection h1' with h1''; subst h1''
      have h2' := evalN_declEncodeIntList h2; subst h2'
      injection hr

private theorem evalN_structure_like_wf {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} {E name pair : Val}
    (hE : WFVal E) (hname : WFVal name)
    (h : EvalN p n [("env", E), ("name", name)] fn_structure_like_p.body (Result.val (Val.con "Some" [pair]))) :
    WFVal pair := by
  unfold fn_structure_like_p at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, vp, hvp, hmp⟩
  rcases evalN_global_inv hvp with ⟨_, _, pvs, pd, hpvs, hplook, _, hpbody⟩
  rw [hp.l_projectable_p] at hplook; injection hplook with hpd'; subst hpd'
  rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
  cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
  have hwf_vp : WFVal vp := hp.wf_eval hp.l_projectable_p (by simp) (wf_args2 hE hname) hpbody
  cases hmp with
  | conHit _ _ _ _ _ _ _ pvargs _ peq plen hpair =>
    rcases vargs_1 plen with ⟨pr, rfl⟩; subst peq
    rcases evalN_matchE_inv hpair with ⟨_, _, vpr, hvpr, hmpr⟩
    cases evalN_var_eq hvpr rfl
    cases hmpr with
    | conHit _ _ _ _ _ _ _ mkvargs _ mkeq mklen hmk =>
      rcases vargs_2 mklen with ⟨k0, ci0, rfl⟩; subst mkeq
      rcases evalN_matchE_inv hmk with ⟨_, _, vk0, hvk0, hmk0⟩
      cases evalN_var_eq hvk0 rfl
      cases hmk0 with
      | conHit _ _ _ _ _ _ _ ivargs _ ieq ilen hlet =>
        rcases vargs_7 ilen with ⟨_, _, _, _, _, _, _, rfl⟩; subst ieq
        rcases evalN_letE_inv hlet with ⟨_, _, _, _, hif⟩
        rcases evalN_matchE_inv hif with ⟨_, _, _, _, hmif⟩
        cases hmif with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
          rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
        | conMiss _ _ _ _ _ _ _ _ _ hmif2 =>
          cases hmif2 with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hsome =>
            rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs, hsr⟩
            rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩
            cases evalN_var_eq hs1 rfl
            injection hsr with hsr'; injection hsr' with _ hsr''; injection hsr'' with hsr'''; subst hsr'''
            exact wf_mem0 hp hwf_vp
          | conMiss _ _ _ _ _ _ _ _ _ hmif3 => exact absurd hmif3 matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmk02 => exact absurd hmk02 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmpr2 => exact absurd hmpr2 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmp2 =>
    cases hmp2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
      rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hmp3 => exact absurd hmp3 matchClauseN_nil_false

private theorem evalN_whnf_expanded_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {e w : Val}
    (hs : WFVal (mkScope E Δ Γ)) (he : WFVal e)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("e", e)] fn_whnf_expanded.body (Result.val w)) :
    TT.DefEq E Δ Γ e w := by
  unfold fn_whnf_expanded at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m0, hm0, envV, henvV, hletw⟩
  rcases evalN_global_inv henvV with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
  rw [hp.l_scope_env] at hslook; injection hslook with hsd; subst hsd
  rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩; cases evalN_var_eq hs1 rfl
  cases evalN_scope_env_inv hsbody
  rcases evalN_letE_inv hletw with ⟨m1, hm1, w0, hw0, hbody⟩
  rcases evalN_global_inv hw0 with ⟨m2, hm2, gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hp.l_whnf] at hglook; injection hglook with hgd; subst hgd
  rcases evalListN_2_inv hgvs with ⟨_, _, _, _, gs, ge, rfl, hgs, hge⟩
  cases evalN_var_eq hgs rfl; cases evalN_var_eq hge rfl
  have hm1lt : m1 < n := Nat.lt_of_lt_of_le (Nat.lt_trans hm1 hm0) hm
  have hdew0 : TT.DefEq E Δ Γ e w0 := ih.whnf (Nat.lt_trans hm2 hm1lt) hs he hgbody
  have hwf_w0 : WFVal w0 := hp.wf_eval hp.l_whnf (by simp) (wf_args2 hs he) hgbody
  rcases evalN_matchE_inv hbody with ⟨m3, hm3, vw, hvw, hmw⟩
  cases evalN_var_eq hvw rfl
  cases hmw with
  | conHit m4 _ _ _ _ _ _ vargs _ heq hlen hstr =>
    rcases vargs_1 hlen with ⟨cs, rfl⟩; subst heq
    rcases evalN_matchE_inv hstr with ⟨m4', hm4', _, _, hmv32⟩
    cases hmv32 with
    | conHit m4'' _ _ _ _ _ _ _ _ _ _ hstr2 =>
      rcases evalN_matchE_inv hstr2 with ⟨m5, hm5, vx, hvx, hmx⟩
      rcases evalN_global_inv hvx with ⟨m6, hm6, xvs, xd, hxvs, hxlook, hxlen, hxbody⟩
      rcases evalListN_2_inv hxvs with ⟨_, _, _, _, x1, x2, rfl, hx1, hx2⟩
      cases evalN_var_eq hx1 rfl; cases evalN_var_eq hx2 rfl
      cases hmx with
      | conHit m7 _ _ _ _ _ _ xvargs _ xeq xlen hwhnf =>
        rcases vargs_1 xlen with ⟨ex, rfl⟩; subst xeq
        have hlit : TT.DefEq E Δ Γ (Val.con "StrLit" [cs]) ex :=
          hp.strLitExpandSound hxlook hxlen (evalN_to_eval hxbody)
        have hwf_ex : WFVal ex := hp.wf_str_lit_expand hxlook hxlen (wf_mem0 hp hs) hwf_w0 hxbody
        rcases evalN_global_inv hwhnf with ⟨m8, hm8, wvs, wd, hwvs, hwlook, _, hwbody⟩
        rw [hp.l_whnf] at hwlook; injection hwlook with hwd; subst hwd
        rcases evalListN_2_inv hwvs with ⟨_, _, _, _, ws, we, rfl, hws, hwe⟩
        cases evalN_var_eq hws rfl; cases evalN_var_eq hwe rfl
        have hm8lt : m8 < n :=
          Nat.lt_trans hm8 (Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_trans hm4' (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hm1lt))))))
        exact TT.defeq_trans hdew0 (TT.defeq_trans hlit (ih.whnf hm8lt hs hwf_ex hwbody))
      | conMiss _ _ _ _ _ _ _ _ _ hmx2 =>
        cases hmx2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
          cases evalN_var_eq hret rfl; exact hdew0
        | conMiss _ _ _ _ _ _ _ _ _ hmx3 => exact absurd hmx3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmv32' =>
      cases hmv32' with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
        cases evalN_var_eq hret rfl; exact hdew0
      | conMiss _ _ _ _ _ _ _ _ _ hmv32'' => exact absurd hmv32'' matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
    rcases matchClauseN_default_inv hmw2 with ⟨_, _, hret⟩
    cases evalN_var_eq hret rfl; exact hdew0

private theorem encodeValList_inj : ∀ {xs ys : List Val},
    encodeValList xs = encodeValList ys → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [encodeValList] at h
      injection h with _ ha; injection ha with hxy htl; injection htl with htl'
      rw [hxy, encodeValList_inj htl']
  | [], _ :: _, h => by simp [encodeValList] at h
  | _ :: _, [], h => by simp [encodeValList] at h

private theorem applyArgs_inj_rev : ∀ (rxs rys : List Val) (h1 h2 : Val),
    (∀ f a, h1 ≠ Val.con "App" [f, a]) →
    (∀ f a, h2 ≠ Val.con "App" [f, a]) →
    applyArgs h1 rxs.reverse = applyArgs h2 rys.reverse → h1 = h2 ∧ rxs = rys
  | [], [], h1, h2, _, _, heq => ⟨heq, rfl⟩
  | [], y :: rys, h1, _, hn1, _, heq => by
      simp only [List.reverse_cons, applyArgs_append] at heq
      exact absurd heq (hn1 _ _)
  | x :: rxs, [], _, h2, _, hn2, heq => by
      simp only [List.reverse_cons, applyArgs_append] at heq
      exact absurd heq.symm (hn2 _ _)
  | x :: rxs, y :: rys, h1, h2, hn1, hn2, heq => by
      simp only [List.reverse_cons, applyArgs_append] at heq
      dsimp only [applyArgs] at heq
      injection heq with _ ha; injection ha with hf ha'; injection ha' with ha''
      rcases applyArgs_inj_rev rxs rys h1 h2 hn1 hn2 hf with ⟨hh, hr⟩
      exact ⟨hh, by rw [ha'', hr]⟩

private theorem applyArgs_inj {xs ys : List Val} {h1 h2 : Val}
    (hn1 : ∀ f a, h1 ≠ Val.con "App" [f, a])
    (hn2 : ∀ f a, h2 ≠ Val.con "App" [f, a])
    (heq : applyArgs h1 xs = applyArgs h2 ys) : h1 = h2 ∧ xs = ys := by
  have heq' : applyArgs h1 xs.reverse.reverse = applyArgs h2 ys.reverse.reverse := by
    simpa using heq
  rcases applyArgs_inj_rev xs.reverse ys.reverse h1 h2 hn1 hn2 heq' with ⟨hh, hr⟩
  exact ⟨hh, by simpa using congrArg List.reverse hr⟩

private theorem evalN_proj_step_ctor {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {m : Nat} {env : Env} {wvar : String} {E Δ : Val} {Γ : CtxData} {sn i x w r : Val}
    (hwvar : wvar = "w" ∨ wvar = "w0")
    (henv : lookupEnv env "env" = some E)
    (hsn : lookupEnv env "sn" = some sn)
    (hi : lookupEnv env "i" = some i)
    (hwv : lookupEnv env wvar = some w)
    (hxw : TT.DefEq E Δ Γ x w)
    (h : EvalN p m env
      (Expr.matchE (Expr.global "app-head" [Expr.var wvar])
        [Clause.con "Const" ["c", "ls"]
           (Expr.matchE (Expr.global "lookup-kind" [Expr.var "env", Expr.var "c"])
             [Clause.con "Some" ["k"]
                (Expr.matchE (Expr.var "k")
                  [Clause.con "CtorK" ["induct", "cidx", "np", "nf"]
                     (Expr.letE "args" (Expr.global "app-args" [Expr.var wvar])
                       (Expr.matchE
                         (Expr.matchE (Expr.prim "equal" [Expr.var "induct", Expr.var "sn"])
                           [Clause.con "True" []
                              (Expr.matchE (Expr.prim "=" [Expr.global "length" [Expr.var "args"],
                                                            Expr.prim "+" [Expr.var "np", Expr.var "nf"]])
                                [Clause.con "True" [] (Expr.prim "<" [Expr.var "i", Expr.var "nf"]),
                                 Clause.con "False" [] (Expr.con "False" [])]),
                            Clause.con "False" [] (Expr.con "False" [])])
                         [Clause.con "True" []
                            (Expr.con "Some" [Expr.global "nth" [Expr.var "args", Expr.prim "+" [Expr.var "np", Expr.var "i"]]]),
                          Clause.con "False" [] (Expr.con "None" [])])),
                   Clause.default (Expr.con "None" [])]),
              Clause.con "None" [] (Expr.con "None" [])]),
         Clause.default (Expr.con "None" [])])
      (Result.val (Val.con "Some" [r]))) :
    TT.DefEq E Δ Γ (Val.con "Proj" [sn, i, x]) r := by
  rcases evalN_matchE_inv h with ⟨_, _, vh, hvh, hmh⟩
  rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_app_head] at hhlook; injection hhlook with hhd; subst hhd
  rcases evalListN_1_inv hhvs with ⟨_, _, hv1, rfl, hhv1⟩; cases evalN_var_eq hhv1 hwv
  cases hmh with
  | conHit _ _ _ _ _ _ _ vargs _ heq hlen hconst =>
    rcases vargs_2 hlen with ⟨c, ls, rfl⟩; subst heq
    rcases evalN_matchE_inv hconst with ⟨_, _, vk, hvk, hmk⟩
    rcases evalN_global_inv hvk with ⟨_, _, kvs, kd, hkvs, hklook, _, hkbody⟩
    rw [hp.l_lookup_kind] at hklook; injection hklook with hkd; subst hkd
    rcases evalListN_2_inv hkvs with ⟨_, _, _, _, k1, k2, rfl, hk1, hk2⟩
    have hk1_eq : k1 = E := evalN_var_eq hk1 (by simp [lookupEnv, henv])
    subst k1
    cases evalN_var_eq hk2 rfl
    cases hmk with
    | conHit _ _ _ _ _ _ _ kvargs _ keq klen hsome =>
      rcases vargs_1 klen with ⟨k, rfl⟩; subst keq
      rcases evalN_matchE_inv hsome with ⟨_, _, vk', hvk', hmk'⟩
      cases evalN_var_eq hvk' rfl
      cases hmk' with
      | conHit _ _ _ _ _ _ _ cvargs _ ceq clen hctor =>
        rcases vargs_4 clen with ⟨induct, cidx, npv, nfv, rfl⟩; subst ceq
        rcases evalN_letE_inv hctor with ⟨_, _, argsV, hargsV, hif⟩
        rcases evalN_global_inv hargsV with ⟨_, _, avs, ad, havs, halook, _, habody⟩
        rw [hp.l_app_args] at halook; injection halook with had; subst had
        rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩
        have ha1_eq : a1 = w := by
          rcases hwvar with rfl | rfl <;> exact evalN_var_eq ha1 (by simp [lookupEnv, hwv])
        subst ha1_eq
        rcases evalN_app_args_inv hp habody with ⟨hdw, wargs, rfl, hw_eq, hnotapp⟩
        have hhd_eq : Val.con "Const" [c, ls] = hdw := by
          rw [hw_eq] at hhbody; exact evalN_app_head_unique hp hnotapp hhbody
        subst hhd_eq
        rcases evalN_matchE_inv hif with ⟨_, _, vc, hvc, hmc⟩
        cases hmc with
        | conHit _ _ _ _ _ _ _ bvargs _ beq blen hret =>
          rw [vargs_0 blen] at beq; subst beq
          rcases evalN_and_true_inv hvc with ⟨_, _, _, _, heq_ind, hand2⟩
          rcases evalN_equal_true_inv heq_ind with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
          cases evalN_var_eq hu1 rfl
          have hu2_eq : u2 = sn := evalN_var_eq hu2 (by simp [lookupEnv, hsn])
          subst hu2_eq; subst hu_eq
          rcases evalN_and_true_inv hand2 with ⟨_, _, _, _, hleneq, hilt⟩
          rcases evalN_int_eq_true_inv hleneq with ⟨_, _, _, _, l1, l2, hl1, hl2, hl_eq⟩
          rcases evalN_global_inv hl1 with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
          rw [hp.l_length] at hllook; injection hllook with hld; subst hld
          rcases evalListN_1_inv hlvs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
          rcases evalN_length_inv hp hlbody with ⟨wargs', hwl_eq, hlen_val⟩
          cases encodeValList_inj hwl_eq; injection hlen_val with hl1_eq; cases hl1_eq
          rcases evalN_int_add_inv hl2 with ⟨_, _, _, _, np, nf, hnp, hnf, hadd⟩
          cases evalN_var_eq hnp rfl; cases evalN_var_eq hnf rfl
          injection hadd with hl2_eq; cases hl2_eq
          rcases evalN_int_lt_inv hilt with ⟨_, _, _, _, iI, nf', hi1, hnf1, hlt_eq⟩
          have hi1_eq : Val.int iI = i := evalN_var_eq hi1 (by simp [lookupEnv, hi])
          subst hi1_eq
          have hnf1' := evalN_var_eq hnf1 rfl; injection hnf1' with hnf1''; cases hnf1''
          have hi_lt : iI < nf := by
            by_cases hlt : iI < nf
            · exact hlt
            · simp [hlt, boolVal] at hlt_eq
          rcases evalN_con_inv hret with ⟨_, _, svs2, hsvs2, hsr2⟩
          rcases evalListN_1_inv hsvs2 with ⟨_, _, r', rfl, hr'⟩
          injection hsr2 with hsr2'; injection hsr2' with _ hsr2''; injection hsr2'' with hsr2'''; subst hsr2'''
          rcases evalN_global_inv hr' with ⟨_, _, nvs, nd, hnvs, hnlook, _, hnbody⟩
          rw [hp.l_nth] at hnlook; injection hnlook with hnd; subst hnd
          rcases evalListN_2_inv hnvs with ⟨_, _, _, _, n1, n2, rfl, hn1, hn2⟩
          cases evalN_var_eq hn1 rfl
          rcases evalN_int_add_inv hn2 with ⟨_, _, _, _, np', iI', hnp', hi', hadd2⟩
          have hnp'' := evalN_var_eq hnp' rfl; injection hnp'' with hnp'''; cases hnp'''
          have hi'' : Val.int iI' = Val.int iI := evalN_var_eq hi' (by simp [lookupEnv, hi])
          injection hi'' with hi'''; cases hi'''
          subst hadd2
          rcases evalN_nth_inv hp hnbody with ⟨hnpi_ge, hget⟩
          have hstep : TT.Reduces E Δ Γ
              (Val.con "Proj" [induct, Val.int iI, applyArgs (Val.con "Const" [c, ls]) wargs]) r :=
            TT.r_proj (evalN_to_eval hkbody) hl_eq hi_lt hnpi_ge hget
          rw [← hw_eq] at hstep
          exact TT.defeq_trans (TT.c_proj hxw) (TT.defeq_of_reduces hstep)
        | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
          cases hmc2 with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
            rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
          | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmk2 =>
        rcases matchClauseN_default_inv hmk2 with ⟨_, _, hnone⟩
        rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hmk2 =>
      cases hmk2 with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
        rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
      | conMiss _ _ _ _ _ _ _ _ _ hmk3 => exact absurd hmk3 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
    rcases matchClauseN_default_inv hmh2 with ⟨_, _, hnone⟩
    rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr

private theorem evalN_proj_step_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {sn i x r : Val}
    (hs : WFVal (mkScope E Δ Γ)) (hx : WFVal x)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("sn", sn), ("i", i), ("x", x)]
      fn_proj_step.body (Result.val (Val.con "Some" [r]))) :
    TT.DefEq E Δ Γ (Val.con "Proj" [sn, i, x]) r := by
  unfold fn_proj_step at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m0, hm0, envV, henvV, hletw0⟩
  rcases evalN_global_inv henvV with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
  rw [hp.l_scope_env] at hslook; injection hslook with hsd; subst hsd
  rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩; cases evalN_var_eq hs1 rfl
  cases evalN_scope_env_inv hsbody
  rcases evalN_letE_inv hletw0 with ⟨m1, hm1, w0, hw0, hbody⟩
  rcases evalN_global_inv hw0 with ⟨m2, hm2, wvs, wd, hwvs, hwlook, _, hwbody⟩
  rw [hp.l_whnf] at hwlook; injection hwlook with hwd; subst hwd
  rcases evalListN_2_inv hwvs with ⟨_, _, _, _, ws, wx, rfl, hws, hwx⟩
  cases evalN_var_eq hws rfl; cases evalN_var_eq hwx rfl
  have hm1lt : m1 < n := Nat.lt_of_lt_of_le (Nat.lt_trans hm1 hm0) hm
  have hxw0 : TT.DefEq E Δ Γ x w0 := ih.whnf (Nat.lt_trans hm2 hm1lt) hs hx hwbody
  have hwf_w0 : WFVal w0 := hp.wf_eval hp.l_whnf (by simp) (wf_args2 hs hx) hwbody
  rcases evalN_matchE_inv hbody with ⟨m3, hm3, vw0, hvw0, hmw0⟩
  cases evalN_var_eq hvw0 rfl
  cases hmw0 with
  | conHit _ _ _ _ _ _ _ bvargs _ beq blen hba => -- ByteArrayLit bs
    rcases vargs_1 blen with ⟨bs, rfl⟩; subst beq
    rcases evalN_matchE_inv hba with ⟨_, _, vc, hvc, hmc⟩
    cases hmc with
    | conHit _ _ _ _ _ _ _ tvargs _ teq tlen hsome =>
      rw [vargs_0 tlen] at teq; subst teq
      rcases evalN_and_true_inv hvc with ⟨_, _, _, _, heq_sn, hand2⟩
      rcases evalN_equal_true_inv heq_sn with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
      cases evalN_var_eq hu1 rfl
      rcases evalN_con_inv hu2 with ⟨_, _, strvs, hstrvs, hstrr⟩
      rcases evalListN_2_inv hstrvs with ⟨_, _, _, _, anv, csv, rfl, hanv, hcsv⟩
      rcases evalN_con_inv hanv with ⟨_, _, a0vs, ha0vs, ha0r⟩
      rw [evalListN_nil_inv ha0vs] at ha0r; injection ha0r with ha0r'; subst ha0r'
      have hcsv' : csv = DeclTT.declEncodeIntList [66, 121, 116, 101, 65, 114, 114, 97, 121] :=
        evalN_declEncodeIntList hcsv
      subst hcsv'; injection hstrr with hstrr'; subst hstrr'; subst hu_eq
      rcases evalN_and_true_inv hand2 with ⟨_, _, _, _, hi0, hsh⟩
      rcases evalN_int_eq_true_inv hi0 with ⟨_, _, _, _, iv, zv, hiv, hzv, hiz⟩
      cases evalN_var_eq hiv rfl
      have hzv' := evalN_int_inv hzv; injection hzv' with hzv''; injection hzv'' with hzv'''; subst hzv'''
      cases hiz
      rcases evalN_global_inv hsh with ⟨_, _, shvs, shd, hshvs, hshlook, hshlen, hshbody⟩
      rcases evalListN_1_inv hshvs with ⟨_, _, sh1, rfl, hsh1⟩; cases evalN_var_eq hsh1 rfl
      rcases evalN_con_inv hsome with ⟨_, _, svs2, hsvs2, hsr2⟩
      rcases evalListN_1_inv hsvs2 with ⟨_, _, r', rfl, hr'⟩
      injection hsr2 with hsr2'; injection hsr2' with _ hsr2''; injection hsr2'' with hsr2'''; subst hsr2'''
      rcases evalN_global_inv hr' with ⟨_, _, bvs, bd, hbvs, hblook, hblen, hbbody⟩
      rcases evalListN_1_inv hbvs with ⟨_, _, b1, rfl, hb1⟩; cases evalN_var_eq hb1 rfl
      have hstep : TT.DefEq E Δ Γ
          (Val.con "Proj" [DeclTT.declNameByteArray, Val.int 0, Val.con "ByteArrayLit" [bs]]) r :=
        hp.byteArrayProjSound hshlook hshlen (evalN_to_eval hshbody)
          hblook hblen (evalN_to_eval hbbody)
      exact TT.defeq_trans (TT.c_proj hxw0) hstep
    | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
      cases hmc2 with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
        rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
      | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmw02 =>
    cases hmw02 with
    | conHit m4 _ _ _ _ _ _ svargs _ seq slen hstr => -- StrLit cs
      rcases vargs_1 slen with ⟨cs, rfl⟩; subst seq
      rcases evalN_matchE_inv hstr with ⟨m5, hm5, _, _, hmv32⟩
      cases hmv32 with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hv32t =>
        rcases evalN_matchE_inv hv32t with ⟨_, _, vc, hvc, hmc⟩
        cases hmc with
        | conHit _ _ _ _ _ _ _ tvargs _ teq tlen hsome =>
          rw [vargs_0 tlen] at teq; subst teq
          rcases evalN_and_true_inv hvc with ⟨_, _, _, _, heq_sn, hand2⟩
          rcases evalN_equal_true_inv heq_sn with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
          cases evalN_var_eq hu1 rfl
          rcases evalN_con_inv hu2 with ⟨_, _, strvs, hstrvs, hstrr⟩
          rcases evalListN_2_inv hstrvs with ⟨_, _, _, _, anv, csv, rfl, hanv, hcsv⟩
          rcases evalN_con_inv hanv with ⟨_, _, a0vs, ha0vs, ha0r⟩
          rw [evalListN_nil_inv ha0vs] at ha0r; injection ha0r with ha0r'; subst ha0r'
          have hcsv' : csv = DeclTT.declEncodeIntList [83, 116, 114, 105, 110, 103] :=
            evalN_declEncodeIntList hcsv
          subst hcsv'; injection hstrr with hstrr'; subst hstrr'; subst hu_eq
          rcases evalN_and_true_inv hand2 with ⟨_, _, _, _, hi0, hsh⟩
          rcases evalN_int_eq_true_inv hi0 with ⟨_, _, _, _, iv, zv, hiv, hzv, hiz⟩
          cases evalN_var_eq hiv rfl
          have hzv' := evalN_int_inv hzv; injection hzv' with hzv''; injection hzv'' with hzv'''; subst hzv'''
          cases hiz
          rcases evalN_global_inv hsh with ⟨_, _, shvs, shd, hshvs, hshlook, hshlen, hshbody⟩
          rcases evalListN_1_inv hshvs with ⟨_, _, sh1, rfl, hsh1⟩; cases evalN_var_eq hsh1 rfl
          rcases evalN_con_inv hsome with ⟨_, _, svs2, hsvs2, hsr2⟩
          rcases evalListN_1_inv hsvs2 with ⟨_, _, r', rfl, hr'⟩
          injection hsr2 with hsr2'; injection hsr2' with _ hsr2''; injection hsr2'' with hsr2'''; subst hsr2'''
          rcases evalN_con_inv hr' with ⟨_, _, uvs, huvs, hur⟩
          rcases evalListN_1_inv huvs with ⟨_, _, bs, rfl, hbs⟩
          injection hur with hur'; subst hur'
          rcases evalN_global_inv hbs with ⟨_, _, evs, ed, hevs, helook, helen, hebody⟩
          rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩; cases evalN_var_eq he1 rfl
          have hstep : TT.DefEq E Δ Γ
              (Val.con "Proj" [DeclTT.declNameString, Val.int 0, Val.con "StrLit" [cs]])
              (Val.con "ByteArrayLit" [bs]) :=
            hp.str32ProjSound hshlook hshlen (evalN_to_eval hshbody)
              helook helen (evalN_to_eval hebody)
          exact TT.defeq_trans (TT.c_proj hxw0) hstep
        | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
          cases hmc2 with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
            rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
          | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmv32' =>
        cases hmv32' with
        | conHit m6 _ _ _ _ _ _ _ _ _ _ hletw =>
          rcases evalN_letE_inv hletw with ⟨m7, hm7, w, hw, hctor⟩
          have hw0w : TT.DefEq E Δ Γ (Val.con "StrLit" [cs]) w := by
            rcases evalN_matchE_inv hw with ⟨m8, hm8, vx, hvx, hmx⟩
            rcases evalN_global_inv hvx with ⟨_, _, xvs, xd, hxvs, hxlook, hxlen, hxbody⟩
            rcases evalListN_2_inv hxvs with ⟨_, _, _, _, x1, x2, rfl, hx1, hx2⟩
            cases evalN_var_eq hx1 rfl; cases evalN_var_eq hx2 rfl
            cases hmx with
            | conHit m9 _ _ _ _ _ _ xvargs _ xeq xlen hwhnf =>
              rcases vargs_1 xlen with ⟨ex, rfl⟩; subst xeq
              have hlit : TT.DefEq E Δ Γ (Val.con "StrLit" [cs]) ex :=
                hp.strLitExpandSound hxlook hxlen (evalN_to_eval hxbody)
              have hwf_ex : WFVal ex := hp.wf_str_lit_expand hxlook hxlen (wf_mem0 hp hs) hwf_w0 hxbody
              rcases evalN_global_inv hwhnf with ⟨m10, hm10, wvs2, wd2, hwvs2, hwlook2, _, hwbody2⟩
              rw [hp.l_whnf] at hwlook2; injection hwlook2 with hwd2; subst hwd2
              rcases evalListN_2_inv hwvs2 with ⟨_, _, _, _, ws2, we2, rfl, hws2, hwe2⟩
              cases evalN_var_eq hws2 rfl; cases evalN_var_eq hwe2 rfl
              have hm10lt : m10 < n :=
                Nat.lt_trans hm10 (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans hm8 (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5
                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                        (Nat.lt_trans hm3 hm1lt)))))))))
              exact TT.defeq_trans hlit (ih.whnf hm10lt hs hwf_ex hwbody2)
            | conMiss _ _ _ _ _ _ _ _ _ hmx2 =>
              cases hmx2 with
              | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
                cases evalN_var_eq hret rfl; exact TT.defeq_refl
              | conMiss _ _ _ _ _ _ _ _ _ hmx3 => exact absurd hmx3 matchClauseN_nil_false
          exact evalN_proj_step_ctor hp (Or.inl rfl) rfl rfl rfl rfl (TT.defeq_trans hxw0 hw0w) hctor
        | conMiss _ _ _ _ _ _ _ _ _ hmv32'' => exact absurd hmv32'' matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmw03 =>
      rcases matchClauseN_default_inv hmw03 with ⟨_, _, hctor⟩
      exact evalN_proj_step_ctor hp (Or.inr rfl) rfl rfl rfl rfl hxw0 hctor

private theorem evalN_k_major_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {induct np major r : Val}
    (hs : WFVal (mkScope E Δ Γ)) (hmaj : WFVal major)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("induct", induct), ("np", np), ("major", major)]
      fn_k_major.body (Result.val r)) :
    TT.DefEq E Δ Γ major r := by
  unfold fn_k_major at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m1, hm1, mtype, hmtype, h1⟩
  rcases evalN_global_inv hmtype with ⟨m2, hm2, wvs, wd, hwvs, hwlook, _, hwbody⟩
  rw [hp.l_whnf] at hwlook; injection hwlook with hwd; subst hwd
  rcases evalListN_2_inv hwvs with ⟨_, m3, _, hm3, ws, wmt, rfl, hws, hwmt⟩
  cases evalN_var_eq hws rfl
  rcases evalN_global_inv hwmt with ⟨m4, hm4, ivs, id0, hivs, hilook, _, hibody⟩
  rw [hp.l_infer] at hilook; injection hilook with hid0; subst hid0
  rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, im0, rfl, his0, him0⟩
  cases evalN_var_eq his0 rfl; cases evalN_var_eq him0 rfl
  have hm_ty : TT.HasType E Δ Γ major wmt :=
    ih.infer (Nat.lt_of_lt_of_le (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1))) hm) hs hmaj hibody
  have hwf_wmt : WFVal wmt := hp.wf_eval hp.l_infer (by simp) (wf_args2 hs hmaj) hibody
  have hmt_eq : TT.DefEq E Δ Γ wmt mtype :=
    ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm) hs hwf_wmt hwbody
  have hwf_mtype : WFVal mtype := hp.wf_eval hp.l_whnf (by simp) (wf_args2 hs hwf_wmt) hwbody
  rcases evalN_letE_inv h1 with ⟨m5, hm5, argsV, hargsV, h2⟩
  rcases evalN_global_inv hargsV with ⟨_, _, avs, ad, havs, halook, _, habody⟩
  rw [hp.l_app_args] at halook; injection halook with had; subst had
  rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
  rcases evalN_app_args_inv hp habody with ⟨hd_mt, margs, rfl, hmt_app, hnotapp⟩
  rcases evalN_matchE_inv h2 with ⟨m6, hm6, vh, hvh, hmh⟩
  rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_app_head] at hhlook; injection hhlook with hhd; subst hhd
  rcases evalListN_1_inv hhvs with ⟨_, _, hv1, rfl, hhv1⟩; cases evalN_var_eq hhv1 rfl
  cases hmh with
  | conHit m7 _ _ _ _ _ _ vargs _ heq hlen hconst =>
    rcases vargs_2 hlen with ⟨nm, ls', rfl⟩; subst heq
    have hhd_eq : Val.con "Const" [nm, ls'] = hd_mt := by
      rw [hmt_app] at hhbody; exact evalN_app_head_unique hp hnotapp hhbody
    subst hhd_eq
    rcases evalN_matchE_inv hconst with ⟨m8, hm8, vc, hvc, hmc⟩
    cases hmc with
    | conHit m9 _ _ _ _ _ _ bvargs _ beq blen hlk =>
      rw [vargs_0 blen] at beq; subst beq
      rcases evalN_and_true_inv hvc with ⟨_, _, _, _, heq_nm, hnotlt⟩
      rcases evalN_equal_true_inv heq_nm with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
      cases evalN_var_eq hu1 rfl; cases evalN_var_eq hu2 rfl; subst hu_eq
      rcases evalN_global_inv hnotlt with ⟨_, _, nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalListN_1_inv hnvs with ⟨_, _, vn, rfl, hvn⟩
      rcases evalN_int_lt_inv hvn with ⟨_, _, _, _, l1, npI, hl1, hnp1, hvn_eq⟩
      rcases evalN_global_inv hl1 with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [hp.l_length] at hllook; injection hllook with hld; subst hld
      rcases evalListN_1_inv hlvs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
      rcases evalN_length_inv hp hlbody with ⟨margs', hml_eq, hlen_val⟩
      cases encodeValList_inj hml_eq; injection hlen_val with hl1_eq; cases hl1_eq
      have hnp_eq := evalN_var_eq hnp1 rfl
      have hvn_f : vn = Val.con "False" [] := by
        rcases evalN_not_inv hnbody with ⟨_, hc⟩ | ⟨hf, _⟩
        · simp at hc
        · exact hf
      have hnp_le : npI ≤ (margs.length : Int) := by
        rw [hvn_f] at hvn_eq
        by_cases hlt : (margs.length : Int) < npI
        · simp [hlt, boolVal] at hvn_eq
        · omega
      rcases evalN_matchE_inv hlk with ⟨m10, hm10, vk, hvk, hmk⟩
      rcases evalN_global_inv hvk with ⟨_, _, kvs, kd, hkvs, hklook, _, hkbody⟩
      rw [hp.l_lookup_kind] at hklook; injection hklook with hkd; subst hkd
      rcases evalListN_2_inv hkvs with ⟨_, _, _, _, k1, k2, rfl, hk1, hk2⟩
      rcases evalN_global_inv hk1 with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
      rw [hp.l_scope_env] at hslook; injection hslook with hsd; subst hsd
      rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩; cases evalN_var_eq hs1 rfl
      cases evalN_scope_env_inv hsbody; cases evalN_var_eq hk2 rfl
      cases hmk with
      | conHit m11 _ _ _ _ _ _ kvargs _ keq klen hsome =>
        rcases vargs_1 klen with ⟨k, rfl⟩; subst keq
        rcases evalN_matchE_inv hsome with ⟨m12, hm12, vk', hvk', hmk'⟩
        cases evalN_var_eq hvk' rfl
        cases hmk' with
        | conHit m13 _ _ _ _ _ _ ivargs _ ieq ilen hind =>
          rcases vargs_7 ilen with ⟨p0, nidx, all, ctors, isRec, isRefl, lvl, rfl⟩; subst ieq
          rcases evalN_matchE_inv hind with ⟨m14, hm14, vct, hvct, hmct⟩
          cases evalN_var_eq hvct rfl
          cases hmct with
          | conHit m15 _ _ _ _ _ _ cvargs _ ceq clen hcons =>
            rcases vargs_2 clen with ⟨c', rest, rfl⟩; subst ceq
            rcases evalN_matchE_inv hcons with ⟨m16, hm16, veq, hveq, hmeq⟩
            cases hmeq with
            | conHit m17 _ _ _ _ _ _ evargs _ eeq elen hletk =>
              rw [vargs_0 elen] at eeq; subst eeq
              rcases evalN_equal_true_inv hveq with ⟨_, _, _, _, r1, r2, hr1, hr2, hr_eq⟩
              cases evalN_var_eq hr1 rfl
              rcases evalN_con_inv hr2 with ⟨_, _, nvs2, hnvs2, hnr2⟩
              rw [evalListN_nil_inv hnvs2] at hnr2; injection hnr2 with hnr2'; subst hnr2'; subst hr_eq
              rcases evalN_letE_inv hletk with ⟨m18, hm18, kterm, hkterm, hdefeq⟩
              rcases evalN_global_inv hkterm with ⟨_, _, avs2, ad2, havs2, halook2, _, habody2⟩
              rw [hp.l_apply_args] at halook2; injection halook2 with had2; subst had2
              rcases evalListN_2_inv havs2 with ⟨_, _, _, _, a1', a2', rfl, ha1', ha2'⟩
              rcases evalN_con_inv ha1' with ⟨_, _, cvs2, hcvs2, hcr2⟩
              rcases evalListN_2_inv hcvs2 with ⟨_, _, _, _, c1', c2', rfl, hc1', hc2'⟩
              cases evalN_var_eq hc1' rfl; cases evalN_var_eq hc2' rfl
              injection hcr2 with hcr2'; subst hcr2'
              rcases evalN_global_inv ha2' with ⟨_, _, tvs, td, htvs, htlook, _, htbody⟩
              rw [hp.l_take] at htlook; injection htlook with htd; subst htd
              rcases evalListN_2_inv htvs with ⟨_, _, _, _, t1, t2, rfl, ht1, ht2⟩
              have ht1_eq := evalN_var_eq ht1 rfl; rw [← hnp_eq] at ht1_eq; subst ht1_eq
              cases evalN_var_eq ht2 rfl
              have htake := evalN_take_inv hp htbody; subst htake
              have hkterm_eq := evalN_apply_args_inv hp habody2
              rcases evalN_matchE_inv hdefeq with ⟨m19, hm19, vd, hvd, hmd⟩
              cases hmd with
              | conHit m19' _ _ _ _ _ _ dvargs _ deq dlen hret =>
                rw [vargs_0 dlen] at deq; subst deq
                cases evalN_var_eq hret rfl
                rcases evalN_global_inv hvd with ⟨m20, hm20, dvs, dd, hdvs, hdlook, _, hdbody⟩
                rw [hp.l_defeq] at hdlook; injection hdlook with hdd; subst hdd
                rcases evalListN_3_inv hdvs with ⟨_, m21, _, _, hm21, _, ds, dkt, dmt, rfl, hds, hdkt, hdmt⟩
                cases evalN_var_eq hds rfl; cases evalN_var_eq hdmt rfl
                rcases evalN_global_inv hdkt with ⟨m22, hm22, kvs2, kd2, hkvs2, hklook2, _, hkbody2⟩
                rw [hp.l_infer] at hklook2; injection hklook2 with hkd2; subst hkd2
                rcases evalListN_2_inv hkvs2 with ⟨_, _, _, _, ks2, kk2, rfl, hks2, hkk2⟩
                cases evalN_var_eq hks2 rfl; cases evalN_var_eq hkk2 rfl
                have hm19lt : m19' + 1 < n :=
                  Nat.lt_of_lt_of_le
                    (Nat.lt_trans hm19 (Nat.lt_trans hm18 (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans hm16 (Nat.lt_trans (Nat.lt_succ_self _)
                        (Nat.lt_trans hm14 (Nat.lt_trans (Nat.lt_succ_self _)
                          (Nat.lt_trans hm12 (Nat.lt_trans (Nat.lt_succ_self _)
                            (Nat.lt_trans hm10 (Nat.lt_trans (Nat.lt_succ_self _)
                              (Nat.lt_trans hm8 (Nat.lt_trans (Nat.lt_succ_self _)
                                (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm1))))))))))))))) hm
                have hwf_r : WFVal r := by
                  rw [hkterm_eq]
                  have hmt' := hwf_mtype; rw [hmt_app] at hmt'
                  rcases wf_applyArgs_inv hp hmt' with ⟨hwf_hd, hwf_margs⟩
                  have hwf_lk := hp.wf_eval hp.l_lookup_kind (by simp)
                    (wf_args2 (wf_mem0 hp hs) (wf_mem0 hp hwf_hd)) hkbody
                  have hwf_c' : WFVal c' := wf_mem0 hp (hp.wf_con_mem (wf_mem0 hp hwf_lk)
                    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
                  exact wf_applyArgs hp (wf_con2 hp (by decide) (by decide) hwf_c' (wf_mem1 hp hwf_hd))
                    (wf_takeList hwf_margs)
                have hkt_ty : TT.HasType E Δ Γ r dkt :=
                  ih.infer (Nat.lt_trans hm22 (Nat.lt_trans hm21 (Nat.lt_trans hm20 hm19lt))) hs hwf_r hkbody2
                have hwf_dkt : WFVal dkt := hp.wf_eval hp.l_infer (by simp) (wf_args2 hs hwf_r) hkbody2
                have hkt_eq : TT.DefEq E Δ Γ dkt mtype :=
                  ih.defeq (Nat.lt_trans hm20 hm19lt) hs hwf_dkt hwf_mtype hdbody
                exact TT.r_iota_k hm_ty hmt_eq hmt_app (evalN_to_eval hkbody)
                  ⟨npI, hnp_eq.symm, hnp_le, hkterm_eq⟩ hkt_ty hkt_eq
              | conMiss _ _ _ _ _ _ _ _ _ hmd2 =>
                cases hmd2 with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
                  cases evalN_var_eq hret rfl; exact TT.defeq_refl
                | conMiss _ _ _ _ _ _ _ _ _ hmd3 => exact absurd hmd3 matchClauseN_nil_false
            | conMiss _ _ _ _ _ _ _ _ _ hmeq2 =>
              cases hmeq2 with
              | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
                cases evalN_var_eq hret rfl; exact TT.defeq_refl
              | conMiss _ _ _ _ _ _ _ _ _ hmeq3 => exact absurd hmeq3 matchClauseN_nil_false
          | conMiss _ _ _ _ _ _ _ _ _ hmct2 =>
            cases hmct2 with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
              cases evalN_var_eq hret rfl; exact TT.defeq_refl
            | conMiss _ _ _ _ _ _ _ _ _ hmct3 => exact absurd hmct3 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmk2 =>
          rcases matchClauseN_default_inv hmk2 with ⟨_, _, hret⟩
          cases evalN_var_eq hret rfl; exact TT.defeq_refl
      | conMiss _ _ _ _ _ _ _ _ _ hmk2 =>
        cases hmk2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
          cases evalN_var_eq hret rfl; exact TT.defeq_refl
        | conMiss _ _ _ _ _ _ _ _ _ hmk3 => exact absurd hmk3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
      cases hmc2 with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
        cases evalN_var_eq hret rfl; exact TT.defeq_refl
      | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
    rcases matchClauseN_default_inv hmh2 with ⟨_, _, hret⟩
    cases evalN_var_eq hret rfl; exact TT.defeq_refl

private theorem evalN_eta_expand_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} {mtype cinfo induct major r nm ls' : Val} {ps : List Val}
    (hmt_app : mtype = applyArgs (Val.con "Const" [nm, ls']) ps)
    (h : EvalN p n [("ty", mtype), ("cinfo", cinfo), ("sname", induct), ("e", major)]
      fn_eta_expand.body (Result.val r)) :
    ∃ (cname : Val) (nfI : Int) (projs : List Val),
      Eval p [("c", cinfo)] fn_constant_name.body (Result.val cname) ∧
      Eval p [("c", cinfo)] fn_ctor_num_fields.body (Result.val (Val.int nfI)) ∧
      Eval p [("sname", induct), ("i", Val.int 0), ("n", Val.int nfI), ("e", major)]
        fn_proj_list.body (Result.val (encodeValList projs)) ∧
      r = applyArgs (applyArgs (Val.con "Const" [cname, ls']) ps) projs := by
  unfold fn_eta_expand at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, eh, heh, hmeh⟩
  rcases evalN_global_inv heh with ⟨_, _, ehvs, ehd, hehvs, hehlook, _, hehbody⟩
  rw [hp.l_app_head] at hehlook; injection hehlook with hehd; subst hehd
  rcases evalListN_1_inv hehvs with ⟨_, _, eh1, rfl, heh1⟩; cases evalN_var_eq heh1 rfl
  rw [hmt_app] at hehbody
  have hnotapp : ∀ f a, Val.con "Const" [nm, ls'] ≠ Val.con "App" [f, a] := fun _ _ hc => by simp at hc
  have heh_eq := evalN_app_head_unique hp hnotapp hehbody; subst heh_eq
  rcases matchClauseN_con_hit rfl hmeh with ⟨_, _, happ1⟩
  rcases evalN_global_inv happ1 with ⟨_, _, ap1vs, ap1d, hap1vs, hap1look, _, hap1body⟩
  rw [hp.l_apply_args] at hap1look; injection hap1look with hap1d'; subst hap1d'
  rcases evalListN_2_inv hap1vs with ⟨_, _, _, _, ap1_1, ap1_2, rfl, hap1_1, hap1_2⟩
  rcases evalN_global_inv hap1_1 with ⟨_, _, ap2vs, ap2d, hap2vs, hap2look, _, hap2body⟩
  rw [hp.l_apply_args] at hap2look; injection hap2look with hap2d'; subst hap2d'
  rcases evalListN_2_inv hap2vs with ⟨_, _, _, _, ap2_1, ap2_2, rfl, hap2_1, hap2_2⟩
  rcases evalN_con_inv hap2_1 with ⟨_, _, cnvs, hcnvs, hcnr⟩
  rcases evalListN_2_inv hcnvs with ⟨_, _, _, _, cn1, cn2, rfl, hcn1, hcn2⟩
  cases evalN_var_eq hcn2 rfl
  rcases evalN_global_inv hcn1 with ⟨_, _, cnmvs, cnmd, hcnmvs, hcnmlook, _, hcnmbody⟩
  rw [hp.l_constant_name] at hcnmlook; injection hcnmlook with hcnmd'; subst hcnmd'
  rcases evalListN_1_inv hcnmvs with ⟨_, _, cnm1, rfl, hcnm1⟩; cases evalN_var_eq hcnm1 rfl
  injection hcnr with hcnr'; subst hcnr'
  rcases evalN_global_inv hap2_2 with ⟨_, _, aa2vs, aa2d, haa2vs, haa2look, _, haa2body⟩
  rw [hp.l_app_args] at haa2look; injection haa2look with haa2d'; subst haa2d'
  rcases evalListN_1_inv haa2vs with ⟨_, _, aa2_1, rfl, haa2_1⟩; cases evalN_var_eq haa2_1 rfl
  rcases evalN_app_args_inv hp haa2body with ⟨hd2, ps2, rfl, hmt_app2, hnotapp2⟩
  have hps2_eq : ps2 = ps :=
    (applyArgs_inj hnotapp2 hnotapp (by rw [← hmt_app2, hmt_app])).2
  subst hps2_eq
  have hap2_eq := evalN_apply_args_inv hp hap2body; subst hap2_eq
  rcases evalN_global_inv hap1_2 with ⟨_, _, plvs, pld, hplvs, hpllook, _, hplbody⟩
  rw [hp.l_proj_list] at hpllook; injection hpllook with hpld'; subst hpld'
  rcases evalListN_4_inv hplvs with ⟨_, _, _, _, _, _, _, _, pl1, pl2, pl3, pl4, rfl, hpl1, hpl2, hpl3, hpl4⟩
  cases evalN_var_eq hpl1 rfl; cases evalN_var_eq hpl4 rfl
  have hpl2' := evalN_int_inv hpl2; injection hpl2' with hpl2''; subst hpl2''
  rcases evalN_global_inv hpl3 with ⟨_, _, nfvs, nfd, hnfvs, hnflook, _, hnfbody⟩
  rw [hp.l_ctor_num_fields] at hnflook; injection hnflook with hnfd'; subst hnfd'
  rcases evalListN_1_inv hnfvs with ⟨_, _, nf1, rfl, hnf1⟩; cases evalN_var_eq hnf1 rfl
  have hpl3_int : ∃ nfI : Int, pl3 = Val.int nfI := by
    unfold fn_proj_list at hplbody; dsimp only at hplbody
    rcases evalN_matchE_inv hplbody with ⟨_, _, vc', hvc', _⟩
    rcases evalN_int_lt_inv hvc' with ⟨_, _, _, _, _, b', _, hb', _⟩
    exact ⟨b', (evalN_var_eq hb' rfl).symm⟩
  rcases hpl3_int with ⟨nfI, rfl⟩
  rcases evalN_proj_list_inv hp hplbody with ⟨projs, rfl⟩
  have hap1_eq := evalN_apply_args_inv hp hap1body; subst hap1_eq
  exact ⟨cn1, nfI, projs, evalN_to_eval hcnmbody, evalN_to_eval hnfbody, evalN_to_eval hplbody, rfl⟩

private theorem evalN_eta_prop_major_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {induct major em : Val}
    (hs : WFVal (mkScope E Δ Γ)) (hinduct : WFVal induct) (hmaj : WFVal major)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("induct", induct), ("major", major)]
      fn_eta_prop_major.body (Result.val (Val.con "Some" [em]))) :
    TT.DefEq E Δ Γ major em ∧ WFVal em := by
  unfold fn_eta_prop_major at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, _, _, hmc⟩
  cases hmc with
  | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
    rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
  | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
    cases hmc2 with
    | conHit m2 _ _ _ _ _ _ _ _ _ _ hbody =>
      rcases evalN_matchE_inv hbody with ⟨m3, hm3, vsl, hvsl, hmsl⟩
      rcases evalN_global_inv hvsl with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
      rw [hp.l_structure_like_p] at hslook; injection hslook with hsd; subst hsd
      rcases evalListN_2_inv hsvs with ⟨_, _, _, _, s1, s2, rfl, hs1, hs2⟩
      rcases evalN_global_inv hs1 with ⟨_, _, evs, ed, hevs, helook, _, hebody⟩
      rw [hp.l_scope_env] at helook; injection helook with hed; subst hed
      rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩; cases evalN_var_eq he1 rfl
      cases evalN_scope_env_inv hebody; cases evalN_var_eq hs2 rfl
      cases hmsl with
      | conHit m4 _ _ _ _ _ _ pvargs _ peq plen hpair =>
        rcases vargs_1 plen with ⟨pair, rfl⟩; subst peq
        have hwf_pair : WFVal pair := evalN_structure_like_wf hp (wf_mem0 hp hs) hinduct hsbody
        rcases evalN_matchE_inv hpair with ⟨m5, hm5, vp, hvp, hmp⟩
        cases evalN_var_eq hvp rfl
        cases hmp with
        | conHit m6 _ _ _ _ _ _ mkvargs _ mkeq mklen hv32m =>
          rcases vargs_2 mklen with ⟨ind, cinfo, rfl⟩; subst mkeq
          have hwf_cinfo : WFVal cinfo := wf_mem1 hp hwf_pair
          rcases evalN_matchE_inv hv32m with ⟨m6', hm6', vv32, hvv32, hmv32⟩
          rcases evalN_global_inv hvv32 with ⟨_, _, v32vs, v32d, hv32vs, hv32look, _, hv32body⟩
          rw [hp.l_inductive_v32_p] at hv32look; injection hv32look with hv32d'; subst hv32d'
          rcases evalListN_1_inv hv32vs with ⟨_, _, v32_1, rfl, hv32_1⟩; cases evalN_var_eq hv32_1 rfl
          cases hmv32 with
          | conHit m6'' _ _ _ _ _ _ bv32 _ bv32eq bv32len hind =>
            rw [vargs_0 bv32len] at bv32eq; subst bv32eq
            rcases evalN_matchE_inv hind with ⟨m7, hm7, vi, hvi, hmi⟩
            cases evalN_var_eq hvi rfl
            cases hmi with
            | conHit m8 _ _ _ _ _ _ ivargs _ ieq ilen hlet =>
              rcases vargs_7 ilen with ⟨p0v, nidx, all, ctors, isRec, isRefl, lvl, rfl⟩; subst ieq
              rcases evalN_letE_inv hlet with ⟨m9, hm9, mtype, hmtype, hmt_match⟩
              rcases evalN_global_inv hmtype with ⟨m10, hm10, wvs, wd, hwvs, hwlook, _, hwbody⟩
              rw [hp.l_whnf] at hwlook; injection hwlook with hwd; subst hwd
              rcases evalListN_2_inv hwvs with ⟨_, m11, _, hm11, ws, wmt, rfl, hws, hwmt⟩
              cases evalN_var_eq hws rfl
              rcases evalN_global_inv hwmt with ⟨m12, hm12, ivs, id0, hivs, hilook, _, hibody⟩
              rw [hp.l_infer] at hilook; injection hilook with hid0; subst hid0
              rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, im0, rfl, his0, him0⟩
              cases evalN_var_eq his0 rfl; cases evalN_var_eq him0 rfl
              have hm9lt : m9 < n :=
                Nat.lt_of_lt_of_le
                  (Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans hm6' (Nat.lt_trans (Nat.lt_succ_self _)
                        (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
                          (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
                            (Nat.lt_trans (Nat.lt_succ_self _) hm1))))))))))) hm
              have hm_ty : TT.HasType E Δ Γ major wmt :=
                ih.infer (Nat.lt_trans hm12 (Nat.lt_trans hm11 (Nat.lt_trans hm10 hm9lt))) hs hmaj hibody
              have hwf_wmt : WFVal wmt := hp.wf_eval hp.l_infer (by simp) (wf_args2 hs hmaj) hibody
              have hmt_eq : TT.DefEq E Δ Γ wmt mtype :=
                ih.whnf (Nat.lt_trans hm10 hm9lt) hs hwf_wmt hwbody
              have hwf_mtype : WFVal mtype := hp.wf_eval hp.l_whnf (by simp) (wf_args2 hs hwf_wmt) hwbody
              rcases evalN_matchE_inv hmt_match with ⟨_, _, vh, hvh, hmh⟩
              rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
              rw [hp.l_app_head] at hhlook; injection hhlook with hhd; subst hhd
              rcases evalListN_1_inv hhvs with ⟨_, _, hv1, rfl, hhv1⟩; cases evalN_var_eq hhv1 rfl
              cases hmh with
              | conHit _ _ _ _ _ _ _ cvargs _ ceq clen hif =>
                rcases vargs_2 clen with ⟨nm, ls', rfl⟩; subst ceq
                rcases evalN_matchE_inv hif with ⟨_, _, vc, hvc, hmc'⟩
                cases hmc' with
                | conHit _ _ _ _ _ _ _ bvargs _ beq blen hsome =>
                  rw [vargs_0 blen] at beq; subst beq
                  rcases evalN_and_true_inv hvc with ⟨_, _, _, _, heq_nm, hand2⟩
                  rcases evalN_equal_true_inv heq_nm with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
                  cases evalN_var_eq hu1 rfl; cases evalN_var_eq hu2 rfl; subst hu_eq
                  rcases evalN_and_true_inv hand2 with ⟨_, _, _, _, hleneq, _⟩
                  rcases evalN_int_eq_true_inv hleneq with ⟨_, _, _, _, l1, p0, hl1, hp0, hl_eq⟩
                  rcases evalN_global_inv hl1 with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
                  rw [hp.l_length] at hllook; injection hllook with hld; subst hld
                  rcases evalListN_1_inv hlvs with ⟨_, _, lv1, rfl, hlv1⟩
                  rcases evalN_global_inv hlv1 with ⟨_, _, avs, ad, havs, halook, _, habody⟩
                  rw [hp.l_app_args] at halook; injection halook with had; subst had
                  rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
                  rcases evalN_app_args_inv hp habody with ⟨hd_mt, ps, rfl, hmt_app, hnotapp⟩
                  have hhd_eq : Val.con "Const" [nm, ls'] = hd_mt := by
                    rw [hmt_app] at hhbody; exact evalN_app_head_unique hp hnotapp hhbody
                  subst hhd_eq
                  rcases evalN_length_inv hp hlbody with ⟨ps', hps_eq, hlen_val⟩
                  cases encodeValList_inj hps_eq; injection hlen_val with hl1_eq; cases hl1_eq
                  cases evalN_var_eq hp0 rfl
                  rcases evalN_con_inv hsome with ⟨_, _, svs2, hsvs2, hsr2⟩
                  rcases evalListN_1_inv hsvs2 with ⟨_, _, em', rfl, hem'⟩
                  injection hsr2 with hsr2'; injection hsr2' with _ hsr2''; injection hsr2'' with hsr2'''; subst hsr2'''
                  rcases evalN_global_inv hem' with ⟨_, _, exvs, exd, hexvs, hexlook, _, hexbody⟩
                  rw [hp.l_eta_expand] at hexlook; injection hexlook with hexd; subst hexd
                  rcases evalListN_4_inv hexvs with ⟨_, _, _, _, _, _, _, _, ex1, ex2, ex3, ex4, rfl, hex1, hex2, hex3, hex4⟩
                  cases evalN_var_eq hex1 rfl; cases evalN_var_eq hex2 rfl
                  cases evalN_var_eq hex3 rfl; cases evalN_var_eq hex4 rfl
                  have hwf_em : WFVal em := hp.wf_eval hp.l_eta_expand (by simp) (fun v hv => by
                    cases hv with
                    | head => exact hwf_mtype
                    | tail _ hv1 => cases hv1 with
                      | head => exact hwf_cinfo
                      | tail _ hv2 => cases hv2 with
                        | head => exact hinduct
                        | tail _ hv3 => cases hv3 with | head => exact hmaj | tail _ h0 => cases h0) hexbody
                  rcases evalN_eta_expand_inv hp hmt_app hexbody with ⟨cname, nfI, projs, hcnm, hnf, hpl, rfl⟩
                  exact ⟨TT.r_iota_eta (evalN_to_eval hsbody) hm_ty hmt_eq hmt_app hl_eq
                    (Or.inl (evalN_to_eval hv32body)) hcnm hnf hpl, hwf_em⟩
                | conMiss _ _ _ _ _ _ _ _ _ hmc2' =>
                  cases hmc2' with
                  | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                    rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
                  | conMiss _ _ _ _ _ _ _ _ _ hmc3' => exact absurd hmc3' matchClauseN_nil_false
              | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
                rcases matchClauseN_default_inv hmh2 with ⟨_, _, hnone⟩
                rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
            | conMiss _ _ _ _ _ _ _ _ _ hmi2 => exact absurd hmi2 matchClauseN_nil_false
          | conMiss _ _ _ _ _ _ _ _ _ hmv32' =>
            cases hmv32' with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
              rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
            | conMiss _ _ _ _ _ _ _ _ _ hmv32'' => exact absurd hmv32'' matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmp2 => exact absurd hmp2 matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmsl2 =>
        cases hmsl2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
          rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
        | conMiss _ _ _ _ _ _ _ _ _ hmsl3 => exact absurd hmsl3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false

private theorem evalN_eta_major_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {induct major r : Val}
    (hs : WFVal (mkScope E Δ Γ)) (hmaj : WFVal major)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("induct", induct), ("major", major)]
      fn_eta_major.body (Result.val r)) :
    TT.DefEq E Δ Γ major r := by
  unfold fn_eta_major at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, _, _, hmc⟩
  cases hmc with
  | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
    cases evalN_var_eq hret rfl; exact TT.defeq_refl
  | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
    cases hmc2 with
    | conHit m2 _ _ _ _ _ _ _ _ _ _ hbody =>
      rcases evalN_matchE_inv hbody with ⟨m3, hm3, vsl, hvsl, hmsl⟩
      rcases evalN_global_inv hvsl with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
      rw [hp.l_structure_like_p] at hslook; injection hslook with hsd; subst hsd
      rcases evalListN_2_inv hsvs with ⟨_, _, _, _, s1, s2, rfl, hs1, hs2⟩
      rcases evalN_global_inv hs1 with ⟨_, _, evs, ed, hevs, helook, _, hebody⟩
      rw [hp.l_scope_env] at helook; injection helook with hed; subst hed
      rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩; cases evalN_var_eq he1 rfl
      cases evalN_scope_env_inv hebody; cases evalN_var_eq hs2 rfl
      cases hmsl with
      | conHit m4 _ _ _ _ _ _ pvargs _ peq plen hpair =>
        rcases vargs_1 plen with ⟨pair, rfl⟩; subst peq
        rcases evalN_matchE_inv hpair with ⟨m5, hm5, vp, hvp, hmp⟩
        cases evalN_var_eq hvp rfl
        cases hmp with
        | conHit m6 _ _ _ _ _ _ mkvargs _ mkeq mklen hind =>
          rcases vargs_2 mklen with ⟨ind, cinfo, rfl⟩; subst mkeq
          rcases evalN_matchE_inv hind with ⟨m7, hm7, vi, hvi, hmi⟩
          cases evalN_var_eq hvi rfl
          cases hmi with
          | conHit m8 _ _ _ _ _ _ ivargs _ ieq ilen hlet =>
            rcases vargs_7 ilen with ⟨p0v, nidx, all, ctors, isRec, isRefl, lvl, rfl⟩; subst ieq
            rcases evalN_letE_inv hlet with ⟨m9, hm9, mtype, hmtype, hmt_match⟩
            rcases evalN_global_inv hmtype with ⟨m10, hm10, wvs, wd, hwvs, hwlook, _, hwbody⟩
            rw [hp.l_whnf] at hwlook; injection hwlook with hwd; subst hwd
            rcases evalListN_2_inv hwvs with ⟨_, m11, _, hm11, ws, wmt, rfl, hws, hwmt⟩
            cases evalN_var_eq hws rfl
            rcases evalN_global_inv hwmt with ⟨m12, hm12, ivs, id0, hivs, hilook, _, hibody⟩
            rw [hp.l_infer] at hilook; injection hilook with hid0; subst hid0
            rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, im0, rfl, his0, him0⟩
            cases evalN_var_eq his0 rfl; cases evalN_var_eq him0 rfl
            have hm9lt : m9 < n :=
              Nat.lt_of_lt_of_le
                (Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
                        (Nat.lt_trans (Nat.lt_succ_self _) hm1))))))))) hm
            have hm_ty : TT.HasType E Δ Γ major wmt :=
              ih.infer (Nat.lt_trans hm12 (Nat.lt_trans hm11 (Nat.lt_trans hm10 hm9lt))) hs hmaj hibody
            have hwf_wmt : WFVal wmt := hp.wf_eval hp.l_infer (by simp) (wf_args2 hs hmaj) hibody
            have hmt_eq : TT.DefEq E Δ Γ wmt mtype :=
              ih.whnf (Nat.lt_trans hm10 hm9lt) hs hwf_wmt hwbody
            rcases evalN_matchE_inv hmt_match with ⟨_, _, vh, hvh, hmh⟩
            rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
            rw [hp.l_app_head] at hhlook; injection hhlook with hhd; subst hhd
            rcases evalListN_1_inv hhvs with ⟨_, _, hv1, rfl, hhv1⟩; cases evalN_var_eq hhv1 rfl
            cases hmh with
            | conHit _ _ _ _ _ _ _ cvargs _ ceq clen hif =>
              rcases vargs_2 clen with ⟨nm, ls', rfl⟩; subst ceq
              rcases evalN_matchE_inv hif with ⟨_, _, vc, hvc, hmc'⟩
              cases hmc' with
              | conHit _ _ _ _ _ _ _ bvargs _ beq blen hexp =>
                rw [vargs_0 blen] at beq; subst beq
                rcases evalN_and_true_inv hvc with ⟨_, _, _, _, heq_nm, hand2⟩
                rcases evalN_equal_true_inv heq_nm with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
                cases evalN_var_eq hu1 rfl; cases evalN_var_eq hu2 rfl; subst hu_eq
                rcases evalN_and_true_inv hand2 with ⟨_, _, _, _, hleneq, hv32or⟩
                rcases evalN_int_eq_true_inv hleneq with ⟨_, _, _, _, l1, p0, hl1, hp0, hl_eq⟩
                rcases evalN_global_inv hl1 with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
                rw [hp.l_length] at hllook; injection hllook with hld; subst hld
                rcases evalListN_1_inv hlvs with ⟨_, _, lv1, rfl, hlv1⟩
                rcases evalN_global_inv hlv1 with ⟨_, _, avs, ad, havs, halook, _, habody⟩
                rw [hp.l_app_args] at halook; injection halook with had; subst had
                rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
                rcases evalN_app_args_inv hp habody with ⟨hd_mt, ps, rfl, hmt_app, hnotapp⟩
                have hhd_eq : Val.con "Const" [nm, ls'] = hd_mt := by
                  rw [hmt_app] at hhbody; exact evalN_app_head_unique hp hnotapp hhbody
                subst hhd_eq
                rcases evalN_length_inv hp hlbody with ⟨ps', hps_eq, hlen_val⟩
                cases encodeValList_inj hps_eq; injection hlen_val with hl1_eq; cases hl1_eq
                cases evalN_var_eq hp0 rfl
                have hv32_or_sp :
                    Eval p [("k", Val.con "InductiveK" [Val.int p0, nidx, all, ctors, isRec, isRefl, lvl])]
                      fn_inductive_v32_p.body (Result.val (Val.con "True" [])) ∨
                    Eval p [("s", mkScope E Δ Γ), ("ty", mtype)]
                      fn_struct_prop_p.body (Result.val (Val.con "False" [])) := by
                  rcases evalN_or_true_inv hv32or with ⟨_, _, hv32⟩ | ⟨_, _, _, _, _, hnotsp⟩
                  · rcases evalN_global_inv hv32 with ⟨_, _, v32vs, v32d, hv32vs, hv32look, _, hv32body⟩
                    rw [hp.l_inductive_v32_p] at hv32look; injection hv32look with hv32d'; subst hv32d'
                    rcases evalListN_1_inv hv32vs with ⟨_, _, v32_1, rfl, hv32_1⟩; cases evalN_var_eq hv32_1 rfl
                    exact Or.inl (evalN_to_eval hv32body)
                  · rcases evalN_global_inv hnotsp with ⟨_, _, nvs, nd, hnvs, hnlook, _, hnbody⟩
                    rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
                    rcases evalListN_1_inv hnvs with ⟨_, _, vsp, rfl, hvsp⟩
                    have hvsp_f : vsp = Val.con "False" [] := by
                      rcases evalN_not_inv hnbody with ⟨_, hc⟩ | ⟨hf, _⟩
                      · simp at hc
                      · exact hf
                    subst hvsp_f
                    rcases evalN_global_inv hvsp with ⟨_, _, spvs, spd, hspvs, hsplook, _, hspbody⟩
                    rw [hp.l_struct_prop_p] at hsplook; injection hsplook with hspd; subst hspd
                    rcases evalListN_2_inv hspvs with ⟨_, _, _, _, sp1, sp2, rfl, hsp1, hsp2⟩
                    cases evalN_var_eq hsp1 rfl; cases evalN_var_eq hsp2 rfl
                    exact Or.inr (evalN_to_eval hspbody)
                rcases evalN_global_inv hexp with ⟨_, _, exvs, exd, hexvs, hexlook, _, hexbody⟩
                rw [hp.l_eta_expand] at hexlook; injection hexlook with hexd; subst hexd
                rcases evalListN_4_inv hexvs with ⟨_, _, _, _, _, _, _, _, ex1, ex2, ex3, ex4, rfl, hex1, hex2, hex3, hex4⟩
                cases evalN_var_eq hex1 rfl; cases evalN_var_eq hex2 rfl
                cases evalN_var_eq hex3 rfl; cases evalN_var_eq hex4 rfl
                rcases evalN_eta_expand_inv hp hmt_app hexbody with ⟨cname, nfI, projs, hcnm, hnf, hpl, rfl⟩
                exact TT.r_iota_eta (evalN_to_eval hsbody) hm_ty hmt_eq hmt_app hl_eq
                  hv32_or_sp hcnm hnf hpl
              | conMiss _ _ _ _ _ _ _ _ _ hmc2' =>
                cases hmc2' with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
                  cases evalN_var_eq hret rfl; exact TT.defeq_refl
                | conMiss _ _ _ _ _ _ _ _ _ hmc3' => exact absurd hmc3' matchClauseN_nil_false
            | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
              rcases matchClauseN_default_inv hmh2 with ⟨_, _, hret⟩
              cases evalN_var_eq hret rfl; exact TT.defeq_refl
          | conMiss _ _ _ _ _ _ _ _ _ hmi2 => exact absurd hmi2 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmp2 => exact absurd hmp2 matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmsl2 =>
        cases hmsl2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
          cases evalN_var_eq hret rfl; exact TT.defeq_refl
        | conMiss _ _ _ _ _ _ _ _ _ hmsl3 => exact absurd hmsl3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false

private theorem evalN_delta_info_inv {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} {E Δ : Val} {Γ : CtxData} {e c : Val}
    (h : EvalN p n [("s", mkScope E Δ Γ), ("e", e)] fn_delta_info.body (Result.val (Val.con "Some" [c]))) :
    ∃ name ls args,
      e = applyArgs (Val.con "Const" [name, ls]) args ∧
      Eval p [("env", E), ("name", name)] fn_env_lookup.body (Result.val (Val.con "Some" [c])) ∧
      Eval p [("c", c)] fn_unfolds_p.body (Result.val (Val.con "True" [])) := by
  unfold fn_delta_info at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, vh, hvh, hmh⟩
  rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_app_head] at hhlook; injection hhlook with hhd; subst hhd
  rcases evalListN_1_inv hhvs with ⟨_, _, hv1, rfl, hhv1⟩; cases evalN_var_eq hhv1 rfl
  rcases evalN_app_head_exists hp hhbody with ⟨args, he_eq, _⟩
  cases hmh with
  | conHit _ _ _ _ _ _ _ vargs _ heq hlen hconst =>
    rcases vargs_2 hlen with ⟨nm, ls, rfl⟩; subst heq
    rcases evalN_matchE_inv hconst with ⟨_, _, vl, hvl, hml⟩
    rcases evalN_global_inv hvl with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_env_lookup] at hllook; injection hllook with hld; subst hld
    rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
    rcases evalN_global_inv hl1 with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
    rw [hp.l_scope_env] at hslook; injection hslook with hsd; subst hsd
    rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩; cases evalN_var_eq hs1 rfl
    cases evalN_scope_env_inv hsbody; cases evalN_var_eq hl2 rfl
    cases hml with
    | conHit _ _ _ _ _ _ _ lvargs _ leq llen hsome =>
      rcases vargs_1 llen with ⟨c', rfl⟩; subst leq
      rcases evalN_matchE_inv hsome with ⟨_, _, vu, hvu, hmu⟩
      rcases evalN_global_inv hvu with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
      rw [hp.l_unfolds_p] at hulook; injection hulook with hud; subst hud
      rcases evalListN_1_inv huvs with ⟨_, _, u1, rfl, hu1⟩; cases evalN_var_eq hu1 rfl
      cases hmu with
      | conHit _ _ _ _ _ _ _ uvargs _ ueq ulen hret =>
        rw [vargs_0 ulen] at ueq; subst ueq
        rcases evalN_con_inv hret with ⟨_, _, rvs, hrvs, hrr⟩
        rcases evalListN_1_inv hrvs with ⟨_, _, r1, rfl, hr1⟩; cases evalN_var_eq hr1 rfl
        injection hrr with hrr'; injection hrr' with _ hrr''; injection hrr'' with hrr'''; subst hrr'''
        exact ⟨nm, ls, args, he_eq, evalN_to_eval hlbody, evalN_to_eval hubody⟩
      | conMiss _ _ _ _ _ _ _ _ _ hmu2 =>
        cases hmu2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
          rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
        | conMiss _ _ _ _ _ _ _ _ _ hmu3 => exact absurd hmu3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hml2 =>
      cases hml2 with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
        rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
      | conMiss _ _ _ _ _ _ _ _ _ hml3 => exact absurd hml3 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
    rcases matchClauseN_default_inv hmh2 with ⟨_, _, hnone⟩
    rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr

private theorem evalN_unfold_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} {E Δ : Val} {Γ : CtxData} {c e e' : Val}
    (hdi : EvalN p n [("s", mkScope E Δ Γ), ("e", e)] fn_delta_info.body (Result.val (Val.con "Some" [c])))
    {n2 : Nat} (hu : EvalN p n2 [("c", c), ("e", e)] fn_unfold.body (Result.val e')) :
    TT.DefEq E Δ Γ e e' := by
  rcases evalN_delta_info_inv hp hdi with ⟨nm, ls, args, he_eq, hlookup, hunf⟩
  unfold fn_unfold at hu; dsimp only at hu
  rcases evalN_matchE_inv hu with ⟨_, _, vh, hvh, hmh⟩
  rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_app_head] at hhlook; injection hhlook with hhd; subst hhd
  rcases evalListN_1_inv hhvs with ⟨_, _, hv1, rfl, hhv1⟩; cases evalN_var_eq hhv1 rfl
  rw [he_eq] at hhbody
  have hhd_eq := evalN_app_head_unique hp (fun _ _ hc => by simp at hc) hhbody; subst hhd_eq
  rcases matchClauseN_con_hit rfl hmh with ⟨_, _, hlet⟩
  rcases evalN_letE_inv hlet with ⟨_, _, us, hus, hif⟩
  rcases evalN_global_inv hus with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
  rw [hp.l_constant_uparams] at hulook; injection hulook with hud; subst hud
  rcases evalListN_1_inv huvs with ⟨_, _, u1, rfl, hu1⟩; cases evalN_var_eq hu1 rfl
  rcases evalN_matchE_inv hif with ⟨_, _, vc, hvc, hmc⟩
  cases hmc with
  | conHit _ _ _ _ _ _ _ bvargs _ beq blen happ =>
    rw [vargs_0 blen] at beq; subst beq
    rcases evalN_int_eq_true_inv hvc with ⟨_, _, _, _, l1, l2, hl1, hl2, hlen_eq⟩
    rcases evalN_global_inv hl1 with ⟨_, _, l1vs, l1d, hl1vs, hl1look, _, hl1body⟩
    rw [hp.l_length] at hl1look; injection hl1look with hl1d'; subst hl1d'
    rcases evalListN_1_inv hl1vs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
    rcases evalN_length_inv hp hl1body with ⟨lsL, hls_eq, hl1_val⟩
    injection hl1_val with hl1_eq; cases hl1_eq
    rcases evalN_global_inv hl2 with ⟨_, _, l2vs, l2d, hl2vs, hl2look, _, hl2body⟩
    rw [hp.l_length] at hl2look; injection hl2look with hl2d'; subst hl2d'
    rcases evalListN_1_inv hl2vs with ⟨_, _, lv2, rfl, hlv2⟩; cases evalN_var_eq hlv2 rfl
    rcases evalN_length_inv hp hl2body with ⟨usL, hus_eq, hl2_val⟩
    injection hl2_val with hl2_eq; cases hl2_eq
    have hlen_nat : lsL.length = usL.length := by omega
    rcases evalN_global_inv happ with ⟨_, _, avs, ad, havs, halook, _, habody⟩
    rw [hp.l_apply_args] at halook; injection halook with had; subst had
    rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
    rcases evalN_global_inv ha1 with ⟨_, _, ivs, id0, hivs, hilook, _, hibody⟩
    rw [hp.l_instantiate_levels] at hilook; injection hilook with hid0; subst hid0
    rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
    rcases evalN_global_inv hi1 with ⟨_, _, vvs, vd, hvvs, hvlook, _, hvbody⟩
    rw [hp.l_constant_value] at hvlook; injection hvlook with hvd; subst hvd
    rcases evalListN_1_inv hvvs with ⟨_, _, v1, rfl, hv1⟩; cases evalN_var_eq hv1 rfl
    rcases evalN_global_inv hi2 with ⟨_, _, zvs, zd, hzvs, hzlook, _, hzbody⟩
    rw [hp.l_zip_pairs] at hzlook; injection hzlook with hzd; subst hzd
    rcases evalListN_2_inv hzvs with ⟨_, _, _, _, z1, z2, rfl, hz1, hz2⟩
    cases evalN_var_eq hz1 rfl; cases evalN_var_eq hz2 rfl
    rcases evalN_global_inv ha2 with ⟨_, _, aavs, aad, haavs, haalook, _, haabody⟩
    rw [hp.l_app_args] at haalook; injection haalook with haad; subst haad
    rcases evalListN_1_inv haavs with ⟨_, _, aa1, rfl, haa1⟩; cases evalN_var_eq haa1 rfl
    rcases evalN_app_args_inv hp haabody with ⟨hd2, args2, rfl, he_eq2, hnot2⟩
    have he'_eq := evalN_apply_args_inv hp habody; subst he'_eq
    have hhd2 : hd2 = Val.con "Const" [nm, ls] :=
      (applyArgs_inj hnot2 (fun _ _ hc => by simp at hc) (by rw [← he_eq2, he_eq])).1
    subst hhd2
    have hred : TT.Reduces E Δ Γ (Val.con "Const" [nm, ls]) a1 :=
      TT.r_delta hlookup hunf (evalN_to_eval hubody) (evalN_to_eval hvbody)
        hls_eq hus_eq hlen_nat (evalN_to_eval hzbody) (evalN_to_eval hibody)
    rw [he_eq2]
    exact defeq_applyArgs args2 (TT.defeq_of_reduces hred)
  | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
    cases hmc2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
    | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false

private theorem evalN_iota_step_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {c ls induct rules kflag r : Val}
    {np nidx nmot nmin : Int} {args : List Val}
    (hs : WFVal (mkScope E Δ Γ)) (hc : WFVal c) (hls : WFVal ls)
    (hinduct : WFVal induct) (hrules : WFVal rules) (hargs_wf : ∀ a ∈ args, WFVal a)
    (hlk : Eval p [("env", E), ("name", c)] fn_lookup_kind.body
      (Result.val (Val.con "Some" [Val.con "RecK"
        [induct, Val.int np, Val.int nidx, Val.int nmot, Val.int nmin, rules, kflag]])))
    (h : EvalN p m
      [("s", mkScope E Δ Γ), ("c", c), ("ls", ls), ("args", encodeValList args),
       ("induct", induct), ("np", Val.int np),
       ("mi", Val.int (np + (nmot + (nmin + nidx)))),
       ("pre", Val.int (np + (nmot + nmin))),
       ("rules", rules), ("kflag", kflag)]
      fn_iota_step.body (Result.val (Val.con "Some" [r]))) :
    TT.DefEq E Δ Γ (applyArgs (Val.con "Const" [c, ls]) args) r ∧ WFVal r := by
  unfold fn_iota_step at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vc, hvc, hmc⟩
  cases hmc with
  | conHit m2 _ _ _ _ _ _ bvargs _ beq blen hlet1 =>
    rw [vargs_0 blen] at beq; subst beq
    rcases evalN_int_lt_inv hvc with ⟨_, _, _, _, mi', alen', hmi', halen', hvc_eq⟩
    have hmi'' := evalN_var_eq hmi' rfl; injection hmi'' with hmi'''; cases hmi'''
    rcases evalN_global_inv halen' with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_length] at hllook; injection hllook with hld; subst hld
    rcases evalListN_1_inv hlvs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
    rcases evalN_length_inv hp hlbody with ⟨args', ha_eq, hlen_val⟩
    cases encodeValList_inj ha_eq; injection hlen_val with halen_eq; cases halen_eq
    have hmi_lt : np + (nmot + (nmin + nidx)) < (args.length : Int) := by
      by_cases hlt : np + (nmot + (nmin + nidx)) < (args.length : Int)
      · exact hlt
      · simp [hlt, boolVal] at hvc_eq
    -- m = nth args mi
    rcases evalN_letE_inv hlet1 with ⟨m3, hm3, maj0, hmaj0, hlet2⟩
    rcases evalN_global_inv hmaj0 with ⟨_, _, nvs, nd, hnvs, hnlook, _, hnbody⟩
    rw [hp.l_nth] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalListN_2_inv hnvs with ⟨_, _, _, _, n1, n2, rfl, hn1, hn2⟩
    cases evalN_var_eq hn1 rfl; cases evalN_var_eq hn2 rfl
    rcases evalN_nth_inv hp hnbody with ⟨hmi_ge, hget_m⟩
    -- mk = if kflag then k-major ... else m
    rcases evalN_letE_inv hlet2 with ⟨m4, hm4, mk, hmk, hlet3⟩
    have hwf_maj0 : WFVal maj0 := hargs_wf maj0 (List.mem_of_getElem? hget_m)
    have hm3lt : m3 < n := Nat.lt_of_lt_of_le (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1)) hm
    have hmaj_mk : TT.DefEq E Δ Γ maj0 mk := by
      rcases evalN_matchE_inv hmk with ⟨m4', hm4', vkf, hvkf, hmkf⟩
      cases evalN_var_eq hvkf rfl
      cases hmkf with
      | conHit m4'' _ _ _ _ _ _ _ _ _ _ hkm =>
        rcases evalN_global_inv hkm with ⟨m4''', hm4''', kvs, kd, hkvs, hklook, _, hkbody⟩
        rw [hp.l_k_major] at hklook; injection hklook with hkd; subst hkd
        rcases evalListN_4_inv hkvs with ⟨_, _, _, _, _, _, _, _, k1, k2, k3, k4, rfl, hk1, hk2, hk3, hk4⟩
        cases evalN_var_eq hk1 rfl; cases evalN_var_eq hk2 rfl
        cases evalN_var_eq hk3 rfl; cases evalN_var_eq hk4 rfl
        exact evalN_k_major_sound hp ih
          (Nat.le_of_lt (Nat.lt_trans hm4''' (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4' (Nat.lt_trans hm4 hm3lt)))))
          hs hwf_maj0 hkbody
      | conMiss _ _ _ _ _ _ _ _ _ hmkf2 =>
        cases hmkf2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
          cases evalN_var_eq hret rfl; exact TT.defeq_refl
        | conMiss _ _ _ _ _ _ _ _ _ hmkf3 => exact absurd hmkf3 matchClauseN_nil_false
    have hwf_mk : WFVal mk := by
      rcases evalN_matchE_inv hmk with ⟨_, _, vkf, hvkf, hmkf⟩; cases evalN_var_eq hvkf rfl
      cases hmkf with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hkm =>
        rcases evalN_global_inv hkm with ⟨_, _, kvs, kd, hkvs, hklook, _, hkbody⟩
        rw [hp.l_k_major] at hklook; injection hklook with hkd; subst hkd
        rcases evalListN_4_inv hkvs with ⟨_, _, _, _, _, _, _, _, k1, k2, k3, k4, rfl, hk1, hk2, hk3, hk4⟩
        cases evalN_var_eq hk1 rfl; cases evalN_var_eq hk2 rfl; cases evalN_var_eq hk3 rfl; cases evalN_var_eq hk4 rfl
        exact hp.wf_eval hp.l_k_major (by simp) (fun v hv => by
          cases hv with
          | head => exact hs
          | tail _ hv1 =>
            cases hv1 with
            | head => exact hinduct
            | tail _ hv2 =>
              cases hv2 with
              | head => exact hp.wf_int _
              | tail _ hv3 =>
                cases hv3 with
                | head => exact hwf_maj0
                | tail _ h0 => cases h0) hkbody
      | conMiss _ _ _ _ _ _ _ _ _ hmkf2 =>
        cases hmkf2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hret => cases evalN_var_eq hret rfl; exact hwf_maj0
        | conMiss _ _ _ _ _ _ _ _ _ hmkf3 => exact absurd hmkf3 matchClauseN_nil_false
    -- major = match (if kflag then None else eta-prop-major s induct mk) ...
    rcases evalN_letE_inv hlet3 with ⟨m5, hm5, major, hmajor, hmatch_hd⟩
    have hm5lt : m5 < n := Nat.lt_trans hm5 (Nat.lt_trans hm4 hm3lt)
    have hmk_maj_and_wf : TT.DefEq E Δ Γ mk major ∧ WFVal major := by
      rcases evalN_matchE_inv hmajor with ⟨m5', hm5', vep, hvep, hmep⟩
      cases hmep with
      | conHit _ _ _ _ _ _ _ evargs _ eeq elen hret =>
        rcases vargs_1 elen with ⟨em, rfl⟩; subst eeq
        cases evalN_var_eq hret rfl
        rcases evalN_matchE_inv hvep with ⟨m5'', hm5'', _, _, hmkf2⟩
        cases hmkf2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
          rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
        | conMiss _ _ _ _ _ _ _ _ _ hmkf2' =>
          cases hmkf2' with
          | conHit m5''' _ _ _ _ _ _ _ _ _ _ hepm =>
            rcases evalN_global_inv hepm with ⟨m5'''', hm5'''', epvs, epd, hepvs, heplook, _, hepbody⟩
            rw [hp.l_eta_prop_major] at heplook; injection heplook with hepd'; subst hepd'
            rcases evalListN_3_inv hepvs with ⟨_, _, _, _, _, _, ep1, ep2, ep3, rfl, hep1, hep2, hep3⟩
            cases evalN_var_eq hep1 rfl; cases evalN_var_eq hep2 rfl; cases evalN_var_eq hep3 rfl
            exact evalN_eta_prop_major_sound hp ih
              (Nat.le_of_lt (Nat.lt_trans hm5'''' (Nat.lt_trans (Nat.lt_succ_self _)
                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5'' (Nat.lt_trans hm5' hm5lt))))))
              hs hinduct hwf_mk hepbody
          | conMiss _ _ _ _ _ _ _ _ _ hmkf2'' => exact absurd hmkf2'' matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmep2 =>
        cases hmep2 with
        | conHit m5'' _ _ _ _ _ _ _ _ _ _ hletw =>
          have hm5''lt : m5'' < n :=
            Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5' hm5lt))
          -- w = whnf-expanded s mk
          rcases evalN_letE_inv hletw with ⟨m6, hm6, w, hw, hletm0⟩
          rcases evalN_global_inv hw with ⟨m6', hm6', wvs, wd, hwvs, hwlook, _, hwbody⟩
          rw [hp.l_whnf_expanded] at hwlook; injection hwlook with hwd; subst hwd
          rcases evalListN_2_inv hwvs with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
          cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
          have hmk_w : TT.DefEq E Δ Γ mk w :=
            evalN_whnf_expanded_sound hp ih
              (Nat.le_of_lt (Nat.lt_trans hm6' (Nat.lt_trans hm6 hm5''lt))) hs hwf_mk hwbody
          have hwf_w : WFVal w := hp.wf_eval hp.l_whnf_expanded (by simp) (wf_args2 hs hwf_mk) hwbody
          -- m0 = match w ((NatLit n) ...) (_ w)
          rcases evalN_letE_inv hletm0 with ⟨m7, hm7, m0, hm0, hetam⟩
          have hw_m0 : TT.DefEq E Δ Γ w m0 := by
            rcases evalN_matchE_inv hm0 with ⟨_, _, vw, hvw, hmw⟩
            cases evalN_var_eq hvw rfl
            cases hmw with
            | conHit _ _ _ _ _ _ _ nvargs _ neq nlen hnat =>
              rcases vargs_1 nlen with ⟨nv, rfl⟩; subst neq
              rcases evalN_matchE_inv hnat with ⟨_, _, vx, hvx, hmx⟩
              rcases evalN_global_inv hvx with ⟨_, _, xvs, xd, hxvs, hxlook, hxlen, hxbody⟩
              rcases evalListN_2_inv hxvs with ⟨_, _, _, _, x1, x2, rfl, hx1, hx2⟩
              rcases evalN_global_inv hx1 with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
              rw [hp.l_scope_env] at hslook; injection hslook with hsd; subst hsd
              rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩; cases evalN_var_eq hs1 rfl
              cases evalN_scope_env_inv hsbody; cases evalN_var_eq hx2 rfl
              cases hmx with
              | conHit _ _ _ _ _ _ _ evargs _ eeq elen hret =>
                rcases vargs_1 elen with ⟨ev, rfl⟩; subst eeq
                cases evalN_var_eq hret rfl
                exact hp.natLitExpandSound hxlook hxlen hwf_w (evalN_to_eval hxbody)
              | conMiss _ _ _ _ _ _ _ _ _ hmx2 =>
                cases hmx2 with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
                  cases evalN_var_eq hret rfl; exact TT.defeq_refl
                | conMiss _ _ _ _ _ _ _ _ _ hmx3 => exact absurd hmx3 matchClauseN_nil_false
            | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
              rcases matchClauseN_default_inv hmw2 with ⟨_, _, hret⟩
              cases evalN_var_eq hret rfl; exact TT.defeq_refl
          have hwf_m0 : WFVal m0 := by
            rcases evalN_matchE_inv hm0 with ⟨_, _, vw, hvw, hmw⟩; cases evalN_var_eq hvw rfl
            cases hmw with
            | conHit _ _ _ _ _ _ _ nvargs _ neq nlen hnat =>
              rcases vargs_1 nlen with ⟨nv, rfl⟩; subst neq
              rcases evalN_matchE_inv hnat with ⟨_, _, vx, hvx, hmx⟩
              rcases evalN_global_inv hvx with ⟨_, _, xvs, xd, hxvs, hxlook, hxlen, hxbody⟩
              rcases evalListN_2_inv hxvs with ⟨_, _, _, _, x1, x2, rfl, hx1, hx2⟩
              rcases evalN_global_inv hx1 with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
              rw [hp.l_scope_env] at hslook; injection hslook with hsd; subst hsd
              rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩; cases evalN_var_eq hs1 rfl
              cases evalN_scope_env_inv hsbody; cases evalN_var_eq hx2 rfl
              cases hmx with
              | conHit _ _ _ _ _ _ _ evargs _ eeq elen hret =>
                rcases vargs_1 elen with ⟨ev, rfl⟩; subst eeq
                cases evalN_var_eq hret rfl
                exact hp.wf_nat_lit_expand hxlook hxlen (wf_mem0 hp hs) hwf_w hxbody
              | conMiss _ _ _ _ _ _ _ _ _ hmx2 =>
                cases hmx2 with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hret => cases evalN_var_eq hret rfl; exact hwf_w
                | conMiss _ _ _ _ _ _ _ _ _ hmx3 => exact absurd hmx3 matchClauseN_nil_false
            | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
              rcases matchClauseN_default_inv hmw2 with ⟨_, _, hret⟩
              cases evalN_var_eq hret rfl; exact hwf_w
          rcases evalN_global_inv hetam with ⟨m7', hm7', emvs, emd, hemvs, hemlook, _, hembody⟩
          rw [hp.l_eta_major] at hemlook; injection hemlook with hemd; subst hemd
          rcases evalListN_3_inv hemvs with ⟨_, _, _, _, _, _, em1, em2, em3, rfl, hem1, hem2, hem3⟩
          cases evalN_var_eq hem1 rfl; cases evalN_var_eq hem2 rfl; cases evalN_var_eq hem3 rfl
          have hm0_maj : TT.DefEq E Δ Γ m0 major :=
            evalN_eta_major_sound hp ih
              (Nat.le_of_lt (Nat.lt_trans hm7' (Nat.lt_trans hm7 (Nat.lt_trans hm6 hm5''lt))))
              hs hwf_m0 hembody
          have hwf_maj : WFVal major :=
            hp.wf_eval hp.l_eta_major (by simp) (wf_args3 hs hinduct hwf_m0) hembody
          exact ⟨TT.defeq_trans hmk_w (TT.defeq_trans hw_m0 hm0_maj), hwf_maj⟩
        | conMiss _ _ _ _ _ _ _ _ _ hmep3 => exact absurd hmep3 matchClauseN_nil_false
    rcases hmk_maj_and_wf with ⟨hmk_maj, hwf_major⟩
    have hmaj_eq : TT.DefEq E Δ Γ maj0 major := TT.defeq_trans hmaj_mk hmk_maj
    -- match (app-head major)
    rcases evalN_matchE_inv hmatch_hd with ⟨_, _, vh, hvh, hmh⟩
    rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
    rw [hp.l_app_head] at hhlook; injection hhlook with hhd; subst hhd
    rcases evalListN_1_inv hhvs with ⟨_, _, hv1, rfl, hhv1⟩; cases evalN_var_eq hhv1 rfl
    cases hmh with
    | conHit _ _ _ _ _ _ _ cvargs _ ceq clen hrule =>
      rcases vargs_2 clen with ⟨cn, cls, rfl⟩; subst ceq
      rcases evalN_matchE_inv hrule with ⟨_, _, vr, hvr, hmr⟩
      rcases evalN_global_inv hvr with ⟨_, _, rvs, rd, hrvs, hrlook, _, hrbody⟩
      rw [hp.l_find_rule] at hrlook; injection hrlook with hrd; subst hrd
      rcases evalListN_2_inv hrvs with ⟨_, _, _, _, r1, r2, rfl, hr1, hr2⟩
      cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
      cases hmr with
      | conHit _ _ _ _ _ _ _ rvargs _ req rlen hsome =>
        rcases vargs_1 rlen with ⟨rv, rfl⟩; subst req
        rcases evalN_matchE_inv hsome with ⟨_, _, vr', hvr', hmr'⟩
        cases evalN_var_eq hvr' rfl
        cases hmr' with
        | conHit _ _ _ _ _ _ _ rlvargs _ rleq rllen hlet_ma =>
          rcases vargs_3 rllen with ⟨ctorN, nfv, rhs, rfl⟩; subst rleq
          -- Note: find-rule only returns a rule whose ctor = cn
          have hctor_eq : ctorN = cn := by
            clear hlet_ma hmaj_eq
            have hrules_list : ∀ (k : Nat) (rsV : Val),
                EvalN p k [("cn", cn), ("rules", rsV)] fn_find_rule.body
                  (Result.val (Val.con "Some" [Val.con "Rule" [ctorN, nfv, rhs]])) →
                ctorN = cn := by
              intro k
              induction k using Nat.strongRecOn with
              | ind k ihk =>
                intro rsV hfr
                unfold fn_find_rule at hfr; dsimp only at hfr
                rcases evalN_matchE_inv hfr with ⟨k1, hk1, vrs, hvrs, hmrs⟩
                cases evalN_var_eq hvrs rfl
                cases hmrs with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                  rcases evalN_con_inv hnone with ⟨_, _, _, _, hrc⟩; simp at hrc
                | conMiss _ _ _ _ _ _ _ _ _ hmrs2 =>
                  cases hmrs2 with
                  | conHit k3 _ _ _ _ _ _ cvs _ ceq clen hr0m =>
                    rcases vargs_2 clen with ⟨r0, restV, rfl⟩; subst ceq
                    rcases evalN_matchE_inv hr0m with ⟨k4, hk4, vr0, hvr0, hmr0⟩
                    cases evalN_var_eq hvr0 rfl
                    cases hmr0 with
                    | conHit k5 _ _ _ _ _ _ r0vs _ r0eq r0len hife =>
                      rcases vargs_3 r0len with ⟨c0, nf0, rhs0, rfl⟩; subst r0eq
                      rcases evalN_matchE_inv hife with ⟨k6, hk6, veq, hveq, hmeq⟩
                      cases hmeq with
                      | conHit _ _ _ _ _ _ _ bvargs _ beq blen hsome0 =>
                        rw [vargs_0 blen] at beq; subst beq
                        rcases evalN_equal_true_inv hveq with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
                        cases evalN_var_eq hu1 rfl; cases evalN_var_eq hu2 rfl
                        rcases evalN_con_inv hsome0 with ⟨_, _, svs0, hsvs0, hsr0⟩
                        rcases evalListN_1_inv hsvs0 with ⟨_, _, s0, rfl, hs0⟩
                        cases evalN_var_eq hs0 rfl
                        injection hsr0 with hsr0'; injection hsr0' with _ hsr0''
                        injection hsr0'' with hsr0'''; injection hsr0''' with _ hsr0''''
                        injection hsr0'''' with hc0 _; exact hc0.trans hu_eq
                      | conMiss _ _ _ _ _ _ _ _ _ hmeq2 =>
                        cases hmeq2 with
                        | conHit k7 _ _ _ _ _ _ _ _ _ _ hrec =>
                          rcases evalN_global_inv hrec with ⟨k8, hk8, fvs, fd, hfvs, hflook, _, hfbody⟩
                          rw [hp.l_find_rule] at hflook; injection hflook with hfd; subst hfd
                          rcases evalListN_2_inv hfvs with ⟨_, _, _, _, f1, f2, rfl, hf1, hf2⟩
                          cases evalN_var_eq hf1 rfl; cases evalN_var_eq hf2 rfl
                          exact ihk k8 (Nat.lt_trans hk8 (Nat.lt_trans (Nat.lt_succ_self _)
                            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hk6
                              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hk4
                                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hk1)))))))) restV hfbody
                        | conMiss _ _ _ _ _ _ _ _ _ hmeq3 => exact absurd hmeq3 matchClauseN_nil_false
                    | conMiss _ _ _ _ _ _ _ _ _ hmr02 => exact absurd hmr02 matchClauseN_nil_false
                  | conMiss _ _ _ _ _ _ _ _ _ hmrs3 => exact absurd hmrs3 matchClauseN_nil_false
            exact hrules_list _ rules hrbody
          cases hctor_eq
          rcases evalN_letE_inv hlet_ma with ⟨_, _, margsV, hmargsV, hlet_cnp⟩
          rcases evalN_global_inv hmargsV with ⟨_, _, mavs, mad, hmavs, hmalook, _, hmabody⟩
          rw [hp.l_app_args] at hmalook; injection hmalook with hmad; subst hmad
          rcases evalListN_1_inv hmavs with ⟨_, _, ma1, rfl, hma1⟩; cases evalN_var_eq hma1 rfl
          rcases evalN_app_args_inv hp hmabody with ⟨hd_maj, margs, rfl, hmaj_app, hnot_maj⟩
          have hhd_maj : Val.con "Const" [cn, cls] = hd_maj := by
            rw [hmaj_app] at hhbody; exact evalN_app_head_unique hp hnot_maj hhbody
          subst hhd_maj; rw [hmaj_app] at hmaj_eq
          rcases evalN_letE_inv hlet_cnp with ⟨_, _, cnpV, hcnpV, hif_len⟩
          rcases evalN_global_inv hcnpV with ⟨_, _, cpvs, cpd, hcpvs, hcplook, _, hcpbody⟩
          rw [hp.l_ctor_num_params] at hcplook; injection hcplook with hcpd; subst hcpd
          rcases evalListN_2_inv hcpvs with ⟨_, _, _, _, cp1, cp2, rfl, hcp1, hcp2⟩
          cases evalN_var_eq hcp1 rfl; cases evalN_var_eq hcp2 rfl
          rcases evalN_matchE_inv hif_len with ⟨_, _, vl, hvl, hml⟩
          cases hml with
          | conHit _ _ _ _ _ _ _ lvargs _ leq llen hsome_res =>
            rw [vargs_0 llen] at leq; subst leq
            rcases evalN_int_eq_true_inv hvl with ⟨_, _, _, _, l1, l2, hl1, hl2, hlen_eq⟩
            rcases evalN_global_inv hl1 with ⟨_, _, l1vs, l1d, hl1vs, hl1look, _, hl1body⟩
            rw [hp.l_length] at hl1look; injection hl1look with hl1d'; subst hl1d'
            rcases evalListN_1_inv hl1vs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
            rcases evalN_length_inv hp hl1body with ⟨margs', hma_eq, hl1_val⟩
            cases encodeValList_inj hma_eq; injection hl1_val with hl1_eq; cases hl1_eq
            rcases evalN_int_add_inv hl2 with ⟨_, _, _, _, cnp, nf, hcnp', hnf', hadd⟩
            cases evalN_var_eq hcnp' rfl; cases evalN_var_eq hnf' rfl
            injection hadd with hl2_eq; cases hl2_eq
            -- Unpack Some (apply-args (apply-args (apply-args (instantiate-levels rhs (rec-level-subst s c ls)) (take pre args)) (drop cnp margs)) (drop (+ mi 1) args))
            rcases evalN_con_inv hsome_res with ⟨_, _, svs2, hsvs2, hsr2⟩
            rcases evalListN_1_inv hsvs2 with ⟨_, _, r', rfl, hr'⟩
            injection hsr2 with hsr2'; injection hsr2' with _ hsr2''; injection hsr2'' with hsr2'''; subst hsr2'''
            rcases evalN_global_inv hr' with ⟨_, _, a3vs, a3d, ha3vs, ha3look, _, ha3body⟩
            rw [hp.l_apply_args] at ha3look; injection ha3look with ha3d'; subst ha3d'
            rcases evalListN_2_inv ha3vs with ⟨_, _, _, _, a3_1, a3_2, rfl, ha3_1, ha3_2⟩
            -- a3_2 = drop (+ mi 1) args
            rcases evalN_global_inv ha3_2 with ⟨_, _, d2vs, d2d, hd2vs, hd2look, _, hd2body⟩
            rw [hp.l_drop] at hd2look; injection hd2look with hd2d'; subst hd2d'
            rcases evalListN_2_inv hd2vs with ⟨_, _, _, _, d2_1, d2_2, rfl, hd2_1, hd2_2⟩
            cases evalN_var_eq hd2_2 rfl
            rcases evalN_int_add_inv hd2_1 with ⟨_, _, _, _, mi1, o1, hmi1, ho1, hadd2⟩
            have hmi1' := evalN_var_eq hmi1 rfl; injection hmi1' with hmi1''; cases hmi1''
            have ho1' := evalN_int_inv ho1; injection ho1' with ho1''; injection ho1'' with ho1'''; cases ho1'''
            subst hadd2
            have hd2_eq := evalN_drop_inv hp hd2body; subst hd2_eq
            -- a3_1 = apply-args a2_1 (drop cnp margs)
            rcases evalN_global_inv ha3_1 with ⟨_, _, a2vs, a2d, ha2vs, ha2look, _, ha2body⟩
            rw [hp.l_apply_args] at ha2look; injection ha2look with ha2d'; subst ha2d'
            rcases evalListN_2_inv ha2vs with ⟨_, _, _, _, a2_1, a2_2, rfl, ha2_1, ha2_2⟩
            rcases evalN_global_inv ha2_2 with ⟨_, _, d1vs, d1d, hd1vs, hd1look, _, hd1body⟩
            rw [hp.l_drop] at hd1look; injection hd1look with hd1d'; subst hd1d'
            rcases evalListN_2_inv hd1vs with ⟨_, _, _, _, d1_1, d1_2, rfl, hd1_1, hd1_2⟩
            cases evalN_var_eq hd1_1 rfl; cases evalN_var_eq hd1_2 rfl
            have hd1_eq := evalN_drop_inv hp hd1body; subst hd1_eq
            -- a2_1 = apply-args rhsInst (take pre args)
            rcases evalN_global_inv ha2_1 with ⟨_, _, a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
            rw [hp.l_apply_args] at ha1look; injection ha1look with ha1d'; subst ha1d'
            rcases evalListN_2_inv ha1vs with ⟨_, _, _, _, a1_1, a1_2, rfl, ha1_1, ha1_2⟩
            rcases evalN_global_inv ha1_2 with ⟨_, _, tvs, td, htvs, htlook, _, htbody⟩
            rw [hp.l_take] at htlook; injection htlook with htd; subst htd
            rcases evalListN_2_inv htvs with ⟨_, _, _, _, t1, t2, rfl, ht1, ht2⟩
            cases evalN_var_eq ht1 rfl; cases evalN_var_eq ht2 rfl
            have ht_eq := evalN_take_inv hp htbody; subst ht_eq
            -- a1_1 = instantiate-levels rhs (rec-level-subst s c ls)
            rcases evalN_global_inv ha1_1 with ⟨_, _, ilvs, ild, hilvs, hillook, _, hilbody⟩
            rw [hp.l_instantiate_levels] at hillook; injection hillook with hild'; subst hild'
            rcases evalListN_2_inv hilvs with ⟨_, _, _, _, il1, il2, rfl, hil1, hil2⟩
            cases evalN_var_eq hil1 rfl
            rcases evalN_global_inv hil2 with ⟨_, _, rlsvs, rlsd, hrlsvs, hrlslook, _, hrlsbody⟩
            rw [hp.l_rec_level_subst] at hrlslook; injection hrlslook with hrlsd'; subst hrlsd'
            rcases evalListN_3_inv hrlsvs with ⟨_, _, _, _, _, _, rs1, rs2, rs3, rfl, hrs1, hrs2, hrs3⟩
            cases evalN_var_eq hrs1 rfl; cases evalN_var_eq hrs2 rfl; cases evalN_var_eq hrs3 rfl
            have ha1_eq := evalN_apply_args_inv hp ha1body; subst ha1_eq
            have ha2_eq := evalN_apply_args_inv hp ha2body; subst ha2_eq
            have ha3_eq := evalN_apply_args_inv hp ha3body; subst ha3_eq
            have hwf_maj_args : ∀ a ∈ margs, WFVal a := (wf_applyArgs_inv hp (hmaj_app ▸ hwf_major)).2
            have hwf_cn : WFVal cn := wf_mem0 hp (wf_applyArgs_inv hp (hmaj_app ▸ hwf_major)).1
            have hwf_rule : WFVal (Val.con "Some" [Val.con "Rule" [cn, Val.int nf, rhs]]) :=
              hp.wf_eval hp.l_find_rule (by simp) (wf_args2 hwf_cn hrules) hrbody
            have hwf_rhs : WFVal rhs := wf_mem2 hp (wf_mem0 hp hwf_rule)
            have hwf_rls : WFVal il2 :=
              hp.wf_eval hp.l_rec_level_subst (by simp) (wf_args3 hs hc hls) hrlsbody
            have hwf_rhsInst : WFVal a1_1 :=
              hp.wf_eval hp.l_instantiate_levels (by simp) (wf_args2 hwf_rhs hwf_rls) hilbody
            have hwf_res : WFVal (applyArgs
                (applyArgs (applyArgs a1_1 (takeList (np + (nmot + nmin)) args)) (dropList cnp margs))
                (dropList (np + (nmot + (nmin + nidx)) + 1) args)) :=
              wf_applyArgs hp
                (wf_applyArgs hp
                  (wf_applyArgs hp hwf_rhsInst (wf_takeList hargs_wf))
                  (wf_dropList hwf_maj_args))
                (wf_dropList hargs_wf)
            exact ⟨TT.defeq_of_reduces
              (TT.r_iota hlk hmi_ge hmi_lt hget_m hmaj_eq (evalN_to_eval hrbody)
                (evalN_to_eval hcpbody) hlen_eq (evalN_to_eval hrlsbody) (evalN_to_eval hilbody)), hwf_res⟩
          | conMiss _ _ _ _ _ _ _ _ _ hml2 =>
            cases hml2 with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
              rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
            | conMiss _ _ _ _ _ _ _ _ _ hml3 => exact absurd hml3 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmr2 => exact absurd hmr2 matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmr2 =>
        cases hmr2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
          rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
        | conMiss _ _ _ _ _ _ _ _ _ hmr3 => exact absurd hmr3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
      rcases matchClauseN_default_inv hmh2 with ⟨_, _, hnone⟩
      rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
  | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
    cases hmc2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
      rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false

private theorem evalN_quot_step_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {c ls q r : Val} {pos : Int} {args : List Val}
    (hs : WFVal (mkScope E Δ Γ)) (hargs_wf : ∀ a ∈ args, WFVal a)
    (hlk : Eval p [("env", E), ("name", c)] fn_lookup_kind.body
      (Result.val (Val.con "Some" [Val.con "QuotK" [q]])))
    (hqp : (q = Val.con "QLift" [] ∧ pos = 5) ∨ (q = Val.con "QInd" [] ∧ pos = 4))
    (h : EvalN p m [("s", mkScope E Δ Γ), ("args", encodeValList args), ("pos", Val.int pos)]
      fn_quot_step.body (Result.val (Val.con "Some" [r]))) :
    TT.DefEq E Δ Γ (applyArgs (Val.con "Const" [c, ls]) args) r ∧ WFVal r := by
  unfold fn_quot_step at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vc, hvc, hmc⟩
  cases hmc with
  | conHit m2 _ _ _ _ _ _ bvargs _ beq blen hlet1 =>
    rw [vargs_0 blen] at beq; subst beq
    rcases evalN_int_lt_inv hvc with ⟨_, _, _, _, p', alen', hp', halen', hvc_eq⟩
    have hp'' := evalN_var_eq hp' rfl; injection hp'' with hp'''; cases hp'''
    rcases evalN_global_inv halen' with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_length] at hllook; injection hllook with hld; subst hld
    rcases evalListN_1_inv hlvs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
    rcases evalN_length_inv hp hlbody with ⟨args', ha_eq, hlen_val⟩
    cases encodeValList_inj ha_eq; injection hlen_val with halen_eq; cases halen_eq
    have hpos_lt : pos < (args.length : Int) := by
      by_cases hlt : pos < (args.length : Int)
      · exact hlt
      · simp [hlt, boolVal] at hvc_eq
    rcases evalN_letE_inv hlet1 with ⟨m3, hm3, mk, hmk, hlet2⟩
    rcases evalN_global_inv hmk with ⟨m4, hm4, wvs, wd, hwvs, hwlook, _, hwbody⟩
    rw [hp.l_whnf] at hwlook; injection hwlook with hwd; subst hwd
    rcases evalListN_2_inv hwvs with ⟨_, _, _, _, ws, wm, rfl, hws, hwm⟩
    cases evalN_var_eq hws rfl
    rcases evalN_global_inv hwm with ⟨_, _, nvs, nd, hnvs, hnlook, _, hnbody⟩
    rw [hp.l_nth] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalListN_2_inv hnvs with ⟨_, _, _, _, n1, n2, rfl, hn1, hn2⟩
    cases evalN_var_eq hn1 rfl; cases evalN_var_eq hn2 rfl
    rcases evalN_nth_inv hp hnbody with ⟨_, hget_m⟩
    have hwf_wm : WFVal wm := hargs_wf wm (List.mem_of_getElem? hget_m)
    have hm_mk : TT.DefEq E Δ Γ wm mk :=
      ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1))) hm) hs hwf_wm hwbody
    rcases evalN_letE_inv hlet2 with ⟨_, _, margsV, hmargsV, hmatch_hd⟩
    rcases evalN_global_inv hmargsV with ⟨_, _, avs, ad, havs, halook, _, habody⟩
    rw [hp.l_app_args] at halook; injection halook with had; subst had
    rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
    rcases evalN_app_args_inv hp habody with ⟨hd_mk, margs, rfl, hmk_app, hnot_mk⟩
    rcases evalN_matchE_inv hmatch_hd with ⟨_, _, vh, hvh, hmh⟩
    rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
    rw [hp.l_app_head] at hhlook; injection hhlook with hhd; subst hhd
    rcases evalListN_1_inv hhvs with ⟨_, _, hv1, rfl, hhv1⟩; cases evalN_var_eq hhv1 rfl
    cases hmh with
    | conHit _ _ _ _ _ _ _ cvargs _ ceq clen hlk_qc =>
      rcases vargs_2 clen with ⟨qc, qls, rfl⟩; subst ceq
      have hhd_mk : Val.con "Const" [qc, qls] = hd_mk := by
        rw [hmk_app] at hhbody; exact evalN_app_head_unique hp hnot_mk hhbody
      subst hhd_mk; rw [hmk_app] at hm_mk
      rcases evalN_matchE_inv hlk_qc with ⟨_, _, vk, hvk, hmk'⟩
      rcases evalN_global_inv hvk with ⟨_, _, kvs, kd, hkvs, hklook, _, hkbody⟩
      rw [hp.l_lookup_kind] at hklook; injection hklook with hkd; subst hkd
      rcases evalListN_2_inv hkvs with ⟨_, _, _, _, k1, k2, rfl, hk1, hk2⟩
      rcases evalN_global_inv hk1 with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
      rw [hp.l_scope_env] at hslook; injection hslook with hsd; subst hsd
      rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩; cases evalN_var_eq hs1 rfl
      cases evalN_scope_env_inv hsbody; cases evalN_var_eq hk2 rfl
      cases hmk' with
      | conHit _ _ _ _ _ _ _ kvargs _ keq klen hsome =>
        rcases vargs_1 klen with ⟨k, rfl⟩; subst keq
        rcases evalN_matchE_inv hsome with ⟨_, _, vk', hvk', hmk2⟩
        cases evalN_var_eq hvk' rfl
        cases hmk2 with
        | conHit _ _ _ _ _ _ _ qvargs _ qeq qlen hqk =>
          rcases vargs_1 qlen with ⟨qq, rfl⟩; subst qeq
          rcases evalN_matchE_inv hqk with ⟨_, _, vq, hvq, hmq⟩
          cases evalN_var_eq hvq rfl
          cases hmq with
          | conHit _ _ _ _ _ _ _ qcvargs _ qceq qclen hif3 =>
            rw [vargs_0 qclen] at qceq; subst qceq
            rcases evalN_matchE_inv hif3 with ⟨_, _, v3, hv3, hm3'⟩
            cases hm3' with
            | conHit _ _ _ _ _ _ _ b3vargs _ b3eq b3len hsome_res =>
              rw [vargs_0 b3len] at b3eq; subst b3eq
              rcases evalN_int_eq_true_inv hv3 with ⟨_, _, _, _, l1, l2, hl1, hl2, hlen3⟩
              rcases evalN_global_inv hl1 with ⟨_, _, l1vs, l1d, hl1vs, hl1look, _, hl1body⟩
              rw [hp.l_length] at hl1look; injection hl1look with hl1d'; subst hl1d'
              rcases evalListN_1_inv hl1vs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
              rcases evalN_length_inv hp hl1body with ⟨margs', hma_eq, hl1_val⟩
              cases encodeValList_inj hma_eq; injection hl1_val with hl1_eq; cases hl1_eq
              have hl2' := evalN_int_inv hl2; injection hl2' with hl2''; injection hl2'' with hl2'''; cases hl2'''
              have hmargs3 : margs.length = 3 := by omega
              rcases evalN_con_inv hsome_res with ⟨_, _, svs2, hsvs2, hsr2⟩
              rcases evalListN_1_inv hsvs2 with ⟨_, _, r', rfl, hr'⟩
              injection hsr2 with hsr2'; injection hsr2' with _ hsr2''; injection hsr2'' with hsr2'''; subst hsr2'''
              rcases evalN_global_inv hr' with ⟨_, _, apvs, apd, hapvs, haplook, _, hapbody⟩
              rw [hp.l_apply_args] at haplook; injection haplook with hapd'; subst hapd'
              rcases evalListN_2_inv hapvs with ⟨_, _, _, _, ap1, ap2, rfl, hap1, hap2⟩
              rcases evalN_con_inv hap1 with ⟨_, _, appvs, happvs, happr⟩
              rcases evalListN_2_inv happvs with ⟨_, _, _, _, fv, av, rfl, hfv, hav⟩
              rcases evalN_global_inv hfv with ⟨_, _, fvs, fd, hfvs, hflook, _, hfbody⟩
              rw [hp.l_nth] at hflook; injection hflook with hfd'; subst hfd'
              rcases evalListN_2_inv hfvs with ⟨_, _, _, _, f1, f2, rfl, hf1, hf2⟩
              cases evalN_var_eq hf1 rfl
              have hf2' := evalN_int_inv hf2; injection hf2' with hf2''; subst hf2''
              rcases evalN_nth_inv hp hfbody with ⟨_, hget_f⟩
              rcases evalN_global_inv hav with ⟨_, _, avs2, ad2, havs2, halook2, _, habody2⟩
              rw [hp.l_nth] at halook2; injection halook2 with had2'; subst had2'
              rcases evalListN_2_inv havs2 with ⟨_, _, _, _, a1', a2', rfl, ha1', ha2'⟩
              cases evalN_var_eq ha1' rfl
              have ha2'' := evalN_int_inv ha2'; injection ha2'' with ha2'''; subst ha2'''
              rcases evalN_nth_inv hp habody2 with ⟨_, hget_a⟩
              injection happr with happr'; subst happr'
              rcases evalN_global_inv hap2 with ⟨_, _, dvs, dd, hdvs, hdlook, _, hdbody⟩
              rw [hp.l_drop] at hdlook; injection hdlook with hdd'; subst hdd'
              rcases evalListN_2_inv hdvs with ⟨_, _, _, _, d1, d2, rfl, hd1, hd2⟩
              cases evalN_var_eq hd2 rfl
              rcases evalN_int_add_inv hd1 with ⟨_, _, _, _, p1, o1, hp1, ho1, hadd⟩
              have hp1' := evalN_var_eq hp1 rfl; injection hp1' with hp1''; cases hp1''
              have ho1' := evalN_int_inv ho1; injection ho1' with ho1''; injection ho1'' with ho1'''; cases ho1'''
              subst hadd
              have hd_eq := evalN_drop_inv hp hdbody
              have hpos_nn : ¬ (pos + 1 < 0) := by rcases hqp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
              simp only [dropList, hpos_nn, ite_false] at hd_eq; subst hd_eq
              have hap_eq := evalN_apply_args_inv hp hapbody; subst hap_eq
              have hwf_mk : WFVal (applyArgs (Val.con "Const" [qc, qls]) margs) :=
                hmk_app ▸ hp.wf_eval hp.l_whnf (by simp) (wf_args2 hs hwf_wm) hwbody
              have hwf_f : WFVal fv := hargs_wf fv (List.mem_of_getElem? hget_f)
              have hwf_a : WFVal av := (wf_applyArgs_inv hp hwf_mk).2 av (List.mem_of_getElem? hget_a)
              have hwf_res : WFVal (applyArgs (Val.con "App" [fv, av]) (args.drop (pos + 1).toNat)) :=
                wf_applyArgs hp (wf_con2 hp (by decide) (by decide) hwf_f hwf_a)
                  (fun v hv => hargs_wf v (List.mem_of_mem_drop hv))
              exact ⟨TT.defeq_of_reduces
                (TT.r_quot hlk hqp hpos_lt hget_m hget_f hm_mk (evalN_to_eval hkbody) hmargs3 hget_a), hwf_res⟩
            | conMiss _ _ _ _ _ _ _ _ _ hm3'' =>
              cases hm3'' with
              | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
                rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
              | conMiss _ _ _ _ _ _ _ _ _ hm3''' => exact absurd hm3''' matchClauseN_nil_false
          | conMiss _ _ _ _ _ _ _ _ _ hmq2 =>
            rcases matchClauseN_default_inv hmq2 with ⟨_, _, hnone⟩
            rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
        | conMiss _ _ _ _ _ _ _ _ _ hmk3 =>
          rcases matchClauseN_default_inv hmk3 with ⟨_, _, hnone⟩
          rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
      | conMiss _ _ _ _ _ _ _ _ _ hmk2 =>
        cases hmk2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
          rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
        | conMiss _ _ _ _ _ _ _ _ _ hmk3 => exact absurd hmk3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
      rcases matchClauseN_default_inv hmh2 with ⟨_, _, hnone⟩
      rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
  | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
    cases hmc2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
      rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false

private theorem evalN_const_step_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {e c ls r : Val} {args : List Val}
    (hs : WFVal (mkScope E Δ Γ)) (hc : WFVal c) (hls : WFVal ls) (hargs_wf : ∀ a ∈ args, WFVal a)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("e", e), ("c", c), ("ls", ls), ("args", encodeValList args)]
      fn_const_step.body (Result.val (Val.con "Some" [r]))) :
    TT.DefEq E Δ Γ (applyArgs (Val.con "Const" [c, ls]) args) r ∧ WFVal r := by
  unfold fn_const_step at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vk, hvk, hmk⟩
  rcases evalN_global_inv hvk with ⟨_, _, kvs, kd, hkvs, hklook, _, hkbody⟩
  rw [hp.l_lookup_kind] at hklook; injection hklook with hkd; subst hkd
  rcases evalListN_2_inv hkvs with ⟨_, _, _, _, k1, k2, rfl, hk1, hk2⟩
  rcases evalN_global_inv hk1 with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
  rw [hp.l_scope_env] at hslook; injection hslook with hsd; subst hsd
  rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩; cases evalN_var_eq hs1 rfl
  cases evalN_scope_env_inv hsbody; cases evalN_var_eq hk2 rfl
  cases hmk with
  | conHit m2 _ _ _ _ _ _ kvargs _ keq klen hsome =>
    rcases vargs_1 klen with ⟨k, rfl⟩; subst keq
    rcases evalN_matchE_inv hsome with ⟨m3, hm3, vk', hvk', hmk'⟩
    cases evalN_var_eq hvk' rfl
    cases hmk' with
    | conHit m4 _ _ _ _ _ _ rvargs _ req rlen hiota =>
      rcases vargs_7 rlen with ⟨induct, npv, nidxv, nmotv, nminv, rules, kflag, rfl⟩; subst req
      rcases evalN_global_inv hiota with ⟨m5, hm5, ivs, id0, hivs, hilook, _, hibody⟩
      rw [hp.l_iota_step] at hilook; injection hilook with hid0; subst hid0
      -- Extract the 10 arguments of iota-step
      rcases evalListN_cons_inv hivs with ⟨_, _, i1, r1, rfl, hi1, hr1⟩
      rcases evalListN_cons_inv hr1 with ⟨_, _, i2, r2, rfl, hi2, hr2⟩
      rcases evalListN_cons_inv hr2 with ⟨_, _, i3, r3, rfl, hi3, hr3⟩
      rcases evalListN_7_inv hr3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, i4, i5, i6, i7, i8, i9, i10, rfl, hi4, hi5, hi6, hi7, hi8, hi9, hi10⟩
      cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl; cases evalN_var_eq hi3 rfl
      cases evalN_var_eq hi4 rfl; cases evalN_var_eq hi5 rfl; cases evalN_var_eq hi6 rfl
      cases evalN_var_eq hi9 rfl; cases evalN_var_eq hi10 rfl
      -- i7 = np + (nmot + (nmin + nidx))
      rcases evalN_int_add_inv hi7 with ⟨_, _, _, _, np, s1, hnp, hs1', hi7_eq⟩
      cases evalN_var_eq hnp rfl
      rcases evalN_int_add_inv hs1' with ⟨_, _, _, _, nmot, s2, hnmot, hs2', hs1_eq⟩
      cases evalN_var_eq hnmot rfl
      rcases evalN_int_add_inv hs2' with ⟨_, _, _, _, nmin, nidx, hnmin, hnidx, hs2_eq⟩
      cases evalN_var_eq hnmin rfl; cases evalN_var_eq hnidx rfl
      injection hs2_eq with hs2_eq'; cases hs2_eq'
      injection hs1_eq with hs1_eq'; cases hs1_eq'
      subst hi7_eq
      -- i8 = np + (nmot + nmin)
      rcases evalN_int_add_inv hi8 with ⟨_, _, _, _, np', s3, hnp', hs3', hi8_eq⟩
      have hnp'' := evalN_var_eq hnp' rfl; injection hnp'' with hnp'''; cases hnp'''
      rcases evalN_int_add_inv hs3' with ⟨_, _, _, _, nmot', nmin', hnmot', hnmin', hs3_eq⟩
      have hnmot'' := evalN_var_eq hnmot' rfl; injection hnmot'' with hnmot'''; cases hnmot'''
      have hnmin'' := evalN_var_eq hnmin' rfl; injection hnmin'' with hnmin'''; cases hnmin'''
      injection hs3_eq with hs3_eq'; cases hs3_eq'
      subst hi8_eq
      have hm5lt : m5 ≤ n :=
        Nat.le_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1)))) hm)
      have hwf_lk := hp.wf_eval hp.l_lookup_kind (by simp) (wf_args2 (wf_mem0 hp hs) hc) hkbody
      have hwf_ind : WFVal induct := wf_mem0 hp (wf_mem0 hp hwf_lk)
      have hwf_rules : WFVal rules := hp.wf_con_mem (wf_mem0 hp hwf_lk) (by simp)
      exact evalN_iota_step_sound hp ih hm5lt hs hc hls hwf_ind hwf_rules hargs_wf (evalN_to_eval hkbody) hibody
    | conMiss _ _ _ _ _ _ _ _ _ hmk2 =>
      cases hmk2 with
      | conHit m4 _ _ _ _ _ _ qvargs _ qeq qlen hq =>
        rcases vargs_1 qlen with ⟨q, rfl⟩; subst qeq
        rcases evalN_matchE_inv hq with ⟨m5, hm5, vq, hvq, hmq⟩
        cases evalN_var_eq hvq rfl
        cases hmq with
        | conHit m6 _ _ _ _ _ _ lvargs _ leq llen hql =>
          rw [vargs_0 llen] at leq; subst leq
          rcases evalN_global_inv hql with ⟨m7, hm7, qvs, qd, hqvs, hqlook, _, hqbody⟩
          rw [hp.l_quot_step] at hqlook; injection hqlook with hqd'; subst hqd'
          rcases evalListN_3_inv hqvs with ⟨_, _, _, _, _, _, q1, q2, q3, rfl, hq1, hq2, hq3⟩
          cases evalN_var_eq hq1 rfl; cases evalN_var_eq hq2 rfl
          have hq3' := evalN_int_inv hq3; injection hq3' with hq3''; subst hq3''
          have hm7lt : m7 ≤ n :=
            Nat.le_of_lt (Nat.lt_of_lt_of_le
              (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
                (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1))))))) hm)
          exact evalN_quot_step_sound hp ih hm7lt hs hargs_wf (evalN_to_eval hkbody) (Or.inl ⟨rfl, rfl⟩) hqbody
        | conMiss _ _ _ _ _ _ _ _ _ hmq2 =>
          cases hmq2 with
          | conHit m6 _ _ _ _ _ _ ivargs _ ieq ilen hqi =>
            rw [vargs_0 ilen] at ieq; subst ieq
            rcases evalN_global_inv hqi with ⟨m7, hm7, qvs, qd, hqvs, hqlook, _, hqbody⟩
            rw [hp.l_quot_step] at hqlook; injection hqlook with hqd'; subst hqd'
            rcases evalListN_3_inv hqvs with ⟨_, _, _, _, _, _, q1, q2, q3, rfl, hq1, hq2, hq3⟩
            cases evalN_var_eq hq1 rfl; cases evalN_var_eq hq2 rfl
            have hq3' := evalN_int_inv hq3; injection hq3' with hq3''; subst hq3''
            have hm7lt : m7 ≤ n :=
              Nat.le_of_lt (Nat.lt_of_lt_of_le
                (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1)))))))) hm)
            exact evalN_quot_step_sound hp ih hm7lt hs hargs_wf (evalN_to_eval hkbody) (Or.inr ⟨rfl, rfl⟩) hqbody
          | conMiss _ _ _ _ _ _ _ _ _ hmq3 =>
            rcases matchClauseN_default_inv hmq3 with ⟨_, _, hnone⟩
            rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
      | conMiss _ _ _ _ _ _ _ _ _ hmk3 =>
        rcases matchClauseN_default_inv hmk3 with ⟨_, _, hnone⟩
        rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
  | conMiss _ _ _ _ _ _ _ _ _ hmk2 =>
    cases hmk2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
      rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hmk3 => exact absurd hmk3 matchClauseN_nil_false

private theorem evalN_beta_step_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop}
    (hp : CoreProg p TT WFVal) {E Δ : Val} {Γ : CtxData} :
    ∀ (args : List Val) (ds as : List Val) (body e' : Val) (m : Nat),
      ds.length = as.length →
      (∀ a ∈ as, Eval p [("e", a), ("off", Val.int 0)] fn_bvars_below_p.body (Result.val (Val.con "True" []))) →
      EvalN p m [("body", body), ("args", encodeValList args), ("acc", encodeValList as.reverse)]
        fn_beta_step.body (Result.val e') →
      TT.DefEq E Δ Γ (applyArgs (ds.foldr (fun d b => Val.con "Lam" [d, b]) body) (as ++ args)) e'
  | args, ds, as, body, e', m, hlen, hcl, h => by
      unfold fn_beta_step at h; dsimp only at h
      rcases evalN_matchE_inv h with ⟨_, _, vb, hvb, hmb⟩
      cases evalN_var_eq hvb rfl
      cases hmb with
      | conHit _ _ _ _ _ _ _ lvargs _ leq llen hlam =>
        rcases vargs_2 llen with ⟨d, b, rfl⟩; subst leq
        rcases evalN_matchE_inv hlam with ⟨_, _, va, hva, hma⟩
        cases evalN_var_eq hva rfl
        cases args with
        | nil =>
          rcases matchClauseN_con_miss (by decide) hma with ⟨_, _, hma2⟩
          rcases matchClauseN_con_hit rfl hma2 with ⟨_, _, him⟩
          rcases evalN_global_inv him with ⟨_, _, ivs, id0, hivs, hilook, _, hibody⟩
          rw [hp.l_instantiate_many] at hilook; injection hilook with hid0; subst hid0
          rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
          cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl
          rw [List.append_nil]
          exact TT.defeq_of_reduces (TT.r_beta_many hlen hcl (evalN_to_eval hibody))
        | cons a rest =>
          rcases matchClauseN_con_hit rfl hma with ⟨_, _, hif⟩
          rcases evalN_matchE_inv hif with ⟨_, _, vc, hvc, hmc⟩
          rcases evalN_global_inv hvc with ⟨_, _, cvs, cd, hcvs, hclook, _, hcbody⟩
          rw [hp.l_bvars_below_p] at hclook; injection hclook with hcd; subst hcd
          rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
          cases evalN_var_eq hc1 rfl
          have hc2' := evalN_int_inv hc2; injection hc2' with hc2''; subst hc2''
          cases hmc with
          | conHit _ _ _ _ _ _ _ cvargs _ ceq clen hrec =>
            rw [vargs_0 clen] at ceq; subst ceq
            rcases evalN_global_inv hrec with ⟨_, _, rvs, rd, hrvs, hrlook, _, hrbody⟩
            rw [hp.l_beta_step] at hrlook; injection hrlook with hrd; subst hrd
            rcases evalListN_3_inv hrvs with ⟨_, _, _, _, _, _, r1, r2, r3, rfl, hr1, hr2, hr3⟩
            cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
            rcases evalN_con_inv hr3 with ⟨_, _, avs, havs, har⟩
            rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
            cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl
            injection har with har'; subst har'
            have hlen' : (ds ++ [d]).length = (as ++ [a]).length := by simp [hlen]
            have hcl' : ∀ x ∈ as ++ [a],
                Eval p [("e", x), ("off", Val.int 0)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
              intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hcl x hx
              · exact evalN_to_eval hcbody
            have hrev : Val.con "Cons" [a, encodeValList as.reverse] = encodeValList (as ++ [a]).reverse := by
              simp [encodeValList]
            rw [hrev] at hrbody
            have ih := evalN_beta_step_sound hp (E := E) (Δ := Δ) (Γ := Γ) rest (ds ++ [d]) (as ++ [a]) b e' _ hlen' hcl' hrbody
            simpa [List.foldr_append, List.append_assoc] using ih
          | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
            cases hmc2 with
            | conHit _ _ _ _ _ _ _ cvargs _ ceq clen hfall =>
              rcases evalN_global_inv hfall with ⟨_, _, apvs, apd, hapvs, haplook, _, hapbody⟩
              rw [hp.l_apply_args] at haplook; injection haplook with hapd; subst hapd
              rcases evalListN_2_inv hapvs with ⟨_, _, _, _, ap1, ap2, rfl, hap1, hap2⟩
              cases evalN_var_eq hap2 rfl
              rcases evalN_global_inv hap1 with ⟨_, _, ivs, id0, hivs, hilook, _, hibody⟩
              rw [hp.l_instantiate_many] at hilook; injection hilook with hid0; subst hid0
              rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
              cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl
              have hap_eq := evalN_apply_args_inv hp hapbody; subst hap_eq
              rw [applyArgs_append]
              exact defeq_applyArgs (a :: rest) (TT.defeq_of_reduces (TT.r_beta_many hlen hcl (evalN_to_eval hibody)))
            | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
        rcases matchClauseN_default_inv hmb2 with ⟨_, _, hfall⟩
        rcases evalN_global_inv hfall with ⟨_, _, apvs, apd, hapvs, haplook, _, hapbody⟩
        rw [hp.l_apply_args] at haplook; injection haplook with hapd; subst hapd
        rcases evalListN_2_inv hapvs with ⟨_, _, _, _, ap1, ap2, rfl, hap1, hap2⟩
        cases evalN_var_eq hap2 rfl
        rcases evalN_global_inv hap1 with ⟨_, _, ivs, id0, hivs, hilook, _, hibody⟩
        rw [hp.l_instantiate_many] at hilook; injection hilook with hid0; subst hid0
        rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
        cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl
        have hap_eq := evalN_apply_args_inv hp hapbody; subst hap_eq
        rw [applyArgs_append]
        exact defeq_applyArgs args (TT.defeq_of_reduces (TT.r_beta_many hlen hcl (evalN_to_eval hibody)))

private theorem evalN_head_step_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (hs : WFVal (mkScope E Δ Γ)) (he : WFVal e)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("e", e)] fn_head_step.body (Result.val (Val.con "Some" [e']))) :
    TT.DefEq E Δ Γ e e' := by
  unfold fn_head_step at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m1, hm1, f, hf, hlet2⟩
  rcases evalN_global_inv hf with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_app_head] at hhlook; injection hhlook with hhd; subst hhd
  rcases evalListN_1_inv hhvs with ⟨_, _, h1, rfl, hh1⟩; cases evalN_var_eq hh1 rfl
  rcases evalN_letE_inv hlet2 with ⟨m2, hm2, argsV, hargsV, hmatch⟩
  rcases evalN_global_inv hargsV with ⟨_, _, avs, ad, havs, halook, _, habody⟩
  rw [hp.l_app_args] at halook; injection halook with had; subst had
  rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
  rcases evalN_app_args_inv hp habody with ⟨hd_e, args, rfl, he_eq, hnot_e⟩
  have hf_eq : f = hd_e := by rw [he_eq] at hhbody; exact evalN_app_head_unique hp hnot_e hhbody
  subst hf_eq
  rcases evalN_matchE_inv hmatch with ⟨m3, hm3, vf, hvf, hmf⟩
  cases evalN_var_eq hvf rfl
  cases hmf with
  | conHit _ _ _ _ _ _ _ lvargs _ leq llen hlam => -- Lam d b (R-BETA)
    rcases vargs_2 llen with ⟨d, b, rfl⟩; subst leq
    rcases evalN_matchE_inv hlam with ⟨_, _, va, hva, hma⟩
    cases evalN_var_eq hva rfl
    cases args with
    | nil =>
      rcases matchClauseN_con_miss (by decide) hma with ⟨_, _, hma2⟩
      rcases matchClauseN_con_hit rfl hma2 with ⟨_, _, hnone⟩
      rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
    | cons a rest =>
      rcases matchClauseN_con_hit rfl hma with ⟨_, _, hrest⟩
      rcases evalN_matchE_inv hrest with ⟨_, _, vr, hvr, hmr⟩
      cases evalN_var_eq hvr rfl
      cases rest with
      | nil =>
        rcases matchClauseN_con_hit rfl hmr with ⟨_, _, hsome⟩
        rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs, hsr⟩
        rcases evalListN_1_inv hsvs with ⟨_, _, r', rfl, hr'⟩
        injection hsr with hsr'; injection hsr' with _ hsr''; injection hsr'' with hsr'''; subst hsr'''
        rcases evalN_global_inv hr' with ⟨_, _, ivs, id0, hivs, hilook, _, hibody⟩
        rw [hp.l_instantiate] at hilook; injection hilook with hid0'; subst hid0'
        rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
        cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl
        rw [he_eq]; dsimp only [applyArgs]
        exact TT.defeq_of_reduces (TT.r_beta (evalN_to_eval hibody))
      | cons a2 rest2 =>
        rcases matchClauseN_con_miss (by decide) hmr with ⟨_, _, hmr2⟩
        rcases matchClauseN_default_inv hmr2 with ⟨_, _, hif⟩
        rcases evalN_matchE_inv hif with ⟨_, _, vc, hvc, hmc⟩
        rcases evalN_global_inv hvc with ⟨_, _, cvs, cd, hcvs, hclook, _, hcbody⟩
        rw [hp.l_bvars_below_p] at hclook; injection hclook with hcd; subst hcd
        rcases evalListN_2_inv hcvs with ⟨_, _, _, _, c1, c2, rfl, hc1, hc2⟩
        cases evalN_var_eq hc1 rfl
        have hc2' := evalN_int_inv hc2; injection hc2' with hc2''; subst hc2''
        cases hmc with
        | conHit _ _ _ _ _ _ _ cvargs _ ceq clen hsome =>
          rw [vargs_0 clen] at ceq; subst ceq
          rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs, hsr⟩
          rcases evalListN_1_inv hsvs with ⟨_, _, r', rfl, hr'⟩
          injection hsr with hsr'; injection hsr' with _ hsr''; injection hsr'' with hsr'''; subst hsr'''
          rcases evalN_global_inv hr' with ⟨_, _, bvs, bd, hbvs, hblook, _, hbbody⟩
          rw [hp.l_beta_step] at hblook; injection hblook with hbd; subst hbd
          rcases evalListN_3_inv hbvs with ⟨_, _, _, _, _, _, b1, b2, b3, rfl, hb1, hb2, hb3⟩
          cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl
          rcases evalN_con_inv hb3 with ⟨_, _, avs, havs, har⟩
          rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2', rfl, ha1, ha2'⟩
          cases evalN_var_eq ha1 rfl
          rcases evalN_con_inv ha2' with ⟨_, _, nvs, hnvs, hnr⟩
          rw [evalListN_nil_inv hnvs] at hnr; injection hnr with hnr'; subst hnr'
          injection har with har'; subst har'
          have hcl1 : ∀ x ∈ [a],
              Eval p [("e", x), ("off", Val.int 0)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
            intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact evalN_to_eval hcbody
          have hres := evalN_beta_step_sound hp (E := E) (Δ := Δ) (Γ := Γ) (a2 :: rest2) [d] [a] b e' _ rfl hcl1 hbbody
          rw [he_eq]; simpa using hres
        | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
          cases hmc2 with
          | conHit _ _ _ _ _ _ _ cvargs _ ceq clen hsome =>
            rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs, hsr⟩
            rcases evalListN_1_inv hsvs with ⟨_, _, r', rfl, hr'⟩
            injection hsr with hsr'; injection hsr' with _ hsr''; injection hsr'' with hsr'''; subst hsr'''
            rcases evalN_global_inv hr' with ⟨_, _, apvs, apd, hapvs, haplook, _, hapbody⟩
            rw [hp.l_apply_args] at haplook; injection haplook with hapd'; subst hapd'
            rcases evalListN_2_inv hapvs with ⟨_, _, _, _, ap1, ap2, rfl, hap1, hap2⟩
            cases evalN_var_eq hap2 rfl
            rcases evalN_global_inv hap1 with ⟨_, _, ivs, id0, hivs, hilook, _, hibody⟩
            rw [hp.l_instantiate] at hilook; injection hilook with hid0'; subst hid0'
            rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
            cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl
            have hap_eq := evalN_apply_args_inv hp hapbody; subst hap_eq
            rw [he_eq]; dsimp only [applyArgs]
            exact defeq_applyArgs (a2 :: rest2) (TT.defeq_of_reduces (TT.r_beta (evalN_to_eval hibody)))
          | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmf2 =>
    cases hmf2 with
    | conHit _ _ _ _ _ _ _ lvargs _ leq llen hlet => -- Let t v b (R-ZETA)
      rcases vargs_3 llen with ⟨t, v, b, rfl⟩; subst leq
      rcases evalN_con_inv hlet with ⟨_, _, svs, hsvs, hsr⟩
      rcases evalListN_1_inv hsvs with ⟨_, _, r', rfl, hr'⟩
      injection hsr with hsr'; injection hsr' with _ hsr''; injection hsr'' with hsr'''; subst hsr'''
      rcases evalN_global_inv hr' with ⟨_, _, apvs, apd, hapvs, haplook, _, hapbody⟩
      rw [hp.l_apply_args] at haplook; injection haplook with hapd'; subst hapd'
      rcases evalListN_2_inv hapvs with ⟨_, _, _, _, ap1, ap2, rfl, hap1, hap2⟩
      cases evalN_var_eq hap2 rfl
      rcases evalN_global_inv hap1 with ⟨_, _, ivs, id0, hivs, hilook, _, hibody⟩
      rw [hp.l_instantiate] at hilook; injection hilook with hid0'; subst hid0'
      rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
      cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl
      have hap_eq := evalN_apply_args_inv hp hapbody; subst hap_eq
      rw [he_eq]
      exact defeq_applyArgs args (TT.defeq_of_reduces (TT.r_zeta (evalN_to_eval hibody)))
    | conMiss _ _ _ _ _ _ _ _ _ hmf3 =>
      cases hmf3 with
      | conHit _ _ _ _ _ _ _ fvargs _ feq flen hfvar => -- FVar k (R-ZETA-FVAR)
        rcases vargs_1 flen with ⟨kv, rfl⟩; subst feq
        rcases evalN_matchE_inv hfvar with ⟨_, _, vl, hvl, hml⟩
        rcases evalN_global_inv hvl with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
        rw [hp.l_scope_local] at hllook; injection hllook with hld'; subst hld'
        rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
        cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl
        -- Extract kv = Val.int kI from scope-local
        have hkv_int : ∃ kI : Int, kv = Val.int kI := by
          unfold fn_scope_local at hlbody; dsimp only at hlbody
          rcases evalN_matchE_inv hlbody with ⟨_, _, vs', hvs', hms'⟩
          cases evalN_var_eq hvs' rfl
          rcases matchClauseN_con_hit rfl hms' with ⟨_, _, hb1⟩
          rcases evalN_matchE_inv hb1 with ⟨_, _, vc', hvc', hmc'⟩
          cases evalN_var_eq hvc' rfl
          rcases matchClauseN_con_hit rfl hmc' with ⟨_, _, hb2⟩
          rcases evalN_matchE_inv hb2 with ⟨_, _, vb', hvb', _⟩
          rcases evalN_matchE_inv hvb' with ⟨_, _, vn', hvn', _⟩
          rcases evalN_global_inv hvn' with ⟨_, _, nvs', nd', hnvs', hnlook', _, _⟩
          rw [hp.l_not] at hnlook'; injection hnlook' with hnd'; subst hnd'
          rcases evalListN_1_inv hnvs' with ⟨_, _, vlt', rfl, hvlt'⟩
          rcases evalN_int_lt_inv hvlt' with ⟨_, _, _, _, a', _, ha', _, _⟩
          exact ⟨a', (evalN_var_eq ha' rfl).symm⟩
        rcases hkv_int with ⟨kI, rfl⟩
        rcases evalN_scope_local_inv hp hlbody with ⟨_, _, hlook_k⟩
        cases hml with
        | conHit _ _ _ _ _ _ _ dvargs _ deq dlen hsome =>
          rcases vargs_2 dlen with ⟨t, v, rfl⟩; subst deq
          rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs, hsr⟩
          rcases evalListN_1_inv hsvs with ⟨_, _, r', rfl, hr'⟩
          injection hsr with hsr'; injection hsr' with _ hsr''; injection hsr'' with hsr'''; subst hsr'''
          rcases evalN_global_inv hr' with ⟨_, _, apvs, apd, hapvs, haplook, _, hapbody⟩
          rw [hp.l_apply_args] at haplook; injection haplook with hapd'; subst hapd'
          rcases evalListN_2_inv hapvs with ⟨_, _, _, _, ap1, ap2, rfl, hap1, hap2⟩
          cases evalN_var_eq hap1 rfl; cases evalN_var_eq hap2 rfl
          have hap_eq := evalN_apply_args_inv hp hapbody; subst hap_eq
          rw [he_eq]
          exact defeq_applyArgs args (TT.defeq_of_reduces (TT.r_zeta_fvar hlook_k))
        | conMiss _ _ _ _ _ _ _ _ _ hml2 =>
          cases hml2 with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
            rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
          | conMiss _ _ _ _ _ _ _ _ _ hml3 => exact absurd hml3 matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmf4 =>
        cases hmf4 with
        | conHit m4 _ _ _ _ _ _ pvargs _ peq plen hproj => -- Proj sn i x (R-PROJ)
          rcases vargs_3 plen with ⟨sn, iv, x, rfl⟩; subst peq
          rcases evalN_matchE_inv hproj with ⟨m5, hm5, vp, hvp, hmp⟩
          rcases evalN_global_inv hvp with ⟨m6, hm6, pvs, pd, hpvs, hplook, _, hpbody⟩
          rw [hp.l_proj_step] at hplook; injection hplook with hpd'; subst hpd'
          rcases evalListN_4_inv hpvs with ⟨_, _, _, _, _, _, _, _, p1, p2, p3, p4, rfl, hp1, hp2, hp3, hp4⟩
          cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
          cases evalN_var_eq hp3 rfl; cases evalN_var_eq hp4 rfl
          cases hmp with
          | conHit _ _ _ _ _ _ _ rvargs _ req rlen hsome =>
            rcases vargs_1 rlen with ⟨rv, rfl⟩; subst req
            rcases evalN_con_inv hsome with ⟨_, _, svs, hsvs, hsr⟩
            rcases evalListN_1_inv hsvs with ⟨_, _, r', rfl, hr'⟩
            injection hsr with hsr'; injection hsr' with _ hsr''; injection hsr'' with hsr'''; subst hsr'''
            rcases evalN_global_inv hr' with ⟨_, _, apvs, apd, hapvs, haplook, _, hapbody⟩
            rw [hp.l_apply_args] at haplook; injection haplook with hapd'; subst hapd'
            rcases evalListN_2_inv hapvs with ⟨_, _, _, _, ap1, ap2, rfl, hap1, hap2⟩
            cases evalN_var_eq hap1 rfl; cases evalN_var_eq hap2 rfl
            have hap_eq := evalN_apply_args_inv hp hapbody; subst hap_eq
            have hm6le : m6 ≤ n :=
              Nat.le_of_lt (Nat.lt_of_lt_of_le
                (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)))))))) hm)
            have he' := he; rw [he_eq] at he'
            have hwf_x : WFVal x := wf_mem2 hp (wf_applyArgs_inv hp he').1
            rw [he_eq]
            exact defeq_applyArgs args (evalN_proj_step_sound hp ih hm6le hs hwf_x hpbody)
          | conMiss _ _ _ _ _ _ _ _ _ hmp2 =>
            cases hmp2 with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
              rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
            | conMiss _ _ _ _ _ _ _ _ _ hmp3 => exact absurd hmp3 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmf5 =>
          cases hmf5 with
          | conHit m4 _ _ _ _ _ _ cvargs _ ceq clen hconst => -- Const c ls (R-IOTA, R-QUOT)
            rcases vargs_2 clen with ⟨c, ls, rfl⟩; subst ceq
            rcases evalN_matchE_inv hconst with ⟨m5, hm5, va, hva, hma⟩
            cases evalN_var_eq hva rfl
            cases hma with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
              rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
            | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
              rcases matchClauseN_default_inv hma2 with ⟨m6, hm6, hcs⟩
              rcases evalN_global_inv hcs with ⟨m7, hm7, cvs, cd, hcvs, hclook, _, hcbody⟩
              rw [hp.l_const_step] at hclook; injection hclook with hcd'; subst hcd'
              rcases evalListN_5_inv hcvs with ⟨_, _, _, _, _, _, _, _, _, _, c1, c2, c3, c4, c5, rfl, hc1, hc2, hc3, hc4, hc5⟩
              cases evalN_var_eq hc1 rfl; cases evalN_var_eq hc2 rfl; cases evalN_var_eq hc3 rfl
              cases evalN_var_eq hc4 rfl; cases evalN_var_eq hc5 rfl
              have hm7le : m7 ≤ n :=
                Nat.le_of_lt (Nat.lt_of_lt_of_le
                  (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                        (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                          (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1))))))))))) hm)
              have he' := he; rw [he_eq] at he'
              rcases wf_applyArgs_inv hp he' with ⟨hwf_hd, hwf_args⟩
              rw [he_eq]
              exact (evalN_const_step_sound hp ih hm7le hs (wf_mem0 hp hwf_hd) (wf_mem1 hp hwf_hd) hwf_args hcbody).1
          | conMiss _ _ _ _ _ _ _ _ _ hmf6 =>
            rcases matchClauseN_default_inv hmf6 with ⟨_, _, hnone⟩
            rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr

private theorem evalN_reduce_core_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (hs : WFVal (mkScope E Δ Γ)) (he : WFVal e)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("e", e)] fn_reduce_core.body (Result.val (Val.con "Some" [e']))) :
    TT.DefEq E Δ Γ e e' := by
  unfold fn_reduce_core at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vh, hvh, hmh⟩
  rcases evalN_global_inv hvh with ⟨m2, hm2, hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_head_step] at hhlook; injection hhlook with hhd'; subst hhd'
  rcases evalListN_2_inv hhvs with ⟨_, _, _, _, h1, h2, rfl, hh1, hh2⟩
  cases evalN_var_eq hh1 rfl; cases evalN_var_eq hh2 rfl
  cases hmh with
  | conHit m3 _ _ _ _ _ _ svargs _ seq slen hsome =>
    rcases vargs_1 slen with ⟨e1, rfl⟩; subst seq
    have hstep : TT.DefEq E Δ Γ e e1 :=
      evalN_head_step_sound hp ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm)) hs he hhbody
    have hwf_e1 : WFVal e1 := wf_mem0 hp (hp.wf_eval hp.l_head_step (by simp) (wf_args2 hs he) hhbody)
    rcases evalN_con_inv hsome with ⟨m4, hm4, rvs, hrvs, hsr⟩
    rcases evalListN_1_inv hrvs with ⟨m5, hm5, r', rfl, hr'⟩
    injection hsr with hsr'; injection hsr' with _ hsr''; injection hsr'' with hsr'''; subst hsr'''
    rcases evalN_global_inv hr' with ⟨m6, hm6, wvs, wd, hwvs, hwlook, _, hwbody⟩
    rw [hp.l_whnf_core] at hwlook; injection hwlook with hwd'; subst hwd'
    rcases evalListN_2_inv hwvs with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
    cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
    have hm6lt : m6 < n :=
      Nat.lt_of_lt_of_le
        (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _) hm1)))) hm
    exact TT.defeq_trans hstep (ih.whnfCore hm6lt hs hwf_e1 hwbody)
  | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
    cases hmh2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
      rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hmh3 => exact absurd hmh3 matchClauseN_nil_false

private theorem evalN_whnf_core_in_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (hs : WFVal (mkScope E Δ Γ)) (he : WFVal e)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("e", e)] fn_whnf_core_in.body (Result.val e')) :
    TT.DefEq E Δ Γ e e' := by
  unfold fn_whnf_core_in at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vh, hvh, hmh⟩
  rcases evalN_global_inv hvh with ⟨m2, hm2, hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_head_step] at hhlook; injection hhlook with hhd'; subst hhd'
  rcases evalListN_2_inv hhvs with ⟨_, _, _, _, h1, h2, rfl, hh1, hh2⟩
  cases evalN_var_eq hh1 rfl; cases evalN_var_eq hh2 rfl
  cases hmh with
  | conHit m3 _ _ _ _ _ _ svargs _ seq slen hrec =>
    rcases vargs_1 slen with ⟨e1, rfl⟩; subst seq
    have hstep : TT.DefEq E Δ Γ e e1 :=
      evalN_head_step_sound hp ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm)) hs he hhbody
    have hwf_e1 : WFVal e1 := wf_mem0 hp (hp.wf_eval hp.l_head_step (by simp) (wf_args2 hs he) hhbody)
    rcases evalN_global_inv hrec with ⟨m4, hm4, wvs, wd, hwvs, hwlook, _, hwbody⟩
    rw [hp.l_whnf_core] at hwlook; injection hwlook with hwd'; subst hwd'
    rcases evalListN_2_inv hwvs with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
    cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
    have hm4lt : m4 < n :=
      Nat.lt_of_lt_of_le (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _) hm1)) hm
    exact TT.defeq_trans hstep (ih.whnfCore hm4lt hs hwf_e1 hwbody)
  | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
    cases hmh2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
      cases evalN_var_eq hret rfl; exact TT.defeq_refl
    | conMiss _ _ _ _ _ _ _ _ _ hmh3 => exact absurd hmh3 matchClauseN_nil_false

private theorem evalN_whnf_in_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (hs : WFVal (mkScope E Δ Γ)) (he : WFVal e)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("e", e)] fn_whnf_in.body (Result.val e')) :
    TT.DefEq E Δ Γ e e' := by
  unfold fn_whnf_in at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m1, hm1, e1, he1, hmatch1⟩
  rcases evalN_global_inv he1 with ⟨m2, hm2, wvs, wd, hwvs, hwlook, _, hwbody⟩
  rw [hp.l_whnf_core] at hwlook; injection hwlook with hwd'; subst hwd'
  rcases evalListN_2_inv hwvs with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
  cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
  have he_e1 : TT.DefEq E Δ Γ e e1 :=
    ih.whnfCore (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm) hs he hwbody
  have hwf_e1 : WFVal e1 := hp.wf_eval hp.l_whnf_core (by simp) (wf_args2 hs he) hwbody
  rcases evalN_matchE_inv hmatch1 with ⟨m3, hm3, vn, hvn, hmn⟩
  rcases evalN_global_inv hvn with ⟨m3a, hm3a, nvs, nd, hnvs, hnlook, hnlen, hnbody⟩
  rcases evalListN_2_inv hnvs with ⟨_, _, _, _, n1, n2, rfl, hn1, hn2⟩
  cases evalN_var_eq hn1 rfl; cases evalN_var_eq hn2 rfl
  cases hmn with
  | conHit m4 _ _ _ _ _ _ rvargs _ req rlen hrec =>
    rcases vargs_1 rlen with ⟨rv, rfl⟩; subst req
    have hnat : TT.DefEq E Δ Γ e1 rv :=
      hp.natStepSound hnlook hnlen hs hwf_e1
        (fun hm' hs' hx' hw => ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm' (Nat.lt_trans hm3a (Nat.lt_trans hm3 hm1))) hm) hs' hx' hw)
        hnbody
    have hwf_rv : WFVal rv := wf_mem0 hp (hp.wf_eval hnlook (by simp) (wf_args2 hs hwf_e1) hnbody)
    rcases evalN_global_inv hrec with ⟨m5, hm5, w2vs, w2d, hw2vs, hw2look, _, hw2body⟩
    rw [hp.l_whnf] at hw2look; injection hw2look with hw2d'; subst hw2d'
    rcases evalListN_2_inv hw2vs with ⟨_, _, _, _, s1, r1, rfl, hs1, hr1⟩
    cases evalN_var_eq hs1 rfl; cases evalN_var_eq hr1 rfl
    have hm5lt : m5 < n :=
      Nat.lt_of_lt_of_le (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hm1))) hm
    exact TT.defeq_trans he_e1 (TT.defeq_trans hnat (ih.whnf hm5lt hs hwf_rv hw2body))
  | conMiss _ _ _ _ _ _ _ _ _ hmn2 =>
    cases hmn2 with
    | conHit m4 _ _ _ _ _ _ _ _ _ _ hdelta =>
      rcases evalN_matchE_inv hdelta with ⟨m5, hm5, vd, hvd, hmd⟩
      rcases evalN_global_inv hvd with ⟨_, _, dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hp.l_delta_info] at hdlook; injection hdlook with hdd'; subst hdd'
      rcases evalListN_2_inv hdvs with ⟨_, _, _, _, d1, d2, rfl, hd1, hd2⟩
      cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd2 rfl
      cases hmd with
      | conHit m6 _ _ _ _ _ _ cvargs _ ceq clen hrec =>
        rcases vargs_1 clen with ⟨c, rfl⟩; subst ceq
        have hwf_c : WFVal c := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hs hwf_e1) hdbody)
        rcases evalN_global_inv hrec with ⟨m7, hm7, w2vs, w2d, hw2vs, hw2look, _, hw2body⟩
        rw [hp.l_whnf] at hw2look; injection hw2look with hw2d'; subst hw2d'
        rcases evalListN_2_inv hw2vs with ⟨_, _, _, _, s1, u1, rfl, hs1, hu1⟩
        cases evalN_var_eq hs1 rfl
        rcases evalN_global_inv hu1 with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
        rw [hp.l_unfold] at hulook; injection hulook with hud'; subst hud'
        rcases evalListN_2_inv huvs with ⟨_, _, _, _, uc, ue, rfl, huc, hue⟩
        cases evalN_var_eq huc rfl; cases evalN_var_eq hue rfl
        have hunf : TT.DefEq E Δ Γ e1 u1 := evalN_unfold_sound hp hdbody hubody
        have hwf_u1 : WFVal u1 := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hwf_c hwf_e1) hubody
        have hm7lt : m7 < n :=
          Nat.lt_of_lt_of_le
            (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hm1)))))) hm
        exact TT.defeq_trans he_e1 (TT.defeq_trans hunf (ih.whnf hm7lt hs hwf_u1 hw2body))
      | conMiss _ _ _ _ _ _ _ _ _ hmd2 =>
        cases hmd2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hret =>
          cases evalN_var_eq hret rfl; exact he_e1
        | conMiss _ _ _ _ _ _ _ _ _ hmd3 => exact absurd hmd3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmn3 => exact absurd hmn3 matchClauseN_nil_false

/-! #### 6b. Definitional equality soundness (`kernel/defeq.kc`, O-CONV-1) -/

private theorem evalN_binder_defeq_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {da ba db bb : Val}
    (hs : WFVal (mkScope E Δ Γ)) (hda_wf : WFVal da) (hba_wf : WFVal ba) (hdb_wf : WFVal db) (hbb_wf : WFVal bb)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("da", da), ("ba", ba), ("db", db), ("bb", bb)]
      fn_binder_defeq.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ da db ∧
    ∃ oa ob,
      Eval p [("body", ba), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val oa) ∧
      Eval p [("body", bb), ("k", Val.int Γ.depth)] fn_open_body.body (Result.val ob) ∧
      TT.DefEq E Δ (Γ.push (Val.con "LocalDecl" [da])) oa ob := by
  unfold fn_binder_defeq at h; dsimp only at h
  rcases evalN_and_true_inv h with ⟨m1, m2, hm1, hm2, hd1, hlet1⟩
  rcases evalN_global_inv hd1 with ⟨m1', hm1', d1vs, d1d, hd1vs, hd1look, _, hd1body⟩
  rw [hp.l_defeq] at hd1look; injection hd1look with hd1d'; subst hd1d'
  rcases evalListN_3_inv hd1vs with ⟨_, _, _, _, _, _, s1, a1, b1, rfl, hs1, ha1, hb1⟩
  cases evalN_var_eq hs1 rfl; cases evalN_var_eq ha1 rfl; cases evalN_var_eq hb1 rfl
  have hda : TT.DefEq E Δ Γ da db :=
    ih.defeq (Nat.lt_of_lt_of_le (Nat.lt_trans hm1' hm1) hm) hs hda_wf hdb_wf hd1body
  rcases evalN_letE_inv hlet1 with ⟨m3, hm3, kv, hkv, hlet2⟩
  rcases evalN_global_inv hkv with ⟨_, _, dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_scope_depth] at hdlook; injection hdlook with hdd'; subst hdd'
  rcases evalListN_1_inv hdvs with ⟨_, _, ds, rfl, hds⟩; cases evalN_var_eq hds rfl
  have hkv_eq := evalN_scope_depth_inv hdbody; subst hkv_eq
  rcases evalN_letE_inv hlet2 with ⟨m4, hm4, inner, hinner, hd2⟩
  rcases evalN_global_inv hinner with ⟨_, _, pvs, pd, hpvs, hplook, _, hpbody⟩
  rw [hp.l_scope_push] at hplook; injection hplook with hpd'; subst hpd'
  rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
  cases evalN_var_eq hp1 rfl
  rcases evalN_con_inv hp2 with ⟨_, _, lvs, hlvs, hlr⟩
  rcases evalListN_1_inv hlvs with ⟨_, _, l1, rfl, hl1⟩; cases evalN_var_eq hl1 rfl
  injection hlr with hlr'; subst hlr'
  have hinner_eq := evalN_scope_push_inv hpbody; subst hinner_eq
  rcases evalN_global_inv hd2 with ⟨m5, hm5, d2vs, d2d, hd2vs, hd2look, _, hd2body⟩
  rw [hp.l_defeq] at hd2look; injection hd2look with hd2d'; subst hd2d'
  rcases evalListN_3_inv hd2vs with ⟨_, _, _, _, _, _, s2, oa, ob, rfl, hs2, hoa, hob⟩
  cases evalN_var_eq hs2 rfl
  rcases evalN_global_inv hoa with ⟨_, _, o1vs, o1d, ho1vs, ho1look, _, ho1body⟩
  rw [hp.l_open_body] at ho1look; injection ho1look with ho1d'; subst ho1d'
  rcases evalListN_2_inv ho1vs with ⟨_, _, _, _, o1_1, o1_2, rfl, ho1_1, ho1_2⟩
  cases evalN_var_eq ho1_1 rfl; cases evalN_var_eq ho1_2 rfl
  rcases evalN_global_inv hob with ⟨_, _, o2vs, o2d, ho2vs, ho2look, _, ho2body⟩
  rw [hp.l_open_body] at ho2look; injection ho2look with ho2d'; subst ho2d'
  rcases evalListN_2_inv ho2vs with ⟨_, _, _, _, o2_1, o2_2, rfl, ho2_1, ho2_2⟩
  cases evalN_var_eq ho2_1 rfl; cases evalN_var_eq ho2_2 rfl
  have hwf_s2 : WFVal (mkScope E Δ (Γ.push (Val.con "LocalDecl" [da]))) :=
    wf_scope_push hp hs (wf_con1 hp (by decide) (by decide) hda_wf)
  have hwf_oa : WFVal oa := hp.wf_eval hp.l_open_body (by simp) (wf_args2 hba_wf (hp.wf_int _)) ho1body
  have hwf_ob : WFVal ob := hp.wf_eval hp.l_open_body (by simp) (wf_args2 hbb_wf (hp.wf_int _)) ho2body
  have hm5lt : m5 < n :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hm5 (Nat.lt_trans hm4 (Nat.lt_trans hm3 hm2))) hm
  exact ⟨hda, oa, ob, evalN_to_eval ho1body, evalN_to_eval ho2body, ih.defeq hm5lt hwf_s2 hwf_oa hwf_ob hd2body⟩

private theorem evalN_args_defeq_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} (ih : CoreSound TT WFVal n) :
    ∀ {m : Nat}, m ≤ n → ∀ {E Δ : Val} {Γ : CtxData} {xs ys : List Val},
      WFVal (mkScope E Δ Γ) → (∀ x ∈ xs, WFVal x) → (∀ y ∈ ys, WFVal y) →
      xs.length = ys.length →
      EvalN p m [("s", mkScope E Δ Γ), ("xs", encodeValList xs), ("ys", encodeValList ys)]
        fn_args_defeq_p.body (Result.val (Val.con "True" [])) →
      PairwiseDefEq TT E Δ Γ xs ys := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro hm E Δ Γ xs ys hs hxs hys hlen h
    unfold fn_args_defeq_p at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨m1, hm1, vx, hvx, hmx⟩
    cases evalN_var_eq hvx rfl
    cases xs with
    | nil =>
      cases ys with
      | nil => exact PairwiseDefEq.nil
      | cons _ _ => simp at hlen
    | cons x rest =>
      cases ys with
      | nil => simp at hlen
      | cons y more =>
        rcases matchClauseN_con_miss (by decide) hmx with ⟨m2, hm2, hmx2⟩
        rcases matchClauseN_con_hit rfl hmx2 with ⟨m3, hm3, hmy_e⟩
        rcases evalN_matchE_inv hmy_e with ⟨m4, hm4, vy, hvy, hmy⟩
        cases evalN_var_eq hvy rfl
        rcases matchClauseN_con_hit rfl hmy with ⟨m5, hm5, hand⟩
        rcases evalN_and_true_inv hand with ⟨m6, m7, hm6, hm7, hd, hrec⟩
        rcases evalN_global_inv hd with ⟨m6', hm6', dvs, dd, hdvs, hdlook, _, hdbody⟩
        rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
        rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, dx, dy, rfl, hds, hdx, hdy⟩
        cases evalN_var_eq hds rfl; cases evalN_var_eq hdx rfl; cases evalN_var_eq hdy rfl
        have hxy : TT.DefEq E Δ Γ x y :=
          ih.defeq (Nat.lt_of_lt_of_le
            (Nat.lt_trans hm6' (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans hm4
              (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)))))) hm) hs (hxs x (List.Mem.head _)) (hys y (List.Mem.head _)) hdbody
        rcases evalN_global_inv hrec with ⟨m7', hm7', rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [hp.l_args_defeq_p] at hrlook; injection hrlook with hrd'; subst hrd'
        rcases evalListN_3_inv hrvs with ⟨_, _, _, _, _, _, rs, rx, ry, rfl, hrs, hrx, hry⟩
        cases evalN_var_eq hrs rfl; cases evalN_var_eq hrx rfl; cases evalN_var_eq hry rfl
        have hm7'lt : m7' < m :=
          Nat.lt_trans hm7' (Nat.lt_trans hm7 (Nat.lt_trans hm5 (Nat.lt_trans hm4
            (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)))))
        have hrest := ihm m7' hm7'lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm7'lt hm))
          hs (fun u hu => hxs u (List.Mem.tail _ hu)) (fun u hu => hys u (List.Mem.tail _ hu))
          (Nat.succ.inj hlen) hrbody
        exact PairwiseDefEq.cons hxy hrest

private theorem evalN_app_congruence_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hs : WFVal (mkScope E Δ Γ)) (ha : WFVal a) (hb : WFVal b)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("a", a), ("b", b)]
      fn_app_congruence_p.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b := by
  unfold fn_app_congruence_p at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m1, hm1, xsV, hxsV, hlet2⟩
  rcases evalN_global_inv hxsV with ⟨_, _, xvs, xd, hxvs, hxlook, _, hxbody⟩
  rw [hp.l_app_args] at hxlook; injection hxlook with hxd'; subst hxd'
  rcases evalListN_1_inv hxvs with ⟨_, _, x1, rfl, hx1⟩; cases evalN_var_eq hx1 rfl
  rcases evalN_app_args_inv hp hxbody with ⟨ha_hd, xs, rfl, ha_eq, hnot_a⟩
  rcases evalN_letE_inv hlet2 with ⟨m2, hm2, ysV, hysV, hand1⟩
  rcases evalN_global_inv hysV with ⟨_, _, yvs, yd, hyvs, hylook, _, hybody⟩
  rw [hp.l_app_args] at hylook; injection hylook with hyd'; subst hyd'
  rcases evalListN_1_inv hyvs with ⟨_, _, y1, rfl, hy1⟩; cases evalN_var_eq hy1 rfl
  rcases evalN_app_args_inv hp hybody with ⟨hb_hd, ys, rfl, hb_eq, hnot_b⟩
  rcases evalN_and_true_inv hand1 with ⟨_, m3, _, hm3, hleneq, hand2⟩
  rcases evalN_int_eq_true_inv hleneq with ⟨_, _, _, _, l1, l2, hl1, hl2, hl_eq⟩
  rcases evalN_global_inv hl1 with ⟨_, _, l1vs, l1d, hl1vs, hl1look, _, hl1body⟩
  rw [hp.l_length] at hl1look; injection hl1look with hl1d'; subst hl1d'
  rcases evalListN_1_inv hl1vs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
  rcases evalN_length_inv hp hl1body with ⟨xs', hxs_eq, hl1_val⟩
  cases encodeValList_inj hxs_eq; injection hl1_val with hl1_eq; cases hl1_eq
  rcases evalN_global_inv hl2 with ⟨_, _, l2vs, l2d, hl2vs, hl2look, _, hl2body⟩
  rw [hp.l_length] at hl2look; injection hl2look with hl2d'; subst hl2d'
  rcases evalListN_1_inv hl2vs with ⟨_, _, lv2, rfl, hlv2⟩; cases evalN_var_eq hlv2 rfl
  rcases evalN_length_inv hp hl2body with ⟨ys', hys_eq, hl2_val⟩
  cases encodeValList_inj hys_eq; injection hl2_val with hl2_eq; cases hl2_eq
  have hlen_nat : xs.length = ys.length := by omega
  rcases evalN_and_true_inv hand2 with ⟨m4, m5, hm4, hm5, hhd_eq, hargs_eq⟩
  rcases evalN_global_inv hhd_eq with ⟨m4', hm4', dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
  rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, dh1, dh2, rfl, hds, hdh1, hdh2⟩
  cases evalN_var_eq hds rfl
  rcases evalN_global_inv hdh1 with ⟨_, _, h1vs, h1d, hh1vs, hh1look, _, hh1body⟩
  rw [hp.l_app_head] at hh1look; injection hh1look with hh1d'; subst hh1d'
  rcases evalListN_1_inv hh1vs with ⟨_, _, hv1, rfl, hhv1⟩; cases evalN_var_eq hhv1 rfl
  rw [ha_eq] at hh1body; have hdh1_eq := evalN_app_head_unique hp hnot_a hh1body; cases hdh1_eq
  rcases evalN_global_inv hdh2 with ⟨_, _, h2vs, h2d, hh2vs, hh2look, _, hh2body⟩
  rw [hp.l_app_head] at hh2look; injection hh2look with hh2d'; subst hh2d'
  rcases evalListN_1_inv hh2vs with ⟨_, _, hv2, rfl, hhv2⟩; cases evalN_var_eq hhv2 rfl
  rw [hb_eq] at hh2body; have hdh2_eq := evalN_app_head_unique hp hnot_b hh2body; cases hdh2_eq
  have ha' := ha; rw [ha_eq] at ha'; rcases wf_applyArgs_inv hp ha' with ⟨hwf_ahd, hwf_xs⟩
  have hb' := hb; rw [hb_eq] at hb'; rcases wf_applyArgs_inv hp hb' with ⟨hwf_bhd, hwf_ys⟩
  have hhd_de : TT.DefEq E Δ Γ ha_hd hb_hd :=
    ih.defeq (Nat.lt_of_lt_of_le
      (Nat.lt_trans hm4' (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)))) hm) hs hwf_ahd hwf_bhd hdbody
  rcases evalN_global_inv hargs_eq with ⟨m5', hm5', avs, ad, havs, halook, _, habody⟩
  rw [hp.l_args_defeq_p] at halook; injection halook with had'; subst had'
  rcases evalListN_3_inv havs with ⟨_, _, _, _, _, _, as0, axs, ays, rfl, has0, haxs, hays⟩
  cases evalN_var_eq has0 rfl; cases evalN_var_eq haxs rfl; cases evalN_var_eq hays rfl
  have hpw := evalN_args_defeq_sound hp ih
    (Nat.le_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_trans hm5' (Nat.lt_trans hm5 (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)))) hm))
    hs hwf_xs hwf_ys hlen_nat habody
  rw [ha_eq, hb_eq]
  exact defeq_applyArgs_pairwise hhd_de hpw

private theorem evalN_proposition_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {ty : Val}
    (hs : WFVal (mkScope E Δ Γ)) (hty_wf : WFVal ty)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("ty", ty)]
      fn_proposition_p.body (Result.val (Val.con "True" []))) :
    ∃ tty u, TT.HasType E Δ Γ ty tty ∧ TT.DefEq E Δ Γ tty (Val.con "Sort" [u]) ∧
      Eval p [("a", u), ("b", Val.con "Zero" [])] fn_level_equiv.body (Result.val (Val.con "True" [])) := by
  unfold fn_proposition_p at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vw, hvw, hmw⟩
  rcases evalN_global_inv hvw with ⟨m2, hm2, wvs, wd, hwvs, hwlook, _, hwbody⟩
  rw [hp.l_whnf] at hwlook; injection hwlook with hwd'; subst hwd'
  rcases evalListN_2_inv hwvs with ⟨_, m3, _, hm3, ws, wi, rfl, hws, hwi⟩
  cases evalN_var_eq hws rfl
  rcases evalN_global_inv hwi with ⟨m4, hm4, ivs, id0, hivs, hilook, _, hibody⟩
  rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
  rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, ity, rfl, his0, hity⟩
  cases evalN_var_eq his0 rfl; cases evalN_var_eq hity rfl
  cases hmw with
  | conHit _ _ _ _ _ _ _ svargs _ seq slen hle =>
    rcases vargs_1 slen with ⟨u, rfl⟩; subst seq
    rcases evalN_global_inv hle with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_level_equiv] at hllook; injection hllook with hld'; subst hld'
    rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
    cases evalN_var_eq hl1 rfl
    rcases evalN_con_inv hl2 with ⟨_, _, zvs, hzvs, hzr⟩
    rw [evalListN_nil_inv hzvs] at hzr; injection hzr with hzr'; subst hzr'
    have hty : TT.HasType E Δ Γ ty wi :=
      ih.infer (Nat.lt_of_lt_of_le (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1))) hm) hs hty_wf hibody
    have hwf_wi : WFVal wi := hp.wf_eval hp.l_infer (by simp) (wf_args2 hs hty_wf) hibody
    have hw : TT.DefEq E Δ Γ wi (Val.con "Sort" [u]) :=
      ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm) hs hwf_wi hwbody
    exact ⟨wi, u, hty, hw, evalN_to_eval hlbody⟩
  | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
    rcases matchClauseN_default_inv hmw2 with ⟨_, _, hfalse⟩
    rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr

private theorem evalN_proof_irrel_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hs : WFVal (mkScope E Δ Γ)) (ha : WFVal a) (hb : WFVal b)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("a", a), ("b", b)]
      fn_proof_irrel_p.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b := by
  unfold fn_proof_irrel_p at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m1, hm1, ta, hta, hand⟩
  rcases evalN_global_inv hta with ⟨m2, hm2, ivs, id0, hivs, hilook, _, hibody⟩
  rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
  rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, ia, rfl, his0, hia⟩
  cases evalN_var_eq his0 rfl; cases evalN_var_eq hia rfl
  have ha_ty : TT.HasType E Δ Γ a ta :=
    ih.infer (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm) hs ha hibody
  have hwf_ta : WFVal ta := hp.wf_eval hp.l_infer (by simp) (wf_args2 hs ha) hibody
  rcases evalN_and_true_inv hand with ⟨m3, m4, hm3, hm4, hprop, hde⟩
  rcases evalN_global_inv hprop with ⟨m3', hm3', pvs, pd, hpvs, hplook, _, hpbody⟩
  rw [hp.l_proposition_p] at hplook; injection hplook with hpd'; subst hpd'
  rcases evalListN_2_inv hpvs with ⟨_, _, _, _, ps0, pta, rfl, hps0, hpta⟩
  cases evalN_var_eq hps0 rfl; cases evalN_var_eq hpta rfl
  rcases evalN_proposition_sound hp ih
    (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm3' (Nat.lt_trans hm3 hm1)) hm)) hs hwf_ta hpbody
    with ⟨tta, u, hta_ty, htta_eq, hu0⟩
  rcases evalN_global_inv hde with ⟨m4', hm4', dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
  rcases evalListN_3_inv hdvs with ⟨_, _, m5, _, _, hm5, ds0, dta, tb, rfl, hds0, hdta, htb⟩
  cases evalN_var_eq hds0 rfl; cases evalN_var_eq hdta rfl
  rcases evalN_global_inv htb with ⟨m6, hm6, bvs, bd, hbvs, hblook, _, hbbody⟩
  rw [hp.l_infer] at hblook; injection hblook with hbd'; subst hbd'
  rcases evalListN_2_inv hbvs with ⟨_, _, _, _, bs0, bb0, rfl, hbs0, hbb0⟩
  cases evalN_var_eq hbs0 rfl; cases evalN_var_eq hbb0 rfl
  have hb_ty : TT.HasType E Δ Γ b tb :=
    ih.infer (Nat.lt_of_lt_of_le
      (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans hm4' (Nat.lt_trans hm4 hm1)))) hm) hs hb hbbody
  have hwf_tb : WFVal tb := hp.wf_eval hp.l_infer (by simp) (wf_args2 hs hb) hbbody
  have htatb : TT.DefEq E Δ Γ ta tb :=
    ih.defeq (Nat.lt_of_lt_of_le (Nat.lt_trans hm4' (Nat.lt_trans hm4 hm1)) hm) hs hwf_ta hwf_tb hdbody
  exact TT.c_proof_irrel ha_ty hta_ty htta_eq hu0 hb_ty htatb

private theorem evalN_same_const_equiv_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {m : Nat} {E Δ : Val} {Γ : CtxData} {a b : Val}
    (h : EvalN p m [("a", a), ("b", b)] fn_same_const_equiv_p.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b := by
  unfold fn_same_const_equiv_p at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨_, _, va, hva, hma⟩
  cases evalN_var_eq hva rfl
  cases hma with
  | conHit _ _ _ _ _ _ _ avargs _ aeq alen hmb_e =>
    rcases vargs_2 alen with ⟨n1, ls, rfl⟩; subst aeq
    rcases evalN_matchE_inv hmb_e with ⟨_, _, vb, hvb, hmb⟩
    cases evalN_var_eq hvb rfl
    cases hmb with
    | conHit _ _ _ _ _ _ _ bvargs _ beq blen hand =>
      rcases vargs_2 blen with ⟨n2, ms, rfl⟩; subst beq
      rcases evalN_and_true_inv hand with ⟨_, _, _, _, heq_nm, hlv⟩
      rcases evalN_equal_true_inv heq_nm with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
      cases evalN_var_eq hu1 rfl; cases evalN_var_eq hu2 rfl; subst hu_eq
      rcases evalN_global_inv hlv with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [hp.l_levels_equiv_p] at hllook; injection hllook with hld'; subst hld'
      rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
      cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl
      exact TT.c_const (evalN_to_eval hlbody)
    | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
      rcases matchClauseN_default_inv hmb2 with ⟨_, _, hfalse⟩
      rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
  | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
    rcases matchClauseN_default_inv hma2 with ⟨_, _, hfalse⟩
    rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr

private theorem evalN_eta_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {body dom f : Val}
    (hs : WFVal (mkScope E Δ Γ)) (hbody_wf : WFVal body) (hdom_wf : WFVal dom) (hf_wf : WFVal f)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("body", body), ("dom", dom), ("f", f)]
      fn_eta_p.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ (Val.con "Lam" [dom, body]) f := by
  unfold fn_eta_p at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vw, hvw, hmw⟩
  rcases evalN_global_inv hvw with ⟨m2, hm2, wvs, wd, hwvs, hwlook, _, hwbody⟩
  rw [hp.l_whnf] at hwlook; injection hwlook with hwd'; subst hwd'
  rcases evalListN_2_inv hwvs with ⟨_, m3, _, hm3, ws, wi, rfl, hws, hwi⟩
  cases evalN_var_eq hws rfl
  rcases evalN_global_inv hwi with ⟨m4, hm4, ivs, id0, hivs, hilook, _, hibody⟩
  rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
  rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, if0, rfl, his0, hif0⟩
  cases evalN_var_eq his0 rfl; cases evalN_var_eq hif0 rfl
  cases hmw with
  | conHit m5 _ _ _ _ _ _ pvargs _ peq plen hbd =>
    rcases vargs_2 plen with ⟨fdom, fcod, rfl⟩; subst peq
    have hf_ty : TT.HasType E Δ Γ f wi :=
      ih.infer (Nat.lt_of_lt_of_le (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1))) hm) hs hf_wf hibody
    have hwf_wi : WFVal wi := hp.wf_eval hp.l_infer (by simp) (wf_args2 hs hf_wf) hibody
    have hft_eq : TT.DefEq E Δ Γ wi (Val.con "Pi" [fdom, fcod]) :=
      ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm) hs hwf_wi hwbody
    have hwf_fdom : WFVal fdom := wf_mem0 hp (hp.wf_eval hp.l_whnf (by simp) (wf_args2 hs hwf_wi) hwbody)
    rcases evalN_global_inv hbd with ⟨m6, hm6, bvs, bd, hbvs, hblook, _, hbbody⟩
    rw [hp.l_binder_defeq] at hblook; injection hblook with hbd'; subst hbd'
    rcases evalListN_5_inv hbvs with ⟨_, _, _, _, _, _, _, _, _, _, b1, b2, b3, b4, b5, rfl, hb1, hb2, hb3, hb4, hb5⟩
    cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl
    cases evalN_var_eq hb3 rfl; cases evalN_var_eq hb4 rfl
    rcases evalN_con_inv hb5 with ⟨_, _, avs, havs, har⟩
    rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
    cases evalN_var_eq ha1 rfl
    rcases evalN_con_inv ha2 with ⟨_, _, b0vs, hb0vs, hb0r⟩
    rcases evalListN_1_inv hb0vs with ⟨_, _, z0, rfl, hz0⟩
    have hz0' := evalN_int_inv hz0; injection hz0' with hz0''; subst hz0''
    injection hb0r with hb0r'; subst hb0r'
    injection har with har'; subst har'
    have hm6le : m6 ≤ n :=
      Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm6 (Nat.lt_trans (Nat.lt_succ_self _) hm1)) hm)
    have hwf_app : WFVal (Val.con "App" [f, Val.con "BVar" [Val.int 0]]) :=
      wf_con2 hp (by decide) (by decide) hf_wf (wf_con1 hp (by decide) (by decide) (hp.wf_int 0))
    rcases evalN_binder_defeq_sound hp ih hm6le hs hdom_wf hbody_wf hwf_fdom hwf_app hbbody with ⟨hdom, oa, ob, hoa, hob, hbody_eq⟩
    exact TT.c_eta hf_ty hft_eq hdom hoa hob hbody_eq
  | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
    rcases matchClauseN_default_inv hmw2 with ⟨_, _, hfalse⟩
    rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr

private theorem evalN_projs_defeq_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} (ih : CoreSound TT WFVal n) :
    ∀ {m : Nat}, m ≤ n → ∀ {E Δ : Val} {Γ : CtxData} {sname x : Val} {i : Int} {bs : List Val},
      WFVal (mkScope E Δ Γ) → WFVal sname → WFVal x → (∀ b ∈ bs, WFVal b) →
      EvalN p m [("s", mkScope E Δ Γ), ("sname", sname), ("i", Val.int i), ("x", x), ("bs", encodeValList bs)]
        fn_projs_defeq_p.body (Result.val (Val.con "True" [])) →
      ∀ (j : Nat) (b : Val), bs[j]? = some b →
        TT.DefEq E Δ Γ (Val.con "Proj" [sname, Val.int (i + (j : Int)), x]) b := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro hm E Δ Γ sname x i bs hs hsn hx hbs h
    unfold fn_projs_defeq_p at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨m1, hm1, vb, hvb, hmb⟩
    cases evalN_var_eq hvb rfl
    cases bs with
    | nil => intro j b hget; simp at hget
    | cons b0 rest =>
      rcases matchClauseN_con_miss (by decide) hmb with ⟨m2, hm2, hmb2⟩
      rcases matchClauseN_con_hit rfl hmb2 with ⟨m3, hm3, hand⟩
      rcases evalN_and_true_inv hand with ⟨m4, m5, hm4, hm5, hd, hrec⟩
      rcases evalN_global_inv hd with ⟨m4', hm4', dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
      rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, dp, db0, rfl, hds, hdp, hdb0⟩
      cases evalN_var_eq hds rfl; cases evalN_var_eq hdb0 rfl
      rcases evalN_con_inv hdp with ⟨_, _, pvs, hpvs, hpr⟩
      rcases evalListN_3_inv hpvs with ⟨_, _, _, _, _, _, p1, p2, p3, rfl, hp1, hp2, hp3⟩
      cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl; cases evalN_var_eq hp3 rfl
      injection hpr with hpr'; subst hpr'
      have hwf_proj : WFVal (Val.con "Proj" [sname, Val.int i, x]) :=
        wf_con3 hp (by decide) (by decide) hsn (hp.wf_int i) hx
      have hb0_de : TT.DefEq E Δ Γ (Val.con "Proj" [sname, Val.int i, x]) b0 :=
        ih.defeq (Nat.lt_of_lt_of_le
          (Nat.lt_trans hm4' (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)))) hm) hs hwf_proj (hbs b0 (List.Mem.head _)) hdbody
      rcases evalN_global_inv hrec with ⟨m5', hm5', rvs, rd, hrvs, hrlook, _, hrbody⟩
      rw [hp.l_projs_defeq_p] at hrlook; injection hrlook with hrd'; subst hrd'
      rcases evalListN_5_inv hrvs with ⟨_, _, _, _, _, _, _, _, _, _, r1, r2, r3, r4, r5, rfl, hr1, hr2, hr3, hr4, hr5⟩
      cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl
      cases evalN_var_eq hr4 rfl; cases evalN_var_eq hr5 rfl
      rcases evalN_int_add_inv hr3 with ⟨_, _, _, _, a1, a2, ha1, ha2, hadd⟩
      have ha1' := evalN_var_eq ha1 rfl; injection ha1' with ha1''; cases ha1''
      have ha2' := evalN_int_inv ha2; injection ha2' with ha2''; injection ha2'' with ha2'''; cases ha2'''
      subst hadd
      have hm5'lt : m5' < m :=
        Nat.lt_trans hm5' (Nat.lt_trans hm5 (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)))
      have hrest := ihm m5' hm5'lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm5'lt hm)) hs hsn hx (fun u hu => hbs u (List.Mem.tail _ hu)) hrbody
      intro j b hget
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        simpa using hb0_de
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hget
        have hres := hrest j' b hget
        have hidx : i + ((j' + 1 : Nat) : Int) = i + 1 + (j' : Int) := by omega
        rw [hidx]; exact hres

private theorem evalN_proj_pi_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {ty r : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwty : WFVal ty)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("ty", ty)] fn_proj_pi.body (Result.val r)) :
    ∃ d b, r = Val.con "Pi" [d, b] ∧ TT.DefEq E Δ Γ ty (Val.con "Pi" [d, b]) := by
  unfold fn_proj_pi at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m1, hm1, w, hw, hmatch⟩
  rcases evalN_global_inv hw with ⟨m2, hm2, wvs, wd, hwvs, hwlook, _, hwbody⟩
  rw [hp.l_whnf] at hwlook; injection hwlook with hwd'; subst hwd'
  rcases evalListN_2_inv hwvs with ⟨_, _, _, _, ws, wty, rfl, hws', hwty'⟩
  cases evalN_var_eq hws' rfl; cases evalN_var_eq hwty' rfl
  rcases evalN_matchE_inv hmatch with ⟨_, _, vw, hvw, hmw⟩
  cases evalN_var_eq hvw rfl
  cases hmw with
  | conHit _ _ _ _ _ _ _ pvargs _ peq plen hret =>
    rcases vargs_2 plen with ⟨d, b, rfl⟩; subst peq
    cases evalN_var_eq hret rfl
    exact ⟨d, b, rfl, ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm) hws hwty hwbody⟩
  | conMiss _ _ _ _ _ _ _ _ _ hmw2 => exact absurd hmw2 matchClauseN_nil_false

private theorem evalN_proj_args_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} (ih : CoreSound TT WFVal n) :
    ∀ {m : Nat}, m ≤ n → ∀ {E Δ : Val} {Γ : CtxData} {ctype res : Val} {args : List Val},
      WFVal (mkScope E Δ Γ) → WFVal ctype → (∀ a ∈ args, WFVal a) →
      EvalN p m [("s", mkScope E Δ Γ), ("ctype", ctype), ("args", encodeValList args)]
        fn_proj_args.body (Result.val res) →
      ProjArgsRel p TT.DefEq E Δ Γ ctype args res := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro hm E Δ Γ ctype res args hws hwct hwargs h
    unfold fn_proj_args at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨m1, hm1, va, hva, hma⟩
    cases evalN_var_eq hva rfl
    cases args with
    | nil =>
      rcases matchClauseN_con_hit rfl hma with ⟨_, _, hret⟩
      cases evalN_var_eq hret rfl
      exact ProjArgsRel.nil ctype
    | cons a rest =>
      rcases matchClauseN_con_miss (by decide) hma with ⟨m2, hm2, hma2⟩
      rcases matchClauseN_con_hit rfl hma2 with ⟨m3, hm3, hmpi_e⟩
      rcases evalN_matchE_inv hmpi_e with ⟨m4, hm4, vpi, hvpi, hmpi⟩
      rcases evalN_global_inv hvpi with ⟨m5, hm5, pvs, pd, hpvs, hplook, _, hpbody⟩
      rw [hp.l_proj_pi] at hplook; injection hplook with hpd'; subst hpd'
      rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
      cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
      have hm5lt : m5 < m := Nat.lt_trans hm5 (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)))
      rcases evalN_proj_pi_sound hp ih (Nat.le_of_lt (Nat.lt_of_lt_of_le hm5lt hm)) hws hwct hpbody
        with ⟨d, b, rfl, hpi_de⟩
      have hpi_wf : WFVal (Val.con "Pi" [d, b]) := hp.wf_eval hp.l_proj_pi (by simp) (wf_args2 hws hwct) hpbody
      have hb_wf : WFVal b := wf_mem1 hp hpi_wf
      have ha_wf : WFVal a := hwargs a (List.mem_cons_self ..)
      have hrest_wf : ∀ v ∈ rest, WFVal v := fun v hv => hwargs v (List.mem_cons_of_mem _ hv)
      rcases matchClauseN_con_hit rfl hmpi with ⟨m6, hm6, hrec⟩
      rcases evalN_global_inv hrec with ⟨m7, hm7, rvs, rd, hrvs, hrlook, _, hrbody⟩
      rw [hp.l_proj_args] at hrlook; injection hrlook with hrd'; subst hrd'
      rcases evalListN_3_inv hrvs with ⟨_, _, _, _, _, _, r1, r2, r3, rfl, hr1, hr2, hr3⟩
      cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr3 rfl
      rcases evalN_global_inv hr2 with ⟨_, _, ivs, id0, hivs, hilook, _, hibody⟩
      rw [hp.l_instantiate] at hilook; injection hilook with hid0'; subst hid0'
      rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
      cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl
      have hr2_wf : WFVal r2 := hp.wf_eval hp.l_instantiate (by simp) (wf_args2 hb_wf ha_wf) hibody
      have hm7lt : m7 < m :=
        Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1))))
      have hrest := ihm m7 hm7lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm7lt hm)) hws hr2_wf hrest_wf hrbody
      exact ProjArgsRel.cons hpi_de (evalN_to_eval hibody) hrest

private theorem evalN_eta_rec_expand_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} (ih : CoreSound TT WFVal n) :
    ∀ {m : Nat}, m ≤ n → ∀ {E Δ : Val} {Γ : CtxData} {c ls rem rty oty r other : Val} {rargs : List Val},
      WFVal (mkScope E Δ Γ) → WFVal c → WFVal ls → WFVal rty → WFVal oty → WFVal r → WFVal other →
      r = applyArgs (Val.con "Const" [c, ls]) rargs →
      EvalN p m
        [("s", mkScope E Δ Γ), ("c", c), ("ls", ls), ("rem", rem),
         ("rty", rty), ("oty", oty), ("r", r), ("other", other)]
        fn_eta_rec_expand_p.body (Result.val (Val.con "True" [])) →
      PiEtaRel p TT.DefEq E Δ Γ rty oty r other := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro hm E Δ Γ c ls rem rty oty r other rargs hws hwc hwls hwrty hwoty hwr hwo hr_eq h
    unfold fn_eta_rec_expand_p at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨m1, hm1, vc, hvc, hmc⟩
    cases hmc with
    | conHit m2 _ _ _ _ _ _ _ _ _ _ hbase => -- rem = 0
      rcases evalN_matchE_inv hbase with ⟨m3, hm3, vcs, hvcs, hmcs⟩
      rcases evalN_global_inv hvcs with ⟨m4, hm4, csvs, csd, hcsvs, hcslook, _, hcsbody⟩
      rw [hp.l_const_step] at hcslook; injection hcslook with hcsd'; subst hcsd'
      rcases evalListN_5_inv hcsvs with ⟨_, _, _, _, _, _, _, _, _, _, cs1, cs2, cs3, cs4, cs5, rfl, hcs1, hcs2, hcs3, hcs4, hcs5⟩
      cases evalN_var_eq hcs1 rfl; cases evalN_var_eq hcs2 rfl
      cases evalN_var_eq hcs3 rfl; cases evalN_var_eq hcs4 rfl
      rcases evalN_global_inv hcs5 with ⟨_, _, aavs, aad, haavs, haalook, _, haabody⟩
      rw [hp.l_app_args] at haalook; injection haalook with haad'; subst haad'
      rcases evalListN_1_inv haavs with ⟨_, _, aa1, rfl, haa1⟩; cases evalN_var_eq haa1 rfl
      rcases evalN_app_args_inv hp haabody with ⟨hd_r, rargs', rfl, hr_eq', hnot_r⟩
      have hr_inj := applyArgs_inj hnot_r (fun _ _ hc => by simp at hc) (hr_eq'.symm.trans hr_eq)
      rcases hr_inj with ⟨hhdr, hrargs_eq⟩; subst hhdr; subst hrargs_eq
      cases hmcs with
      | conHit m5 _ _ _ _ _ _ svargs _ seq slen hde =>
        rcases vargs_1 slen with ⟨rred, rfl⟩; subst seq
        have hwf_rargs : ∀ a ∈ rargs', WFVal a := (wf_applyArgs_inv hp (hr_eq ▸ hwr)).2
        have hm4le : m4 ≤ n :=
          Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1))) hm)
        rcases evalN_const_step_sound hp ih hm4le hws hwc hwls hwf_rargs hcsbody with ⟨hr_red, hwf_rred⟩
        rcases evalN_global_inv hde with ⟨m6, hm6, dvs, dd, hdvs, hdlook, _, hdbody⟩
        rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
        rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1, hd2, hd3⟩
        cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd2 rfl; cases evalN_var_eq hd3 rfl
        have hm6lt : m6 < n :=
          Nat.lt_of_lt_of_le
            (Nat.lt_trans hm6 (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1)))) hm
        have hred_o : TT.DefEq E Δ Γ rred other := ih.defeq hm6lt hws hwf_rred hwo hdbody
        rw [hr_eq]
        exact PiEtaRel.base (TT.defeq_trans hr_red hred_o)
      | conMiss _ _ _ _ _ _ _ _ _ hmcs2 =>
        cases hmcs2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
          rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
        | conMiss _ _ _ _ _ _ _ _ _ hmcs3 => exact absurd hmcs3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
      cases hmc2 with
      | conHit m2 _ _ _ _ _ _ _ _ _ _ hstep => -- rem ≠ 0
        have hm2lt : m2 < m := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        rcases evalN_matchE_inv hstep with ⟨m3, hm3, vwr, hvwr, hmwr⟩
        rcases evalN_global_inv hvwr with ⟨m4, hm4, wrvs, wrd, hwrvs, hwrlook, _, hwrbody⟩
        rw [hp.l_whnf] at hwrlook; injection hwrlook with hwrd'; subst hwrd'
        rcases evalListN_2_inv hwrvs with ⟨_, _, _, _, wr1, wr2, rfl, hwr1, hwr2⟩
        cases evalN_var_eq hwr1 rfl; cases evalN_var_eq hwr2 rfl
        cases hmwr with
        | conHit m5 _ _ _ _ _ _ prvargs _ preq prlen hmo =>
          rcases vargs_2 prlen with ⟨dr, br, rfl⟩; subst preq
          have hrty_pi : TT.DefEq E Δ Γ rty (Val.con "Pi" [dr, br]) :=
            ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm4 (Nat.lt_trans hm3 hm2lt)) hm) hws hwrty hwrbody
          have hwr_wf : WFVal (Val.con "Pi" [dr, br]) :=
            hp.wf_eval hp.l_whnf (by simp) (wf_args2 hws hwrty) hwrbody
          have hwdr : WFVal dr := wf_mem0 hp hwr_wf
          have hwbr : WFVal br := wf_mem1 hp hwr_wf
          rcases evalN_matchE_inv hmo with ⟨m6, hm6, vwo, hvwo, hmwo⟩
          rcases evalN_global_inv hvwo with ⟨m7, hm7, wovs, wod, hwovs, hwolook, _, hwobody⟩
          rw [hp.l_whnf] at hwolook; injection hwolook with hwod'; subst hwod'
          rcases evalListN_2_inv hwovs with ⟨_, _, _, _, wo1, wo2, rfl, hwo1, hwo2⟩
          cases evalN_var_eq hwo1 rfl; cases evalN_var_eq hwo2 rfl
          cases hmwo with
          | conHit m8 _ _ _ _ _ _ povargs _ poeq polen hand =>
            rcases vargs_2 polen with ⟨do0, bo0, rfl⟩; subst poeq
            have hoty_pi : TT.DefEq E Δ Γ oty (Val.con "Pi" [do0, bo0]) :=
              ih.whnf (Nat.lt_of_lt_of_le
                (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hm2lt)))) hm)
                hws hwoty hwobody
            have hwo_wf : WFVal (Val.con "Pi" [do0, bo0]) :=
              hp.wf_eval hp.l_whnf (by simp) (wf_args2 hws hwoty) hwobody
            have hwdo : WFVal do0 := wf_mem0 hp hwo_wf
            have hwbo : WFVal bo0 := wf_mem1 hp hwo_wf
            rcases evalN_and_true_inv hand with ⟨m9, m10, hm9, hm10, hde_dom, hletk⟩
            rcases evalN_global_inv hde_dom with ⟨m9', hm9', dvs, dd, hdvs, hdlook, _, hdbody⟩
            rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
            rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, d1, d2, d3, rfl, hd1, hd2, hd3⟩
            cases evalN_var_eq hd1 rfl; cases evalN_var_eq hd2 rfl; cases evalN_var_eq hd3 rfl
            have hm8lt : m8 < m :=
              Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm6 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 hm2lt)))
            have hdom_eq : TT.DefEq E Δ Γ dr do0 :=
              ih.defeq (Nat.lt_of_lt_of_le (Nat.lt_trans hm9' (Nat.lt_trans hm9 hm8lt)) hm) hws hwdr hwdo hdbody
            -- let* ((k (scope-depth s)) (inner (scope-push s (LocalDecl dr))) (fv (FVar k)))
            rcases evalN_letE_inv hletk with ⟨m11, hm11, kv, hkv, hlet_in⟩
            rcases evalN_global_inv hkv with ⟨_, _, dkvs, dkd, hdkvs, hdklook, _, hdkbody⟩
            rw [hp.l_scope_depth] at hdklook; injection hdklook with hdkd'; subst hdkd'
            rcases evalListN_1_inv hdkvs with ⟨_, _, dk1, rfl, hdk1⟩; cases evalN_var_eq hdk1 rfl
            cases evalN_scope_depth_inv hdkbody
            rcases evalN_letE_inv hlet_in with ⟨m12, hm12, innerV, hinnerV, hlet_fv⟩
            rcases evalN_global_inv hinnerV with ⟨_, _, pvs, pd, hpvs, hplook, _, hpbody⟩
            rw [hp.l_scope_push] at hplook; injection hplook with hpd'; subst hpd'
            rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
            cases evalN_var_eq hp1 rfl
            rcases evalN_con_inv hp2 with ⟨_, _, ldvs, hldvs, hldr⟩
            rcases evalListN_1_inv hldvs with ⟨_, _, ld1, rfl, hld1⟩; cases evalN_var_eq hld1 rfl
            injection hldr with hldr'; subst hldr'
            cases evalN_scope_push_inv hpbody
            rcases evalN_letE_inv hlet_fv with ⟨m13, hm13, fvV, hfvV, hrec⟩
            rcases evalN_con_inv hfvV with ⟨_, _, fvvs, hfvvs, hfvr⟩
            rcases evalListN_1_inv hfvvs with ⟨_, _, fv1, rfl, hfv1⟩; cases evalN_var_eq hfv1 rfl
            injection hfvr with hfvr'; subst hfvr'
            rcases evalN_global_inv hrec with ⟨m14, hm14, rvs, rd, hrvs, hrlook, _, hrbody⟩
            rw [hp.l_eta_rec_expand_p] at hrlook; injection hrlook with hrd'; subst hrd'
            rcases evalListN_cons_inv hrvs with ⟨_, _, r1, rest1, rfl, hr1, hrest1⟩
            rcases evalListN_7_inv hrest1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
              r2, r3, r4, r5, r6, r7, r8, rfl, hr2, hr3, hr4, hr5, hr6, hr7, hr8⟩
            cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl; cases evalN_var_eq hr3 rfl
            rcases evalN_global_inv hr5 with ⟨_, _, ob1vs, ob1d, hob1vs, hob1look, _, hob1body⟩
            rw [hp.l_open_body] at hob1look; injection hob1look with hob1d'; subst hob1d'
            rcases evalListN_2_inv hob1vs with ⟨_, _, _, _, ob1_1, ob1_2, rfl, hob1_1, hob1_2⟩
            cases evalN_var_eq hob1_1 rfl; cases evalN_var_eq hob1_2 rfl
            rcases evalN_global_inv hr6 with ⟨_, _, ob2vs, ob2d, hob2vs, hob2look, _, hob2body⟩
            rw [hp.l_open_body] at hob2look; injection hob2look with hob2d'; subst hob2d'
            rcases evalListN_2_inv hob2vs with ⟨_, _, _, _, ob2_1, ob2_2, rfl, hob2_1, hob2_2⟩
            cases evalN_var_eq hob2_1 rfl; cases evalN_var_eq hob2_2 rfl
            rcases evalN_con_inv hr7 with ⟨_, _, arvs, harvs, harr⟩
            rcases evalListN_2_inv harvs with ⟨_, _, _, _, ar1, ar2, rfl, har1, har2⟩
            cases evalN_var_eq har1 rfl; cases evalN_var_eq har2 rfl
            injection harr with harr'; subst harr'
            rcases evalN_con_inv hr8 with ⟨_, _, aovs, haovs, haor⟩
            rcases evalListN_2_inv haovs with ⟨_, _, _, _, ao1, ao2, rfl, hao1, hao2⟩
            cases evalN_var_eq hao1 rfl; cases evalN_var_eq hao2 rfl
            injection haor with haor'; subst haor'
            have hwf_in : WFVal (mkScope E Δ (Γ.push (Val.con "LocalDecl" [dr]))) :=
              wf_scope_push hp hws (wf_con1 hp (by decide) (by decide) hwdr)
            have hwf_fv : WFVal (Val.con "FVar" [Val.int Γ.depth]) :=
              wf_con1 hp (by decide) (by decide) (hp.wf_int Γ.depth)
            have hwf_ob1 : WFVal r5 :=
              hp.wf_eval hp.l_open_body (by simp) (wf_args2 hwbr (hp.wf_int Γ.depth)) hob1body
            have hwf_ob2 : WFVal r6 :=
              hp.wf_eval hp.l_open_body (by simp) (wf_args2 hwbo (hp.wf_int Γ.depth)) hob2body
            have hwf_rfv : WFVal (Val.con "App" [r, Val.con "FVar" [Val.int Γ.depth]]) :=
              wf_con2 hp (by decide) (by decide) hwr hwf_fv
            have hwf_ofv : WFVal (Val.con "App" [other, Val.con "FVar" [Val.int Γ.depth]]) :=
              wf_con2 hp (by decide) (by decide) hwo hwf_fv
            have hrfv_eq : Val.con "App" [r, Val.con "FVar" [Val.int Γ.depth]] =
                applyArgs (Val.con "Const" [c, ls]) (rargs ++ [Val.con "FVar" [Val.int Γ.depth]]) := by
              rw [hr_eq]; simp [applyArgs_append, applyArgs]
            have hm14lt : m14 < m :=
              Nat.lt_trans hm14 (Nat.lt_trans hm13 (Nat.lt_trans hm12 (Nat.lt_trans hm11 (Nat.lt_trans hm10 hm8lt))))
            have hrec_rel := ihm m14 hm14lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm14lt hm))
              hwf_in hwc hwls hwf_ob1 hwf_ob2 hwf_rfv hwf_ofv hrfv_eq hrbody
            exact PiEtaRel.step hrty_pi hoty_pi hdom_eq (evalN_to_eval hob1body) (evalN_to_eval hob2body) hrec_rel
          | conMiss _ _ _ _ _ _ _ _ _ hmwo2 =>
            rcases matchClauseN_default_inv hmwo2 with ⟨_, _, hfalse⟩
            rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
        | conMiss _ _ _ _ _ _ _ _ _ hmwr2 =>
          rcases matchClauseN_default_inv hmwr2 with ⟨_, _, hfalse⟩
          rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
      | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false

private theorem evalN_eta_rec_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {r other : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwr : WFVal r) (hwo : WFVal other)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("r", r), ("other", other)]
      fn_eta_rec_p.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ r other := by
  unfold fn_eta_rec_p at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vh, hvh, hmh⟩
  rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_app_head] at hhlook; injection hhlook with hhd'; subst hhd'
  rcases evalListN_1_inv hhvs with ⟨_, _, h1, rfl, hh1⟩; cases evalN_var_eq hh1 rfl
  rcases evalN_app_head_exists hp hhbody with ⟨rargs, hr_eq, _⟩
  cases hmh with
  | conHit m2 _ _ _ _ _ _ cvargs _ ceq clen hlk =>
    rcases vargs_2 clen with ⟨c, ls, rfl⟩; subst ceq
    rcases evalN_matchE_inv hlk with ⟨m3, hm3, _, _, hmk⟩
    cases hmk with
    | conHit m4 _ _ _ _ _ _ kvargs _ keq klen hsome =>
      rcases vargs_1 klen with ⟨k, rfl⟩; subst keq
      rcases evalN_matchE_inv hsome with ⟨m5, hm5, _, _, hmk'⟩
      cases hmk' with
      | conHit m6 _ _ _ _ _ _ rvargs _ req rlen hif1 =>
        rcases vargs_7 rlen with ⟨induct, np, nidx, nmot, nmin, rules, kflag, rfl⟩; subst req
        rcases evalN_matchE_inv hif1 with ⟨m7, hm7, _, _, hmif1⟩
        cases hmif1 with
        | conHit m8 _ _ _ _ _ _ _ _ _ _ hlk2 =>
          rcases evalN_matchE_inv hlk2 with ⟨m9, hm9, _, _, hmik⟩
          cases hmik with
          | conHit m10 _ _ _ _ _ _ ikvargs _ ikeq iklen hif2 =>
            rcases vargs_1 iklen with ⟨ik, rfl⟩; subst ikeq
            rcases evalN_matchE_inv hif2 with ⟨m11, hm11, _, _, hmif2⟩
            cases hmif2 with
            | conHit m12 _ _ _ _ _ _ _ _ _ _ hlet_mi =>
              rcases evalN_letE_inv hlet_mi with ⟨m13, hm13, miV, _, hlet_cur⟩
              rcases evalN_letE_inv hlet_cur with ⟨m14, hm14, curV, _, hif3⟩
              rcases evalN_matchE_inv hif3 with ⟨m15, hm15, _, _, hmif3⟩
              cases hmif3 with
              | conHit m16 _ _ _ _ _ _ _ _ _ _ hexp =>
                rcases evalN_global_inv hexp with ⟨m17, hm17, evs, ed, hevs, helook, _, hebody⟩
                rw [hp.l_eta_rec_expand_p] at helook; injection helook with hed'; subst hed'
                rcases evalListN_cons_inv hevs with ⟨me_rest, hme_rest, e1, rest1, rfl, he1, hrest1⟩
                rcases evalListN_7_inv hrest1 with ⟨_, _, _, me5, me6, _, _, _, _, _, hme5, hme6, _, _,
                  e2, e3, e4, rty, oty, e7, e8, rfl, he2, he3, he4, hrty, hoty, he7, he8⟩
                cases evalN_var_eq he1 rfl; cases evalN_var_eq he2 rfl; cases evalN_var_eq he3 rfl
                cases evalN_var_eq he7 rfl; cases evalN_var_eq he8 rfl
                have hm17lt : m17 < n :=
                  Nat.lt_of_lt_of_le
                    (Nat.lt_trans hm17 (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans hm15 (Nat.lt_trans hm14 (Nat.lt_trans hm13
                        (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm11
                          (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm9
                            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm7
                              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5
                                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3
                                  (Nat.lt_trans (Nat.lt_succ_self _) hm1)))))))))))))))) hm
                rcases evalN_global_inv hrty with ⟨mr, hmr, irvs, ird, hirvs, hirlook, _, hirbody⟩
                rw [hp.l_infer] at hirlook; injection hirlook with hird'; subst hird'
                rcases evalListN_2_inv hirvs with ⟨_, _, _, _, ir1, ir2, rfl, hir1, hir2⟩
                cases evalN_var_eq hir1 rfl; cases evalN_var_eq hir2 rfl
                rcases evalN_global_inv hoty with ⟨mo, hmo, iovs, iod, hiovs, hiolook, _, hiobody⟩
                rw [hp.l_infer] at hiolook; injection hiolook with hiod'; subst hiod'
                rcases evalListN_2_inv hiovs with ⟨_, _, _, _, io1, io2, rfl, hio1, hio2⟩
                cases evalN_var_eq hio1 rfl; cases evalN_var_eq hio2 rfl
                have hr_ty : TT.HasType E Δ Γ r rty :=
                  ih.infer (Nat.lt_trans hmr (Nat.lt_trans hme5 (Nat.lt_trans hme_rest hm17lt))) hws hwr hirbody
                have ho_ty : TT.HasType E Δ Γ other oty :=
                  ih.infer (Nat.lt_trans hmo (Nat.lt_trans hme6 (Nat.lt_trans hme_rest hm17lt))) hws hwo hiobody
                have hwf_rty : WFVal rty := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwr) hirbody
                have hwf_oty : WFVal oty := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwo) hiobody
                have hwf_hd : WFVal (Val.con "Const" [c, ls]) := (wf_applyArgs_inv hp (hr_eq ▸ hwr)).1
                have hpi := evalN_eta_rec_expand_sound hp ih (Nat.le_of_lt hm17lt)
                  hws (wf_mem0 hp hwf_hd) (wf_mem1 hp hwf_hd) hwf_rty hwf_oty hwr hwo hr_eq hebody
                exact TT.c_eta_pi hr_ty ho_ty hpi
              | conMiss _ _ _ _ _ _ _ _ _ hmif3' =>
                cases hmif3' with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
                  rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
                | conMiss _ _ _ _ _ _ _ _ _ hmif3'' => exact absurd hmif3'' matchClauseN_nil_false
            | conMiss _ _ _ _ _ _ _ _ _ hmif2' =>
              cases hmif2' with
              | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
                rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
              | conMiss _ _ _ _ _ _ _ _ _ hmif2'' => exact absurd hmif2'' matchClauseN_nil_false
          | conMiss _ _ _ _ _ _ _ _ _ hmik2 =>
            cases hmik2 with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
              rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
            | conMiss _ _ _ _ _ _ _ _ _ hmik3 => exact absurd hmik3 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmif1' =>
          cases hmif1' with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
            rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
          | conMiss _ _ _ _ _ _ _ _ _ hmif1'' => exact absurd hmif1'' matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmk2 =>
        rcases matchClauseN_default_inv hmk2 with ⟨_, _, hfalse⟩
        rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hmk2 =>
      cases hmk2 with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
        rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
      | conMiss _ _ _ _ _ _ _ _ _ hmk3 => exact absurd hmk3 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
    rcases matchClauseN_default_inv hmh2 with ⟨_, _, hfalse⟩
    rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr

private theorem evalN_eta_struct_partial_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} (ih : CoreSound TT WFVal n) :
    ∀ {m : Nat}, m ≤ n → ∀ {E Δ : Val} {Γ : CtxData} {sname c ls ty x : Val}
      {np nf rem : Int} {targs : List Val},
      WFVal (mkScope E Δ Γ) → WFVal sname → WFVal ty → WFVal x →
      WFVal (applyArgs (Val.con "Const" [c, ls]) targs) →
      0 ≤ rem → (targs.length : Int) + rem = np + nf →
      EvalN p m
        [("s", mkScope E Δ Γ), ("sname", sname), ("np", Val.int np), ("rem", Val.int rem),
         ("ty", ty), ("x", x), ("t", applyArgs (Val.con "Const" [c, ls]) targs)]
        fn_eta_struct_partial_p.body (Result.val (Val.con "True" [])) →
      EtaStructPartialRel p TT.DefEq E Δ sname c ls np nf Γ ty x targs := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro hm E Δ Γ sname c ls ty x np nf rem targs hws hwsn hwty hwx hwt hrem_nn hlen_sum h
    unfold fn_eta_struct_partial_p at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨m1, hm1, vc, hvc, hmc⟩
    rcases evalN_prim_inv hvc with ⟨_, _, pvs, hpvs, hprim⟩
    rcases evalListN_2_inv hpvs with ⟨_, _, _, _, v1, v2, rfl, h1, h2⟩
    cases evalN_var_eq h1 rfl
    have hv2 := evalN_int_inv h2; injection hv2 with hv2'; subst hv2'
    simp only [evalPrim, Result.val.injEq] at hprim; subst hprim
    by_cases hrem0 : rem = 0
    · subst hrem0
      simp only [beq_self_eq_true, boolVal] at hmc
      rcases matchClauseN_con_hit rfl hmc with ⟨m2, hm2, hprojs⟩
      rcases evalN_global_inv hprojs with ⟨m3, hm3, prvs, prd, hprvs, hprlook, _, hprbody⟩
      rw [hp.l_projs_defeq_p] at hprlook; injection hprlook with hprd'; subst hprd'
      rcases evalListN_5_inv hprvs with ⟨_, _, _, _, _, _, _, _, _, _, p1, p2, p3, p4, p5, rfl, hp1, hp2, hp3, hp4, hp5⟩
      cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl; cases evalN_var_eq hp4 rfl
      have hp3' := evalN_int_inv hp3; injection hp3' with hp3''; subst hp3''
      rcases evalN_global_inv hp5 with ⟨_, _, drvs, drd, hdrvs, hdrlook, _, hdrbody⟩
      rw [hp.l_drop] at hdrlook; injection hdrlook with hdrd'; subst hdrd'
      rcases evalListN_2_inv hdrvs with ⟨_, _, _, _, dr1, dr2, rfl, hdr1, hdr2⟩
      cases evalN_var_eq hdr1 rfl
      rcases evalN_global_inv hdr2 with ⟨_, _, aavs, aad, haavs, haalook, _, haabody⟩
      rw [hp.l_app_args] at haalook; injection haalook with haad'; subst haad'
      rcases evalListN_1_inv haavs with ⟨_, _, aa1, rfl, haa1⟩; cases evalN_var_eq haa1 rfl
      rcases evalN_app_args_inv hp haabody with ⟨hd_t, targs', rfl, ht_eq', hnot_t⟩
      have ht_inj := applyArgs_inj hnot_t (fun _ _ hc => by simp at hc) ht_eq'.symm
      rcases ht_inj with ⟨_, rfl⟩
      have hdr_eq := evalN_drop_inv hp hdrbody; subst hdr_eq
      have hargs_wf : ∀ a ∈ targs', WFVal a := (wf_applyArgs_inv hp hwt).2
      have hproj_all := evalN_projs_defeq_sound hp ih
        (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)) hm))
        hws hwsn hwx (wf_dropList hargs_wf) hprbody
      refine EtaStructPartialRel.zero (by omega) ?_
      intro j b hget; simpa using hproj_all j b hget
    · have hbeq : (rem == 0) = false := beq_false_of_ne hrem0
      simp only [hbeq, boolVal] at hmc
      rcases matchClauseN_con_miss (by decide) hmc with ⟨m2, hm2, hmc2⟩
      rcases matchClauseN_con_hit rfl hmc2 with ⟨m3, hm3, hstep⟩
      have hm3lt : m3 < m := Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)
      rcases evalN_matchE_inv hstep with ⟨m4, hm4, vw, hvw, hmw⟩
      rcases evalN_global_inv hvw with ⟨m5, hm5, wvs, wd, hwvs, hwlook, _, hwbody⟩
      rw [hp.l_whnf] at hwlook; injection hwlook with hwd'; subst hwd'
      rcases evalListN_2_inv hwvs with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
      cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
      cases hmw with
      | conHit m6 _ _ _ _ _ _ pvargs _ peq plen hletk =>
        rcases vargs_2 plen with ⟨d, b, rfl⟩; subst peq
        have hty_pi : TT.DefEq E Δ Γ ty (Val.con "Pi" [d, b]) :=
          ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm5 (Nat.lt_trans hm4 hm3lt)) hm) hws hwty hwbody
        have hw_wf : WFVal (Val.con "Pi" [d, b]) := hp.wf_eval hp.l_whnf (by simp) (wf_args2 hws hwty) hwbody
        have hwd : WFVal d := wf_mem0 hp hw_wf
        have hwb : WFVal b := wf_mem1 hp hw_wf
        rcases evalN_letE_inv hletk with ⟨m7, hm7, kv, hkv, hlet_in⟩
        rcases evalN_global_inv hkv with ⟨_, _, dkvs, dkd, hdkvs, hdklook, _, hdkbody⟩
        rw [hp.l_scope_depth] at hdklook; injection hdklook with hdkd'; subst hdkd'
        rcases evalListN_1_inv hdkvs with ⟨_, _, dk1, rfl, hdk1⟩; cases evalN_var_eq hdk1 rfl
        cases evalN_scope_depth_inv hdkbody
        rcases evalN_letE_inv hlet_in with ⟨m8, hm8, innerV, hinnerV, hlet_fv⟩
        rcases evalN_global_inv hinnerV with ⟨_, _, pvs, pd, hpvs, hplook, _, hpbody⟩
        rw [hp.l_scope_push] at hplook; injection hplook with hpd'; subst hpd'
        rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
        cases evalN_var_eq hp1 rfl
        rcases evalN_con_inv hp2 with ⟨_, _, ldvs, hldvs, hldr⟩
        rcases evalListN_1_inv hldvs with ⟨_, _, ld1, rfl, hld1⟩; cases evalN_var_eq hld1 rfl
        injection hldr with hldr'; subst hldr'
        cases evalN_scope_push_inv hpbody
        rcases evalN_letE_inv hlet_fv with ⟨m9, hm9, fvV, hfvV, hrec⟩
        rcases evalN_con_inv hfvV with ⟨_, _, fvvs, hfvvs, hfvr⟩
        rcases evalListN_1_inv hfvvs with ⟨_, _, fv1, rfl, hfv1⟩; cases evalN_var_eq hfv1 rfl
        injection hfvr with hfvr'; subst hfvr'
        rcases evalN_global_inv hrec with ⟨m10, hm10, rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [hp.l_eta_struct_partial_p] at hrlook; injection hrlook with hrd'; subst hrd'
        rcases evalListN_7_inv hrvs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
          r1, r2, r3, r4, r5, r6, r7, rfl, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩
        cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl; cases evalN_var_eq hr3 rfl
        rcases evalN_int_sub_inv hr4 with ⟨_, _, _, _, s1, s2, hs1, hs2, hsub⟩
        have hs1' := evalN_var_eq hs1 rfl; injection hs1' with hs1''; cases hs1''
        have hs2' := evalN_int_inv hs2; injection hs2' with hs2''; injection hs2'' with hs2'''; cases hs2'''
        subst hsub
        rcases evalN_global_inv hr5 with ⟨_, _, obvs, obd, hobvs, hoblook, _, hobbody⟩
        rw [hp.l_open_body] at hoblook; injection hoblook with hobd'; subst hobd'
        rcases evalListN_2_inv hobvs with ⟨_, _, _, _, ob1, ob2, rfl, hob1, hob2⟩
        cases evalN_var_eq hob1 rfl; cases evalN_var_eq hob2 rfl
        rcases evalN_con_inv hr6 with ⟨_, _, axvs, haxvs, haxr⟩
        rcases evalListN_2_inv haxvs with ⟨_, _, _, _, ax1, ax2, rfl, hax1, hax2⟩
        cases evalN_var_eq hax1 rfl; cases evalN_var_eq hax2 rfl
        injection haxr with haxr'; subst haxr'
        rcases evalN_con_inv hr7 with ⟨_, _, atvs, hatvs, hatr⟩
        rcases evalListN_2_inv hatvs with ⟨_, _, _, _, at1, at2, rfl, hat1, hat2⟩
        cases evalN_var_eq hat1 rfl; cases evalN_var_eq hat2 rfl
        injection hatr with hatr'; subst hatr'
        have hwf_in : WFVal (mkScope E Δ (Γ.push (Val.con "LocalDecl" [d]))) :=
          wf_scope_push hp hws (wf_con1 hp (by decide) (by decide) hwd)
        have hwf_fv : WFVal (Val.con "FVar" [Val.int Γ.depth]) :=
          wf_con1 hp (by decide) (by decide) (hp.wf_int Γ.depth)
        have hwf_ob : WFVal r5 :=
          hp.wf_eval hp.l_open_body (by simp) (wf_args2 hwb (hp.wf_int Γ.depth)) hobbody
        have hwf_xfv : WFVal (Val.con "App" [x, Val.con "FVar" [Val.int Γ.depth]]) :=
          wf_con2 hp (by decide) (by decide) hwx hwf_fv
        have htfv_eq : Val.con "App" [applyArgs (Val.con "Const" [c, ls]) targs, Val.con "FVar" [Val.int Γ.depth]] =
            applyArgs (Val.con "Const" [c, ls]) (targs ++ [Val.con "FVar" [Val.int Γ.depth]]) := by
          simp [applyArgs_append, applyArgs]
        have hwf_tfv : WFVal (applyArgs (Val.con "Const" [c, ls]) (targs ++ [Val.con "FVar" [Val.int Γ.depth]])) := by
          rw [← htfv_eq]; exact wf_con2 hp (by decide) (by decide) hwt hwf_fv
        rw [htfv_eq] at hrbody
        have hm10lt : m10 < m :=
          Nat.lt_trans hm10 (Nat.lt_trans hm9 (Nat.lt_trans hm8 (Nat.lt_trans hm7
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm4 hm3lt)))))
        have hrec_rel := ihm m10 hm10lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm10lt hm)) (nf := nf)
          hwf_in hwsn hwf_ob hwf_xfv hwf_tfv (by omega) (by simp; omega) hrbody
        exact EtaStructPartialRel.step (by omega) hty_pi (evalN_to_eval hobbody) hrec_rel
      | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
        rcases matchClauseN_default_inv hmw2 with ⟨_, _, hfalse⟩
        rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr

private theorem evalN_eta_struct_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {x t : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwx : WFVal x) (hwt : WFVal t)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("x", x), ("t", t)]
      fn_eta_struct_p.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ x t := by
  unfold fn_eta_struct_p at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vh, hvh, hmh⟩
  rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_app_head] at hhlook; injection hhlook with hhd'; subst hhd'
  rcases evalListN_1_inv hhvs with ⟨_, _, h1, rfl, hh1⟩; cases evalN_var_eq hh1 rfl
  cases hmh with
  | conHit m2 _ _ _ _ _ _ cvargs _ ceq clen hlk =>
    rcases vargs_2 clen with ⟨c, ls, rfl⟩; subst ceq
    rcases evalN_matchE_inv hlk with ⟨m3, hm3, vk, hvk, hmk⟩
    rcases evalN_global_inv hvk with ⟨_, _, kvs, kd, hkvs, hklook, _, hkbody⟩
    rw [hp.l_lookup_kind] at hklook; injection hklook with hkd'; subst hkd'
    rcases evalListN_2_inv hkvs with ⟨_, _, _, _, k1, k2, rfl, hk1, hk2⟩
    rcases evalN_global_inv hk1 with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
    rw [hp.l_scope_env] at hslook; injection hslook with hsd'; subst hsd'
    rcases evalListN_1_inv hsvs with ⟨_, _, s1, rfl, hs1⟩; cases evalN_var_eq hs1 rfl
    cases evalN_scope_env_inv hsbody; cases evalN_var_eq hk2 rfl
    cases hmk with
    | conHit m4 _ _ _ _ _ _ kvargs _ keq klen hsome =>
      rcases vargs_1 klen with ⟨k, rfl⟩; subst keq
      rcases evalN_matchE_inv hsome with ⟨m5, hm5, vk', hvk', hmk'⟩
      cases evalN_var_eq hvk' rfl
      cases hmk' with
      | conHit m6 _ _ _ _ _ _ ctorvs _ ctoreq ctorlen hlet_args =>
        rcases vargs_4 ctorlen with ⟨sname, cidx, npv, nfv, rfl⟩; subst ctoreq
        rcases evalN_letE_inv hlet_args with ⟨m7, hm7, argsV, hargsV, hlet_cur⟩
        rcases evalN_global_inv hargsV with ⟨_, _, avs, ad, havs, halook, _, habody⟩
        rw [hp.l_app_args] at halook; injection halook with had'; subst had'
        rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
        rcases evalN_app_args_inv hp habody with ⟨hd_t, args, rfl, ht_eq, hnot_t⟩
        have hhd_t : Val.con "Const" [c, ls] = hd_t := by
          rw [ht_eq] at hhbody; exact evalN_app_head_unique hp hnot_t hhbody
        subst hhd_t
        rcases evalN_letE_inv hlet_cur with ⟨m7a, hm7a, curV, hcurV, hlet_tot⟩
        rcases evalN_global_inv hcurV with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
        rw [hp.l_length] at hllook; injection hllook with hld'; subst hld'
        rcases evalListN_1_inv hlvs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
        rcases evalN_length_inv hp hlbody with ⟨args', ha_eq, hcur_eq⟩
        cases encodeValList_inj ha_eq; subst hcur_eq
        rcases evalN_letE_inv hlet_tot with ⟨m7b, hm7b, totV, htotV, hsl⟩
        rcases evalN_int_add_inv htotV with ⟨_, _, _, _, np, nf, hnp, hnf, htot_eq⟩
        cases evalN_var_eq hnp rfl; cases evalN_var_eq hnf rfl; subst htot_eq
        rcases evalN_matchE_inv hsl with ⟨m8, hm8, vsl, hvsl, hmsl⟩
        rcases evalN_global_inv hvsl with ⟨_, _, slvs, sld, hslvs, hsllook, _, hslbody⟩
        rw [hp.l_structure_like_p] at hsllook; injection hsllook with hsld'; subst hsld'
        rcases evalListN_2_inv hslvs with ⟨_, _, _, _, sl1, sl2, rfl, hsl1, hsl2⟩
        rcases evalN_global_inv hsl1 with ⟨_, _, evs, ed, hevs, helook, _, hebody⟩
        rw [hp.l_scope_env] at helook; injection helook with hed'; subst hed'
        rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩; cases evalN_var_eq he1 rfl
        cases evalN_scope_env_inv hebody; cases evalN_var_eq hsl2 rfl
        have ⟨hhd_wf, hargs_wf⟩ := wf_applyArgs_inv hp (ht_eq ▸ hwt)
        have hk_wf := hp.wf_eval hp.l_lookup_kind (by simp) (wf_args2 (wf_mem0 hp hws) (wf_mem0 hp hhd_wf)) hkbody
        have hsname_wf : WFVal sname := wf_mem0 hp (wf_mem0 hp hk_wf)
        have hm8lt : m8 < n :=
          Nat.lt_of_lt_of_le
            (Nat.lt_trans hm8 (Nat.lt_trans hm7b (Nat.lt_trans hm7a (Nat.lt_trans hm7
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5
                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3
                  (Nat.lt_trans (Nat.lt_succ_self _) hm1))))))))) hm
        cases hmsl with
        | conHit m9 _ _ _ _ _ _ pvargs _ peq plen hpair =>
          rcases vargs_1 plen with ⟨pair, rfl⟩; subst peq
          rcases evalN_matchE_inv hpair with ⟨m9a, hm9a, vp, hvp, hmp⟩
          cases evalN_var_eq hvp rfl
          cases hmp with
          | conHit m9b _ _ _ _ _ _ mkvargs _ mkeq mklen hv32m =>
            rcases vargs_2 mklen with ⟨ind, cinfo, rfl⟩; subst mkeq
            rcases evalN_matchE_inv hv32m with ⟨m9c, hm9c, vv32, hvv32, hmv32⟩
            rcases evalN_global_inv hvv32 with ⟨_, _, v32vs, v32d, hv32vs, hv32look, _, hv32body⟩
            rw [hp.l_inductive_v32_p] at hv32look; injection hv32look with hv32d'; subst hv32d'
            rcases evalListN_1_inv hv32vs with ⟨_, _, v32_1, rfl, hv32_1⟩; cases evalN_var_eq hv32_1 rfl
            have hm9clt : m9c < n :=
              Nat.lt_trans hm9c (Nat.lt_trans (Nat.lt_succ_self _)
                (Nat.lt_trans hm9a (Nat.lt_trans (Nat.lt_succ_self _) hm8lt)))
            cases hmv32 with
            | conHit m10 _ _ _ _ _ _ bv32 _ bv32eq bv32len hcond => -- format 3.2.0
              rw [vargs_0 bv32len] at bv32eq; subst bv32eq
              rcases evalN_matchE_inv hcond with ⟨m10a, hm10a, veq_c, hveq_c, hmeq_c⟩
              cases hmeq_c with
              | conHit m10b _ _ _ _ _ _ beqv _ beqeq beqlen hletty => -- cur = total
                rw [vargs_0 beqlen] at beqeq; subst beqeq
                rcases evalN_int_eq_true_inv hveq_c with ⟨_, _, _, _, c1, c2, hc1, hc2, hl_eq⟩
                have hc1' := evalN_var_eq hc1 rfl; injection hc1' with hc1''; cases hc1''
                have hc2' := evalN_var_eq hc2 rfl; injection hc2' with hc2''; cases hc2''
                rcases evalN_letE_inv hletty with ⟨m11, hm11, ty, hty, hand3⟩
                have hm11lt : m11 < n :=
                  Nat.lt_trans hm11 (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans hm10a (Nat.lt_trans (Nat.lt_succ_self _) hm9clt)))
                rcases evalN_global_inv hty with ⟨m12, hm12, wvs, wd, hwvs, hwlook, _, hwbody⟩
                rw [hp.l_whnf] at hwlook; injection hwlook with hwd'; subst hwd'
                rcases evalListN_2_inv hwvs with ⟨_, m13, _, hm13, ws, wt, rfl, hws', hwt'⟩
                cases evalN_var_eq hws' rfl
                rcases evalN_global_inv hwt' with ⟨m14, hm14, ivs, id0, hivs, hilook, _, hibody⟩
                rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
                rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, it0, rfl, his0, hit0⟩
                cases evalN_var_eq his0 rfl; cases evalN_var_eq hit0 rfl
                have ht_ty : TT.HasType E Δ Γ t wt :=
                  ih.infer (Nat.lt_trans hm14 (Nat.lt_trans hm13 (Nat.lt_trans hm12 hm11lt))) hws hwt hibody
                have hwt_wf : WFVal wt := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwt) hibody
                have htt_eq : TT.DefEq E Δ Γ wt ty :=
                  ih.whnf (Nat.lt_trans hm12 hm11lt) hws hwt_wf hwbody
                have hty_wf : WFVal ty := hp.wf_eval hp.l_whnf (by simp) (wf_args2 hws hwt_wf) hwbody
                rcases evalN_and_true_inv hand3 with ⟨m16, m17, hm16, hm17, hde_x, hprojs⟩
                rcases evalN_global_inv hde_x with ⟨m16', hm16', dvs, dd, hdvs, hdlook, _, hdbody⟩
                rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
                rcases evalListN_3_inv hdvs with ⟨_, m18, _, _, hm18, _, ds0, tx, dty, rfl, hds0, htx, hdty⟩
                cases evalN_var_eq hds0 rfl; cases evalN_var_eq hdty rfl
                rcases evalN_global_inv htx with ⟨m19, hm19, xvs, xd, hxvs, hxlook, _, hxbody⟩
                rw [hp.l_infer] at hxlook; injection hxlook with hxd'; subst hxd'
                rcases evalListN_2_inv hxvs with ⟨_, _, _, _, xs0, xx0, rfl, hxs0, hxx0⟩
                cases evalN_var_eq hxs0 rfl; cases evalN_var_eq hxx0 rfl
                have hx_ty : TT.HasType E Δ Γ x tx :=
                  ih.infer (Nat.lt_trans hm19 (Nat.lt_trans hm18 (Nat.lt_trans hm16' (Nat.lt_trans hm16 hm11lt)))) hws hwx hxbody
                have htx_wf : WFVal tx := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwx) hxbody
                have htx_eq : TT.DefEq E Δ Γ tx ty :=
                  ih.defeq (Nat.lt_trans hm16' (Nat.lt_trans hm16 hm11lt)) hws htx_wf hty_wf hdbody
                rcases evalN_global_inv hprojs with ⟨m17', hm17', prvs, prd, hprvs, hprlook, _, hprbody⟩
                rw [hp.l_projs_defeq_p] at hprlook; injection hprlook with hprd'; subst hprd'
                rcases evalListN_5_inv hprvs with ⟨_, _, _, _, _, _, _, _, _, _, p1, p2, p3, p4, p5, rfl, hp1, hp2, hp3, hp4, hp5⟩
                cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl; cases evalN_var_eq hp4 rfl
                have hp3' := evalN_int_inv hp3; injection hp3' with hp3''; subst hp3''
                rcases evalN_global_inv hp5 with ⟨_, _, drvs, drd, hdrvs, hdrlook, _, hdrbody⟩
                rw [hp.l_drop] at hdrlook; injection hdrlook with hdrd'; subst hdrd'
                rcases evalListN_2_inv hdrvs with ⟨_, _, _, _, dr1, dr2, rfl, hdr1, hdr2⟩
                cases evalN_var_eq hdr1 rfl; cases evalN_var_eq hdr2 rfl
                have hdr_eq := evalN_drop_inv hp hdrbody; subst hdr_eq
                have hproj_all := evalN_projs_defeq_sound hp ih
                  (Nat.le_of_lt (Nat.lt_trans hm17' (Nat.lt_trans hm17 hm11lt))) hws hsname_wf hwx (wf_dropList hargs_wf) hprbody
                refine TT.c_eta_struct ht_eq (evalN_to_eval hkbody) (evalN_to_eval hslbody)
                  hl_eq ht_ty htt_eq (Or.inl ⟨ind, cinfo, rfl, evalN_to_eval hv32body⟩) hx_ty htx_eq ?_
                intro j b hget; simpa using hproj_all j b hget
              | conMiss _ _ _ _ _ _ _ _ _ hmeq_c2 =>
                cases hmeq_c2 with
                | conHit m10b _ _ _ _ _ _ _ _ _ _ hcond2 =>
                  rcases evalN_matchE_inv hcond2 with ⟨m10c, hm10c, vlt_c, hvlt_c, hmlt_c⟩
                  cases hmlt_c with
                  | conHit m10d _ _ _ _ _ _ bltv _ blteq bltlen hletty => -- cur < total (partial!)
                    rw [vargs_0 bltlen] at blteq; subst blteq
                    rcases evalN_int_lt_inv hvlt_c with ⟨_, _, _, _, c1, c2, hc1, hc2, hlt_eq⟩
                    have hc1' := evalN_var_eq hc1 rfl; injection hc1' with hc1''; cases hc1''
                    have hc2' := evalN_var_eq hc2 rfl; injection hc2' with hc2''; cases hc2''
                    have hcur_lt : (args.length : Int) < np + nf := by
                      by_cases hlt : (args.length : Int) < np + nf
                      · exact hlt
                      · simp [hlt, boolVal] at hlt_eq
                    rcases evalN_letE_inv hletty with ⟨m11, hm11, ty, hty, hand3⟩
                    have hm11lt : m11 < n :=
                      Nat.lt_trans hm11 (Nat.lt_trans (Nat.lt_succ_self _)
                        (Nat.lt_trans hm10c (Nat.lt_trans (Nat.lt_succ_self _)
                          (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm10a
                            (Nat.lt_trans (Nat.lt_succ_self _) hm9clt))))))
                    rcases evalN_global_inv hty with ⟨m12, hm12, ivs, id0, hivs, hilook, _, hibody⟩
                    rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
                    rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, it0, rfl, his0, hit0⟩
                    cases evalN_var_eq his0 rfl; cases evalN_var_eq hit0 rfl
                    have ht_ty : TT.HasType E Δ Γ t ty :=
                      ih.infer (Nat.lt_trans hm12 hm11lt) hws hwt hibody
                    have hty_wf : WFVal ty := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwt) hibody
                    rcases evalN_and_true_inv hand3 with ⟨m16, m17, hm16, hm17, hde_x, hpart⟩
                    rcases evalN_global_inv hde_x with ⟨m16', hm16', dvs, dd, hdvs, hdlook, _, hdbody⟩
                    rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
                    rcases evalListN_3_inv hdvs with ⟨_, m18, _, _, hm18, _, ds0, tx, dty, rfl, hds0, htx, hdty⟩
                    cases evalN_var_eq hds0 rfl; cases evalN_var_eq hdty rfl
                    rcases evalN_global_inv htx with ⟨m19, hm19, xvs, xd, hxvs, hxlook, _, hxbody⟩
                    rw [hp.l_infer] at hxlook; injection hxlook with hxd'; subst hxd'
                    rcases evalListN_2_inv hxvs with ⟨_, _, _, _, xs0, xx0, rfl, hxs0, hxx0⟩
                    cases evalN_var_eq hxs0 rfl; cases evalN_var_eq hxx0 rfl
                    have hx_ty : TT.HasType E Δ Γ x tx :=
                      ih.infer (Nat.lt_trans hm19 (Nat.lt_trans hm18 (Nat.lt_trans hm16' (Nat.lt_trans hm16 hm11lt)))) hws hwx hxbody
                    have htx_wf : WFVal tx := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwx) hxbody
                    have htx_eq : TT.DefEq E Δ Γ tx ty :=
                      ih.defeq (Nat.lt_trans hm16' (Nat.lt_trans hm16 hm11lt)) hws htx_wf hty_wf hdbody
                    rcases evalN_global_inv hpart with ⟨m17', hm17', pvs, pd, hpvs, hplook, _, hpbody⟩
                    rw [hp.l_eta_struct_partial_p] at hplook; injection hplook with hpd'; subst hpd'
                    rcases evalListN_7_inv hpvs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
                      p1, p2, p3, p4, p5, p6, p7, rfl, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩
                    cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl; cases evalN_var_eq hp3 rfl
                    cases evalN_var_eq hp5 rfl; cases evalN_var_eq hp6 rfl; cases evalN_var_eq hp7 rfl
                    rcases evalN_int_sub_inv hp4 with ⟨_, _, _, _, s1, s2, hs1, hs2, hsub⟩
                    have hs1' := evalN_var_eq hs1 rfl; injection hs1' with hs1''; cases hs1''
                    have hs2' := evalN_var_eq hs2 rfl; injection hs2' with hs2''; cases hs2''
                    subst hsub
                    rw [ht_eq] at hpbody
                    have hpart_rel := evalN_eta_struct_partial_sound hp ih
                      (Nat.le_of_lt (Nat.lt_trans hm17' (Nat.lt_trans hm17 hm11lt))) (nf := nf)
                      hws hsname_wf hty_wf hwx (ht_eq ▸ hwt) (by omega) (by omega) hpbody
                    exact TT.c_eta_struct_partial ht_eq (evalN_to_eval hkbody) (evalN_to_eval hslbody)
                      hcur_lt ht_ty hx_ty htx_eq hpart_rel
                  | conMiss _ _ _ _ _ _ _ _ _ hmlt_c2 =>
                    cases hmlt_c2 with
                    | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
                      rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
                    | conMiss _ _ _ _ _ _ _ _ _ hmlt_c3 => exact absurd hmlt_c3 matchClauseN_nil_false
                | conMiss _ _ _ _ _ _ _ _ _ hmeq_c3 => exact absurd hmeq_c3 matchClauseN_nil_false
            | conMiss _ _ _ _ _ _ _ _ _ hmv32' =>
              cases hmv32' with
              | conHit m10 _ _ _ _ _ _ _ _ _ _ hand1 => -- format 3.1.0
                rcases evalN_and_true_inv hand1 with ⟨_, m10a, _, hm10a, hleneq, hletty⟩
                rcases evalN_int_eq_true_inv hleneq with ⟨_, _, _, _, c1, c2, hc1, hc2, hl_eq⟩
                have hc1' := evalN_var_eq hc1 rfl; injection hc1' with hc1''; cases hc1''
                have hc2' := evalN_var_eq hc2 rfl; injection hc2' with hc2''; cases hc2''
                rcases evalN_letE_inv hletty with ⟨m11, hm11, ty, hty, hand2⟩
                have hm11lt : m11 < n :=
                  Nat.lt_trans hm11 (Nat.lt_trans hm10a (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) hm9clt)))
                rcases evalN_global_inv hty with ⟨m12, hm12, wvs, wd, hwvs, hwlook, _, hwbody⟩
                rw [hp.l_whnf] at hwlook; injection hwlook with hwd'; subst hwd'
                rcases evalListN_2_inv hwvs with ⟨_, m13, _, hm13, ws, wt, rfl, hws', hwt'⟩
                cases evalN_var_eq hws' rfl
                rcases evalN_global_inv hwt' with ⟨m14, hm14, ivs, id0, hivs, hilook, _, hibody⟩
                rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
                rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, it0, rfl, his0, hit0⟩
                cases evalN_var_eq his0 rfl; cases evalN_var_eq hit0 rfl
                have ht_ty : TT.HasType E Δ Γ t wt :=
                  ih.infer (Nat.lt_trans hm14 (Nat.lt_trans hm13 (Nat.lt_trans hm12 hm11lt))) hws hwt hibody
                have hwt_wf : WFVal wt := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwt) hibody
                have htt_eq : TT.DefEq E Δ Γ wt ty :=
                  ih.whnf (Nat.lt_trans hm12 hm11lt) hws hwt_wf hwbody
                have hty_wf : WFVal ty := hp.wf_eval hp.l_whnf (by simp) (wf_args2 hws hwt_wf) hwbody
                rcases evalN_and_true_inv hand2 with ⟨_, m15, _, hm15, hnotsp, hand3⟩
                rcases evalN_global_inv hnotsp with ⟨_, _, nvs, nd, hnvs, hnlook, _, hnbody⟩
                rw [hp.l_not] at hnlook; injection hnlook with hnd'; subst hnd'
                rcases evalListN_1_inv hnvs with ⟨_, _, vsp, rfl, hvsp⟩
                have hvsp_f : vsp = Val.con "False" [] := by
                  rcases evalN_not_inv hnbody with ⟨_, hc⟩ | ⟨hf, _⟩
                  · simp at hc
                  · exact hf
                subst hvsp_f
                rcases evalN_global_inv hvsp with ⟨_, _, spvs, spd, hspvs, hsplook, _, hspbody⟩
                rw [hp.l_struct_prop_p] at hsplook; injection hsplook with hspd'; subst hspd'
                rcases evalListN_2_inv hspvs with ⟨_, _, _, _, sp1, sp2, rfl, hsp1, hsp2⟩
                cases evalN_var_eq hsp1 rfl; cases evalN_var_eq hsp2 rfl
                rcases evalN_and_true_inv hand3 with ⟨m16, m17, hm16, hm17, hde_x, hprojs⟩
                rcases evalN_global_inv hde_x with ⟨m16', hm16', dvs, dd, hdvs, hdlook, _, hdbody⟩
                rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
                rcases evalListN_3_inv hdvs with ⟨_, m18, _, _, hm18, _, ds0, tx, dty, rfl, hds0, htx, hdty⟩
                cases evalN_var_eq hds0 rfl; cases evalN_var_eq hdty rfl
                rcases evalN_global_inv htx with ⟨m19, hm19, xvs, xd, hxvs, hxlook, _, hxbody⟩
                rw [hp.l_infer] at hxlook; injection hxlook with hxd'; subst hxd'
                rcases evalListN_2_inv hxvs with ⟨_, _, _, _, xs0, xx0, rfl, hxs0, hxx0⟩
                cases evalN_var_eq hxs0 rfl; cases evalN_var_eq hxx0 rfl
                have hm15lt : m15 < n := Nat.lt_trans hm15 hm11lt
                have hx_ty : TT.HasType E Δ Γ x tx :=
                  ih.infer (Nat.lt_trans hm19 (Nat.lt_trans hm18 (Nat.lt_trans hm16' (Nat.lt_trans hm16 hm15lt)))) hws hwx hxbody
                have htx_wf : WFVal tx := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwx) hxbody
                have htx_eq : TT.DefEq E Δ Γ tx ty :=
                  ih.defeq (Nat.lt_trans hm16' (Nat.lt_trans hm16 hm15lt)) hws htx_wf hty_wf hdbody
                rcases evalN_global_inv hprojs with ⟨m17', hm17', prvs, prd, hprvs, hprlook, _, hprbody⟩
                rw [hp.l_projs_defeq_p] at hprlook; injection hprlook with hprd'; subst hprd'
                rcases evalListN_5_inv hprvs with ⟨_, _, _, _, _, _, _, _, _, _, p1, p2, p3, p4, p5, rfl, hp1, hp2, hp3, hp4, hp5⟩
                cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl; cases evalN_var_eq hp4 rfl
                have hp3' := evalN_int_inv hp3; injection hp3' with hp3''; subst hp3''
                rcases evalN_global_inv hp5 with ⟨_, _, drvs, drd, hdrvs, hdrlook, _, hdrbody⟩
                rw [hp.l_drop] at hdrlook; injection hdrlook with hdrd'; subst hdrd'
                rcases evalListN_2_inv hdrvs with ⟨_, _, _, _, dr1, dr2, rfl, hdr1, hdr2⟩
                cases evalN_var_eq hdr1 rfl; cases evalN_var_eq hdr2 rfl
                have hdr_eq := evalN_drop_inv hp hdrbody; subst hdr_eq
                have hproj_all := evalN_projs_defeq_sound hp ih
                  (Nat.le_of_lt (Nat.lt_trans hm17' (Nat.lt_trans hm17 hm15lt))) hws hsname_wf hwx (wf_dropList hargs_wf) hprbody
                refine TT.c_eta_struct ht_eq (evalN_to_eval hkbody) (evalN_to_eval hslbody)
                  hl_eq ht_ty htt_eq (Or.inr (evalN_to_eval hspbody)) hx_ty htx_eq ?_
                intro j b hget; simpa using hproj_all j b hget
              | conMiss _ _ _ _ _ _ _ _ _ hmv32'' => exact absurd hmv32'' matchClauseN_nil_false
          | conMiss _ _ _ _ _ _ _ _ _ hmp2 => exact absurd hmp2 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmsl2 =>
          cases hmsl2 with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
            rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
          | conMiss _ _ _ _ _ _ _ _ _ hmsl3 => exact absurd hmsl3 matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmk2 =>
        rcases matchClauseN_default_inv hmk2 with ⟨_, _, hfalse⟩
        rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hmk2 =>
      cases hmk2 with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
        rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
      | conMiss _ _ _ _ _ _ _ _ _ hmk3 => exact absurd hmk3 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
    rcases matchClauseN_default_inv hmh2 with ⟨_, _, hfalse⟩
    rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr

private theorem evalN_unit_like_type_and_fields_sound
    {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} (ih : CoreSound TT WFVal n) :
    ∀ m : Nat, m ≤ n →
      (∀ {E Δ : Val} {Γ : CtxData} {ty peeled : Val},
        WFVal (mkScope E Δ Γ) → WFVal ty →
        EvalN p m [("s", mkScope E Δ Γ), ("ty", ty), ("peeled", peeled)]
          fn_unit_like_type_p.body (Result.val (Val.con "True" [])) →
        UnitLikeTypeRel p TT.HasType TT.DefEq E Δ Γ ty) ∧
      (∀ {E Δ : Val} {Γ : CtxData} {j nf : Int} {r : Val},
        WFVal (mkScope E Δ Γ) → WFVal r →
        EvalN p m [("s", mkScope E Δ Γ), ("j", Val.int j), ("nf", Val.int nf), ("r", r)]
          fn_unit_like_fields_p.body (Result.val (Val.con "True" [])) →
        UnitLikeFieldsRel p TT.HasType TT.DefEq E Δ Γ j nf r) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro hm
    constructor
    · -- Part 1: unit-like-type?
      intro E Δ Γ ty peeled hws hwty h
      unfold fn_unit_like_type_p at h; dsimp only at h
      rcases evalN_letE_inv h with ⟨m1, hm1, w, hw, hmatch⟩
      rcases evalN_global_inv hw with ⟨m2, hm2, wvs, wd, hwvs, hwlook, _, hwbody⟩
      rw [hp.l_whnf] at hwlook; injection hwlook with hwd'; subst hwd'
      rcases evalListN_2_inv hwvs with ⟨_, _, _, _, ws, wty, rfl, hws', hwty'⟩
      cases evalN_var_eq hws' rfl; cases evalN_var_eq hwty' rfl
      have hty_w : TT.DefEq E Δ Γ ty w :=
        ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm) hws hwty hwbody
      have hwf_w : WFVal w := hp.wf_eval hp.l_whnf (by simp) (wf_args2 hws hwty) hwbody
      rcases evalN_matchE_inv hmatch with ⟨m3, hm3, vw, hvw, hmw⟩
      cases evalN_var_eq hvw rfl
      cases hmw with
      | conHit m4 _ _ _ _ _ _ pvargs _ peq plen hletk => -- Pi d b
        rcases vargs_2 plen with ⟨d, b, rfl⟩; subst peq
        have hwd : WFVal d := wf_mem0 hp hwf_w
        have hwb : WFVal b := wf_mem1 hp hwf_w
        rcases evalN_letE_inv hletk with ⟨m5, hm5, kv, hkv, hlet_in⟩
        rcases evalN_global_inv hkv with ⟨_, _, dkvs, dkd, hdkvs, hdklook, _, hdkbody⟩
        rw [hp.l_scope_depth] at hdklook; injection hdklook with hdkd'; subst hdkd'
        rcases evalListN_1_inv hdkvs with ⟨_, _, dk1, rfl, hdk1⟩; cases evalN_var_eq hdk1 rfl
        cases evalN_scope_depth_inv hdkbody
        rcases evalN_letE_inv hlet_in with ⟨m6, hm6, innerV, hinnerV, hrec⟩
        rcases evalN_global_inv hinnerV with ⟨_, _, pvs, pd, hpvs, hplook, _, hpbody⟩
        rw [hp.l_scope_push] at hplook; injection hplook with hpd'; subst hpd'
        rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
        cases evalN_var_eq hp1 rfl
        rcases evalN_con_inv hp2 with ⟨_, _, ldvs, hldvs, hldr⟩
        rcases evalListN_1_inv hldvs with ⟨_, _, ld1, rfl, hld1⟩; cases evalN_var_eq hld1 rfl
        injection hldr with hldr'; subst hldr'
        cases evalN_scope_push_inv hpbody
        rcases evalN_global_inv hrec with ⟨m7, hm7, rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [hp.l_unit_like_type_p] at hrlook; injection hrlook with hrd'; subst hrd'
        rcases evalListN_3_inv hrvs with ⟨_, _, _, _, _, _, r1, r2, r3, rfl, hr1, hr2, hr3⟩
        cases evalN_var_eq hr1 rfl
        rcases evalN_global_inv hr2 with ⟨_, _, obvs, obd, hobvs, hoblook, _, hobbody⟩
        rw [hp.l_open_body] at hoblook; injection hoblook with hobd'; subst hobd'
        rcases evalListN_2_inv hobvs with ⟨_, _, _, _, ob1, ob2, rfl, hob1, hob2⟩
        cases evalN_var_eq hob1 rfl; cases evalN_var_eq hob2 rfl
        have hwf_in : WFVal (mkScope E Δ (Γ.push (Val.con "LocalDecl" [d]))) :=
          wf_scope_push hp hws (wf_con1 hp (by decide) (by decide) hwd)
        have hwf_ob : WFVal r2 :=
          hp.wf_eval hp.l_open_body (by simp) (wf_args2 hwb (hp.wf_int Γ.depth)) hobbody
        have hm7lt : m7 < m :=
          Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans hm3 hm1))))
        have hsub := (ihm m7 hm7lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm7lt hm))).1 hwf_in hwf_ob hrbody
        exact UnitLikeTypeRel.pi hty_w (evalN_to_eval hobbody) hsub
      | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
        rcases matchClauseN_default_inv hmw2 with ⟨m4, hm4, hhd_m⟩
        rcases evalN_matchE_inv hhd_m with ⟨m5, hm5, vh, hvh, hmh⟩
        rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
        rw [hp.l_app_head] at hhlook; injection hhlook with hhd'; subst hhd'
        rcases evalListN_1_inv hhvs with ⟨_, _, h1, rfl, hh1⟩; cases evalN_var_eq hh1 rfl
        rcases evalN_app_head_exists hp hhbody with ⟨targs, hw_app, hnot_w⟩
        cases hmh with
        | conHit m6 _ _ _ _ _ _ cvargs _ ceq clen hsl =>
          rcases vargs_2 clen with ⟨nm, ls, rfl⟩; subst ceq
          rcases evalN_matchE_inv hsl with ⟨m7, hm7, vsl, hvsl, hmsl⟩
          rcases evalN_global_inv hvsl with ⟨_, _, slvs, sld, hslvs, hsllook, _, hslbody⟩
          rw [hp.l_structure_like_p] at hsllook; injection hsllook with hsld'; subst hsld'
          rcases evalListN_2_inv hslvs with ⟨_, _, _, _, sl1, sl2, rfl, hsl1, hsl2⟩
          rcases evalN_global_inv hsl1 with ⟨_, _, evs, ed, hevs, helook, _, hebody⟩
          rw [hp.l_scope_env] at helook; injection helook with hed'; subst hed'
          rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩; cases evalN_var_eq he1 rfl
          cases evalN_scope_env_inv hebody; cases evalN_var_eq hsl2 rfl
          have ⟨hhd_wf, htargs_wf⟩ := wf_applyArgs_inv hp (hw_app ▸ hwf_w)
          have hnm_wf : WFVal nm := wf_mem0 hp hhd_wf
          have hls_wf : WFVal ls := wf_mem1 hp hhd_wf
          cases hmsl with
          | conHit m8 _ _ _ _ _ _ pvargs _ peq plen hpair =>
            rcases vargs_1 plen with ⟨pair, rfl⟩; subst peq
            have hwf_pair : WFVal pair := evalN_structure_like_wf hp (wf_mem0 hp hws) hnm_wf hslbody
            rcases evalN_matchE_inv hpair with ⟨m9, hm9, vp, hvp, hmp⟩
            cases evalN_var_eq hvp rfl
            cases hmp with
            | conHit m10 _ _ _ _ _ _ mkvargs _ mkeq mklen hlet_nf =>
              rcases vargs_2 mklen with ⟨ind, cinfo, rfl⟩; subst mkeq
              have hwf_cinfo : WFVal cinfo := wf_mem1 hp hwf_pair
              rcases evalN_letE_inv hlet_nf with ⟨m11, hm11, nfV, hnfV, hv32m⟩
              rcases evalN_global_inv hnfV with ⟨_, _, nfvs, nfd, hnfvs, hnflook, _, hnfbody⟩
              rw [hp.l_ctor_num_fields] at hnflook; injection hnflook with hnfd'; subst hnfd'
              rcases evalListN_1_inv hnfvs with ⟨_, _, nf1, rfl, hnf1⟩; cases evalN_var_eq hnf1 rfl
              rcases evalN_matchE_inv hv32m with ⟨m12, hm12, _, _, hmv32⟩
              have hm12lt : m12 < m :=
                Nat.lt_trans hm12 (Nat.lt_trans hm11 (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans hm5 (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _)
                        (Nat.lt_trans hm3 hm1))))))))))
              cases hmv32 with
              | conHit m13 _ _ _ _ _ _ _ _ _ _ hif_nf0 => -- format 3.2.0
                rcases evalN_matchE_inv hif_nf0 with ⟨m14, hm14, vnf0, hvnf0, hmnf0⟩
                rcases evalN_prim_inv hvnf0 with ⟨_, _, eqvs, heqvs, hprim_eq⟩
                rcases evalListN_2_inv heqvs with ⟨_, _, _, _, eq1, eq2, rfl, heq1, heq2⟩
                cases evalN_var_eq heq1 rfl
                have heq2' := evalN_int_inv heq2; injection heq2' with heq2''; subst heq2''
                cases nfV with
                | con _ _ => simp [evalPrim, typeError] at hprim_eq
                | closure _ _ _ => simp [evalPrim, typeError] at hprim_eq
                | int nfI =>
                  simp only [evalPrim, Result.val.injEq] at hprim_eq; subst hprim_eq
                  by_cases hnf0 : nfI = 0
                  · subst hnf0
                    exact UnitLikeTypeRel.structZero hty_w hw_app (evalN_to_eval hslbody) (evalN_to_eval hnfbody)
                  · have hbeq : (nfI == 0) = false := beq_false_of_ne hnf0
                    simp only [hbeq, boolVal] at hmnf0
                    rcases matchClauseN_con_miss (by decide) hmnf0 with ⟨m15, hm15, hmnf0'⟩
                    rcases matchClauseN_con_hit rfl hmnf0' with ⟨m16, hm16, hind_m⟩
                    rcases evalN_matchE_inv hind_m with ⟨m17, hm17, vi, hvi, hmi⟩
                    cases evalN_var_eq hvi rfl
                    cases hmi with
                    | conHit m18 _ _ _ _ _ _ ivargs _ ieq ilen hlet_args =>
                      rcases vargs_7 ilen with ⟨p0v, nidx, all, ctors, isRec, flags, lvl, rfl⟩; subst ieq
                      rcases evalN_letE_inv hlet_args with ⟨m19, hm19, argsV, hargsV, hand1⟩
                      rcases evalN_global_inv hargsV with ⟨_, _, avs, ad, havs, halook, _, habody⟩
                      rw [hp.l_app_args] at halook; injection halook with had'; subst had'
                      rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
                      rcases evalN_app_args_inv hp habody with ⟨hd2, args, rfl, hw_app2, hnot2⟩
                      rcases applyArgs_inj hnot2 hnot_w (by rw [← hw_app2, hw_app]) with ⟨_, rfl⟩
                      rcases evalN_and_true_inv hand1 with ⟨_, m20, _, hm20, hleneq, hand2⟩
                      rcases evalN_int_eq_true_inv hleneq with ⟨_, _, _, _, l1, p0, hl1, hp0, hl_eq⟩
                      rcases evalN_global_inv hl1 with ⟨_, _, l1vs, l1d, hl1vs, hl1look, _, hl1body⟩
                      rw [hp.l_length] at hl1look; injection hl1look with hl1d'; subst hl1d'
                      rcases evalListN_1_inv hl1vs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
                      rcases evalN_length_inv hp hl1body with ⟨args', ha_eq, hl1_val⟩
                      cases encodeValList_inj ha_eq; injection hl1_val with hl1_eq; cases hl1_eq
                      cases evalN_var_eq hp0 rfl
                      rcases evalN_and_true_inv hand2 with ⟨_, m21, _, hm21, hlen_ls, hlet_ct⟩
                      rcases evalN_int_eq_true_inv hlen_ls with ⟨_, _, _, _, lls, lcus, hlls, hlcus, hlen_ls_eq⟩
                      rcases evalN_global_inv hlls with ⟨_, _, lsvs, lsd, hlsvs, hlslook, _, hlsbody⟩
                      rw [hp.l_length] at hlslook; injection hlslook with hlsd'; subst hlsd'
                      rcases evalListN_1_inv hlsvs with ⟨_, _, lsv1, rfl, hlsv1⟩; cases evalN_var_eq hlsv1 rfl
                      rcases evalN_length_inv hp hlsbody with ⟨lsL, hls_eq, hlls_val⟩
                      injection hlls_val with hlls_eq; cases hlls_eq
                      rcases evalN_global_inv hlcus with ⟨_, _, lcvs, lcd, hlcvs, hlclook, _, hlcbody⟩
                      rw [hp.l_length] at hlclook; injection hlclook with hlcd'; subst hlcd'
                      rcases evalListN_1_inv hlcvs with ⟨_, _, cus, rfl, hcus⟩
                      rcases evalN_global_inv hcus with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
                      rw [hp.l_constant_uparams] at hulook; injection hulook with hud'; subst hud'
                      rcases evalListN_1_inv huvs with ⟨_, _, u1, rfl, hu1⟩; cases evalN_var_eq hu1 rfl
                      rcases evalN_length_inv hp hlcbody with ⟨cusL, hcus_eq, hlcus_val⟩
                      injection hlcus_val with hlcus_eq; cases hlcus_eq
                      have hlen_nat : lsL.length = cusL.length := by omega
                      rcases evalN_letE_inv hlet_ct with ⟨m22, hm22, ctyInst, hctyInst, hulf⟩
                      rcases evalN_global_inv hctyInst with ⟨_, _, ilvs, ild, hilvs, hillook, _, hilbody⟩
                      rw [hp.l_instantiate_levels] at hillook; injection hillook with hild'; subst hild'
                      rcases evalListN_2_inv hilvs with ⟨_, _, _, _, ctype, substV, rfl, hctype, hsubstV⟩
                      rcases evalN_global_inv hctype with ⟨_, _, ctvs, ctd, hctvs, hctlook, _, hctbody⟩
                      rw [hp.l_constant_type] at hctlook; injection hctlook with hctd'; subst hctd'
                      rcases evalListN_1_inv hctvs with ⟨_, _, ct1, rfl, hct1⟩; cases evalN_var_eq hct1 rfl
                      rcases evalN_global_inv hsubstV with ⟨_, _, zvs, zd, hzvs, hzlook, _, hzbody⟩
                      rw [hp.l_zip_pairs] at hzlook; injection hzlook with hzd'; subst hzd'
                      rcases evalListN_2_inv hzvs with ⟨_, _, _, _, cus2, z2, rfl, hcus2, hz2⟩
                      cases evalN_var_eq hz2 rfl
                      rcases evalN_global_inv hcus2 with ⟨_, _, u2vs, u2d, hu2vs, hu2look, _, hu2body⟩
                      rw [hp.l_constant_uparams] at hu2look; injection hu2look with hu2d'; subst hu2d'
                      rcases evalListN_1_inv hu2vs with ⟨_, _, u2_1, rfl, hu2_1⟩; cases evalN_var_eq hu2_1 rfl
                      have hcus_eq2 : cus2 = cus := by
                        have := eval_det (evalN_to_eval hu2body) (evalN_to_eval hubody)
                        injection this
                      subst cus2
                      have hwf_ctype : WFVal ctype := hp.wf_eval hp.l_constant_type (by simp) (wf_args1 hwf_cinfo) hctbody
                      have hwf_cus : WFVal cus := hp.wf_eval hp.l_constant_uparams (by simp) (wf_args1 hwf_cinfo) hubody
                      have hwf_subst : WFVal substV := hp.wf_eval hp.l_zip_pairs (by simp) (wf_args2 hwf_cus hls_wf) hzbody
                      have hwf_ctyInst : WFVal ctyInst := hp.wf_eval hp.l_instantiate_levels (by simp) (wf_args2 hwf_ctype hwf_subst) hilbody
                      rcases evalN_global_inv hulf with ⟨m23, hm23, ufvs, ufd, hufvs, huflook, _, hufbody⟩
                      rw [hp.l_unit_like_fields_p] at huflook; injection huflook with hufd'; subst hufd'
                      rcases evalListN_4_inv hufvs with ⟨_, _, _, m24, _, _, _, hm24,
                        uf1, uf2, uf3, r0, rfl, huf1, huf2, huf3, hr0⟩
                      cases evalN_var_eq huf1 rfl; cases evalN_var_eq huf3 rfl
                      have huf2' := evalN_int_inv huf2; injection huf2' with huf2''; subst huf2''
                      rcases evalN_global_inv hr0 with ⟨m25, hm25, pavs, pad, hpavs, hpalook, _, hpabody⟩
                      rw [hp.l_proj_args] at hpalook; injection hpalook with hpad'; subst hpad'
                      rcases evalListN_3_inv hpavs with ⟨_, _, _, _, _, _, pa1, pa2, pa3, rfl, hpa1, hpa2, hpa3⟩
                      cases evalN_var_eq hpa1 rfl; cases evalN_var_eq hpa2 rfl; cases evalN_var_eq hpa3 rfl
                      have hm23lt : m23 < m :=
                        Nat.lt_trans hm23 (Nat.lt_trans hm22 (Nat.lt_trans hm21 (Nat.lt_trans hm20
                          (Nat.lt_trans hm19 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm17
                            (Nat.lt_trans hm16 (Nat.lt_trans hm15 (Nat.lt_trans hm14
                              (Nat.lt_trans (Nat.lt_succ_self _) hm12lt))))))))))
                      have hpa_rel := evalN_proj_args_sound hp ih
                        (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm25 (Nat.lt_trans hm24 hm23lt)) hm))
                        hws hwf_ctyInst htargs_wf hpabody
                      have hwf_r0 : WFVal r0 :=
                        hp.wf_eval hp.l_proj_args (by simp)
                          (wf_args3 hws hwf_ctyInst (wf_encodeValList hp htargs_wf)) hpabody
                      have huf_rel := (ihm m23 hm23lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm23lt hm))).2
                        hws hwf_r0 hufbody
                      exact UnitLikeTypeRel.structFields hty_w hw_app (evalN_to_eval hslbody)
                        (evalN_to_eval hnfbody) hl_eq (evalN_to_eval hubody) hls_eq hcus_eq hlen_nat
                        (evalN_to_eval hctbody) (evalN_to_eval hzbody) (evalN_to_eval hilbody)
                        hpa_rel huf_rel
                    | conMiss _ _ _ _ _ _ _ _ _ hmi2 => exact absurd hmi2 matchClauseN_nil_false
              | conMiss _ _ _ _ _ _ _ _ _ hmv32' =>
                cases hmv32' with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hand_31 => -- format 3.1.0
                  rcases evalN_and_true_inv hand_31 with ⟨_, _, _, _, _, hnf0⟩
                  rcases evalN_int_eq_true_inv hnf0 with ⟨_, _, _, _, f1, f2, hf1, hf2, hf_eq⟩
                  cases evalN_var_eq hf1 rfl
                  have hf2' := evalN_int_inv hf2; injection hf2' with hf2''; injection hf2'' with hf2'''; cases hf2'''
                  cases hf_eq
                  exact UnitLikeTypeRel.structZero hty_w hw_app (evalN_to_eval hslbody) (evalN_to_eval hnfbody)
                | conMiss _ _ _ _ _ _ _ _ _ hmv32'' => exact absurd hmv32'' matchClauseN_nil_false
            | conMiss _ _ _ _ _ _ _ _ _ hmp2 => exact absurd hmp2 matchClauseN_nil_false
          | conMiss _ _ _ _ _ _ _ _ _ hmsl2 =>
            cases hmsl2 with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
              rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
            | conMiss _ _ _ _ _ _ _ _ _ hmsl3 => exact absurd hmsl3 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
          rcases matchClauseN_default_inv hmh2 with ⟨_, _, hfalse⟩
          rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
    · -- Part 2: unit-like-fields?
      intro E Δ Γ j nf r hws hwr h
      unfold fn_unit_like_fields_p at h; dsimp only at h
      rcases evalN_matchE_inv h with ⟨m1, hm1, vc, hvc, hmc⟩
      rcases evalN_int_lt_inv hvc with ⟨_, _, _, _, j', nf', hj', hnf', hlt_eq⟩
      have hj'' := evalN_var_eq hj' rfl; injection hj'' with hj'''; cases hj'''
      have hnf'' := evalN_var_eq hnf' rfl; injection hnf'' with hnf'''; cases hnf'''
      by_cases hlt : j < nf
      · simp only [hlt, boolVal] at hlt_eq; subst hlt_eq
        rcases matchClauseN_con_hit rfl hmc with ⟨m2, hm2, hmw_e⟩
        rcases evalN_matchE_inv hmw_e with ⟨m3, hm3, vw, hvw, hmw⟩
        rcases evalN_global_inv hvw with ⟨m4, hm4, wvs, wd, hwvs, hwlook, _, hwbody⟩
        rw [hp.l_whnf] at hwlook; injection hwlook with hwd'; subst hwd'
        rcases evalListN_2_inv hwvs with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
        cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
        cases hmw with
        | conHit m5 _ _ _ _ _ _ pvargs _ peq plen hand =>
          rcases vargs_2 plen with ⟨d, b, rfl⟩; subst peq
          have hr_pi : TT.DefEq E Δ Γ r (Val.con "Pi" [d, b]) :=
            ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1))) hm) hws hwr hwbody
          have hw_wf : WFVal (Val.con "Pi" [d, b]) := hp.wf_eval hp.l_whnf (by simp) (wf_args2 hws hwr) hwbody
          have hwd : WFVal d := wf_mem0 hp hw_wf
          have hwb : WFVal b := wf_mem1 hp hw_wf
          rcases evalN_and_true_inv hand with ⟨m6, m7, hm6, hm7, hor, hletk⟩
          have hm5lt : m5 < m := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1))
          rcases evalN_letE_inv hletk with ⟨m8, hm8, kv, hkv, hlet_in⟩
          rcases evalN_global_inv hkv with ⟨_, _, dkvs, dkd, hdkvs, hdklook, _, hdkbody⟩
          rw [hp.l_scope_depth] at hdklook; injection hdklook with hdkd'; subst hdkd'
          rcases evalListN_1_inv hdkvs with ⟨_, _, dk1, rfl, hdk1⟩; cases evalN_var_eq hdk1 rfl
          cases evalN_scope_depth_inv hdkbody
          rcases evalN_letE_inv hlet_in with ⟨m9, hm9, innerV, hinnerV, hrec⟩
          rcases evalN_global_inv hinnerV with ⟨_, _, pvs, pd, hpvs, hplook, _, hpbody⟩
          rw [hp.l_scope_push] at hplook; injection hplook with hpd'; subst hpd'
          rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
          cases evalN_var_eq hp1 rfl
          rcases evalN_con_inv hp2 with ⟨_, _, ldvs, hldvs, hldr⟩
          rcases evalListN_1_inv hldvs with ⟨_, _, ld1, rfl, hld1⟩; cases evalN_var_eq hld1 rfl
          injection hldr with hldr'; subst hldr'
          cases evalN_scope_push_inv hpbody
          rcases evalN_global_inv hrec with ⟨m10, hm10, rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [hp.l_unit_like_fields_p] at hrlook; injection hrlook with hrd'; subst hrd'
          rcases evalListN_4_inv hrvs with ⟨_, _, _, _, _, _, _, _, r1, r2, r3, r4, rfl, hr1, hr2, hr3, hr4⟩
          cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr3 rfl
          rcases evalN_int_add_inv hr2 with ⟨_, _, _, _, a1, a2, ha1, ha2, hadd⟩
          have ha1' := evalN_var_eq ha1 rfl; injection ha1' with ha1''; cases ha1''
          have ha2' := evalN_int_inv ha2; injection ha2' with ha2''; injection ha2'' with ha2'''; cases ha2'''
          subst hadd
          rcases evalN_global_inv hr4 with ⟨_, _, obvs, obd, hobvs, hoblook, _, hobbody⟩
          rw [hp.l_open_body] at hoblook; injection hoblook with hobd'; subst hobd'
          rcases evalListN_2_inv hobvs with ⟨_, _, _, _, ob1, ob2, rfl, hob1, hob2⟩
          cases evalN_var_eq hob1 rfl; cases evalN_var_eq hob2 rfl
          have hwf_in : WFVal (mkScope E Δ (Γ.push (Val.con "LocalDecl" [d]))) :=
            wf_scope_push hp hws (wf_con1 hp (by decide) (by decide) hwd)
          have hwf_ob : WFVal r4 :=
            hp.wf_eval hp.l_open_body (by simp) (wf_args2 hwb (hp.wf_int Γ.depth)) hobbody
          have hm10lt : m10 < m :=
            Nat.lt_trans hm10 (Nat.lt_trans hm9 (Nat.lt_trans hm8 (Nat.lt_trans hm7 hm5lt)))
          have hrest := (ihm m10 hm10lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm10lt hm))).2
            hwf_in hwf_ob hrbody
          rcases evalN_or_true_inv hor with ⟨m6a, hm6a, hprop⟩ | ⟨_, m6a, _, hm6a, _, hult⟩
          · rcases evalN_global_inv hprop with ⟨m6b, hm6b, prvs, prd, hprvs, hprlook, _, hprbody⟩
            rw [hp.l_proposition_p] at hprlook; injection hprlook with hprd'; subst hprd'
            rcases evalListN_2_inv hprvs with ⟨_, _, _, _, pr1, pr2, rfl, hpr1, hpr2⟩
            cases evalN_var_eq hpr1 rfl; cases evalN_var_eq hpr2 rfl
            rcases evalN_proposition_sound hp ih
              (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm6b (Nat.lt_trans hm6a (Nat.lt_trans hm6 hm5lt))) hm))
              hws hwd hprbody with ⟨td, u, htd, htds, hlu⟩
            exact UnitLikeFieldsRel.stepProp hlt hr_pi htd htds hlu (evalN_to_eval hobbody) hrest
          · rcases evalN_global_inv hult with ⟨m6b, hm6b, ulvs, uld, hulvs, hullook, _, hulbody⟩
            rw [hp.l_unit_like_type_p] at hullook; injection hullook with huld'; subst huld'
            rcases evalListN_3_inv hulvs with ⟨_, _, _, _, _, _, ul1, ul2, ul3, rfl, hul1, hul2, hul3⟩
            cases evalN_var_eq hul1 rfl; cases evalN_var_eq hul2 rfl
            have hm6blt : m6b < m := Nat.lt_trans hm6b (Nat.lt_trans hm6a (Nat.lt_trans hm6 hm5lt))
            have hdu := (ihm m6b hm6blt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm6blt hm))).1 hws hwd hulbody
            exact UnitLikeFieldsRel.stepUnit hlt hr_pi hdu (evalN_to_eval hobbody) hrest
        | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
          rcases matchClauseN_default_inv hmw2 with ⟨_, _, hfalse⟩
          rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
      · exact UnitLikeFieldsRel.done hlt

private theorem evalN_unit_like_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwa : WFVal a) (hwb : WFVal b)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("a", a), ("b", b)]
      fn_unit_like_p.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b := by
  unfold fn_unit_like_p at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m1, hm1, ta, hta, hand⟩
  rcases evalN_global_inv hta with ⟨m2, hm2, ivs, id0, hivs, hilook, _, hibody⟩
  rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
  rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, ia, rfl, his0, hia⟩
  cases evalN_var_eq his0 rfl; cases evalN_var_eq hia rfl
  have hm1lt : m1 < n := Nat.lt_of_lt_of_le hm1 hm
  have ha_ty : TT.HasType E Δ Γ a ta := ih.infer (Nat.lt_trans hm2 hm1lt) hws hwa hibody
  have hta_wf : WFVal ta := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwa) hibody
  rcases evalN_and_true_inv hand with ⟨m3, m4, hm3, hm4, hult, hde⟩
  rcases evalN_global_inv hult with ⟨m3', hm3', ulvs, uld, hulvs, hullook, _, hulbody⟩
  rw [hp.l_unit_like_type_p] at hullook; injection hullook with huld'; subst huld'
  rcases evalListN_3_inv hulvs with ⟨_, _, _, _, _, _, ul1, ul2, ul3, rfl, hul1, hul2, hul3⟩
  cases evalN_var_eq hul1 rfl; cases evalN_var_eq hul2 rfl
  have hult_rel := (evalN_unit_like_type_and_fields_sound hp ih m3'
    (Nat.le_of_lt (Nat.lt_trans hm3' (Nat.lt_trans hm3 hm1lt)))).1 hws hta_wf hulbody
  rcases evalN_global_inv hde with ⟨m4', hm4', dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
  rcases evalListN_3_inv hdvs with ⟨_, _, m5, _, _, hm5, ds0, dta, tb, rfl, hds0, hdta, htb⟩
  cases evalN_var_eq hds0 rfl; cases evalN_var_eq hdta rfl
  rcases evalN_global_inv htb with ⟨m6, hm6, bvs, bd, hbvs, hblook, _, hbbody⟩
  rw [hp.l_infer] at hblook; injection hblook with hbd'; subst hbd'
  rcases evalListN_2_inv hbvs with ⟨_, _, _, _, bs0, bb0, rfl, hbs0, hbb0⟩
  cases evalN_var_eq hbs0 rfl; cases evalN_var_eq hbb0 rfl
  have hb_ty : TT.HasType E Δ Γ b tb :=
    ih.infer (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans hm4' (Nat.lt_trans hm4 hm1lt)))) hws hwb hbbody
  have htb_wf : WFVal tb := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwb) hbbody
  have htatb : TT.DefEq E Δ Γ ta tb :=
    ih.defeq (Nat.lt_trans hm4' (Nat.lt_trans hm4 hm1lt)) hws hta_wf htb_wf hdbody
  exact TT.c_unit_like ha_ty hult_rel hb_ty htatb

private theorem evalN_structural_rest_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwa : WFVal a) (hwb : WFVal b)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("a", a), ("b", b)]
      fn_structural_rest.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b := by
  unfold fn_structural_rest at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, va, hva, hma⟩
  cases evalN_var_eq hva rfl
  cases hma with
  | conHit m2 _ _ _ _ _ _ lvargs _ leq llen hmb_e =>
    rcases vargs_2 llen with ⟨da, ba, rfl⟩; subst leq
    rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
    cases evalN_var_eq hvb rfl
    cases hmb with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hfalse =>
      rcases evalN_con_inv hfalse with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
      rcases matchClauseN_default_inv hmb2 with ⟨m4, hm4, heta⟩
      rcases evalN_global_inv heta with ⟨m5, hm5, evs, ed, hevs, helook, _, hebody⟩
      rw [hp.l_eta_p] at helook; injection helook with hed'; subst hed'
      rcases evalListN_4_inv hevs with ⟨_, _, _, _, _, _, _, _, e1, e2, e3, e4, rfl, he1, he2, he3, he4⟩
      cases evalN_var_eq he1 rfl; cases evalN_var_eq he2 rfl
      cases evalN_var_eq he3 rfl; cases evalN_var_eq he4 rfl
      exact evalN_eta_sound hp ih
        (Nat.le_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_trans hm5 (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1))))) hm))
        hws (wf_mem1 hp hwa) (wf_mem0 hp hwa) hwb hebody
  | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
    rcases matchClauseN_default_inv hma2 with ⟨m2, hm2, hmb_e⟩
    rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
    cases evalN_var_eq hvb rfl
    cases hmb with
    | conHit m4 _ _ _ _ _ _ lvargs _ leq llen heta =>
      rcases vargs_2 llen with ⟨db, bb, rfl⟩; subst leq
      rcases evalN_global_inv heta with ⟨m5, hm5, evs, ed, hevs, helook, _, hebody⟩
      rw [hp.l_eta_p] at helook; injection helook with hed'; subst hed'
      rcases evalListN_4_inv hevs with ⟨_, _, _, _, _, _, _, _, e1, e2, e3, e4, rfl, he1, he2, he3, he4⟩
      cases evalN_var_eq he1 rfl; cases evalN_var_eq he2 rfl
      cases evalN_var_eq he3 rfl; cases evalN_var_eq he4 rfl
      exact TT.defeq_symm (evalN_eta_sound hp ih
        (Nat.le_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans hm3 (Nat.lt_trans hm2 (Nat.lt_trans (Nat.lt_succ_self _) hm1))))) hm))
        hws (wf_mem1 hp hwb) (wf_mem0 hp hwb) hwa hebody)
    | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
      rcases matchClauseN_default_inv hmb2 with ⟨m4, hm4, hor0⟩
      have hm4lt : m4 < n :=
        Nat.lt_of_lt_of_le
          (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans hm3 (Nat.lt_trans hm2 (Nat.lt_trans (Nat.lt_succ_self _) hm1))))) hm
      rcases evalN_or_true_inv hor0 with ⟨m5, hm5, hlit_and⟩ | ⟨_, m5, _, hm5, _, hor1⟩
      · rcases evalN_and_true_inv hlit_and with ⟨_, m6, _, hm6, _, hlit⟩
        rcases evalN_global_inv hlit with ⟨m7, hm7, lvs, ld, hlvs, hllook, hllen, hlbody⟩
        rcases evalListN_3_inv hlvs with ⟨_, _, _, _, _, _, l1, l2, l3, rfl, hl1, hl2, hl3⟩
        cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl; cases evalN_var_eq hl3 rfl
        exact hp.literalDefeqSound hllook hllen hws hwa hwb
          (fun hm' hws' hwa' hwb' hd => ih.defeq (Nat.lt_trans hm' (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm4lt)))) hws' hwa' hwb' hd)
          hlbody
      · rcases evalN_or_true_inv hor1 with ⟨m6, hm6, her1⟩ | ⟨_, m6, _, hm6, _, hor2⟩
        · rcases evalN_global_inv her1 with ⟨m7, hm7, evs, ed, hevs, helook, _, hebody⟩
          rw [hp.l_eta_rec_p] at helook; injection helook with hed'; subst hed'
          rcases evalListN_3_inv hevs with ⟨_, _, _, _, _, _, e1, e2, e3, rfl, he1, he2, he3⟩
          cases evalN_var_eq he1 rfl; cases evalN_var_eq he2 rfl; cases evalN_var_eq he3 rfl
          exact evalN_eta_rec_sound hp ih
            (Nat.le_of_lt (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm4lt))))
            hws hwa hwb hebody
        · rcases evalN_or_true_inv hor2 with ⟨m7, hm7, her2⟩ | ⟨_, m7, _, hm7, _, hor3⟩
          · rcases evalN_global_inv her2 with ⟨m8, hm8, evs, ed, hevs, helook, _, hebody⟩
            rw [hp.l_eta_rec_p] at helook; injection helook with hed'; subst hed'
            rcases evalListN_3_inv hevs with ⟨_, _, _, _, _, _, e1, e2, e3, rfl, he1, he2, he3⟩
            cases evalN_var_eq he1 rfl; cases evalN_var_eq he2 rfl; cases evalN_var_eq he3 rfl
            exact TT.defeq_symm (evalN_eta_rec_sound hp ih
              (Nat.le_of_lt (Nat.lt_trans hm8 (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm4lt)))))
              hws hwb hwa hebody)
          · rcases evalN_or_true_inv hor3 with ⟨m8, hm8, hes1⟩ | ⟨_, m8, _, hm8, _, hor4⟩
            · rcases evalN_global_inv hes1 with ⟨m9, hm9, evs, ed, hevs, helook, _, hebody⟩
              rw [hp.l_eta_struct_p] at helook; injection helook with hed'; subst hed'
              rcases evalListN_3_inv hevs with ⟨_, _, _, _, _, _, e1, e2, e3, rfl, he1, he2, he3⟩
              cases evalN_var_eq he1 rfl; cases evalN_var_eq he2 rfl; cases evalN_var_eq he3 rfl
              exact evalN_eta_struct_sound hp ih
                (Nat.le_of_lt (Nat.lt_trans hm9 (Nat.lt_trans hm8 (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm4lt))))))
                hws hwa hwb hebody
            · rcases evalN_or_true_inv hor4 with ⟨m9, hm9, hes2⟩ | ⟨_, m9, _, hm9, _, hunit⟩
              · rcases evalN_global_inv hes2 with ⟨m10, hm10, evs, ed, hevs, helook, _, hebody⟩
                rw [hp.l_eta_struct_p] at helook; injection helook with hed'; subst hed'
                rcases evalListN_3_inv hevs with ⟨_, _, _, _, _, _, e1, e2, e3, rfl, he1, he2, he3⟩
                cases evalN_var_eq he1 rfl; cases evalN_var_eq he2 rfl; cases evalN_var_eq he3 rfl
                exact TT.defeq_symm (evalN_eta_struct_sound hp ih
                  (Nat.le_of_lt (Nat.lt_trans hm10 (Nat.lt_trans hm9 (Nat.lt_trans hm8 (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm4lt)))))))
                  hws hwb hwa hebody)
              · rcases evalN_global_inv hunit with ⟨m10, hm10, uvs, ud, huvs, hulook, _, hubody⟩
                rw [hp.l_unit_like_p] at hulook; injection hulook with hud'; subst hud'
                rcases evalListN_3_inv huvs with ⟨_, _, _, _, _, _, u1, u2, u3, rfl, hu1, hu2, hu3⟩
                cases evalN_var_eq hu1 rfl; cases evalN_var_eq hu2 rfl; cases evalN_var_eq hu3 rfl
                exact evalN_unit_like_sound hp ih
                  (Nat.le_of_lt (Nat.lt_trans hm10 (Nat.lt_trans hm9 (Nat.lt_trans hm8 (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm4lt)))))))
                  hws hwa hwb hubody

private theorem evalN_structural_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwa : WFVal a) (hwb : WFVal b)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("a", a), ("b", b)]
      fn_structural.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b := by
  have callRest : ∀ {k : Nat} {env : Env}, k < n →
      lookupEnv env "s" = some (mkScope E Δ Γ) →
      lookupEnv env "a" = some a → lookupEnv env "b" = some b →
      EvalN p k env (Expr.global "structural-rest" [Expr.var "s", Expr.var "a", Expr.var "b"])
        (Result.val (Val.con "True" [])) →
      TT.DefEq E Δ Γ a b := by
    intro k env hk hs ha hb hsr
    rcases evalN_global_inv hsr with ⟨k', hk', rvs, rd, hrvs, hrlook, _, hrbody⟩
    rw [hp.l_structural_rest] at hrlook; injection hrlook with hrd'; subst hrd'
    rcases evalListN_3_inv hrvs with ⟨_, _, _, _, _, _, r1, r2, r3, rfl, hr1, hr2, hr3⟩
    cases evalN_var_eq hr1 hs; cases evalN_var_eq hr2 ha; cases evalN_var_eq hr3 hb
    exact evalN_structural_rest_sound hp ih (Nat.le_of_lt (Nat.lt_trans hk' hk)) hws hwa hwb hrbody
  unfold fn_structural at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, va, hva, hma⟩
  cases evalN_var_eq hva rfl
  have hm1lt : m1 < n := Nat.lt_of_lt_of_le hm1 hm
  cases hma with
  | conHit m2 _ _ _ _ _ _ svargs _ seq slen hmb_e => -- Sort u
    rcases vargs_1 slen with ⟨u, rfl⟩; subst seq
    rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
    cases evalN_var_eq hvb rfl
    cases hmb with
    | conHit _ _ _ _ _ _ _ tvargs _ teq tlen hle =>
      rcases vargs_1 tlen with ⟨v, rfl⟩; subst teq
      rcases evalN_global_inv hle with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [hp.l_level_equiv] at hllook; injection hllook with hld'; subst hld'
      rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
      cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl
      exact TT.c_sort (evalN_to_eval hlbody)
    | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
      rcases matchClauseN_default_inv hmb2 with ⟨m4, hm4, hsr⟩
      exact callRest (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1lt)))) rfl rfl rfl hsr
  | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
    cases hma2 with
    | conHit m2 _ _ _ _ _ _ lvargs _ leq llen hmb_e => -- Lam da ba
      rcases vargs_2 llen with ⟨da, ba, rfl⟩; subst leq
      rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
      cases evalN_var_eq hvb rfl
      cases hmb with
      | conHit m4 _ _ _ _ _ _ tvargs _ teq tlen hbd =>
        rcases vargs_2 tlen with ⟨db, bb, rfl⟩; subst teq
        rcases evalN_global_inv hbd with ⟨m5, hm5, bvs, bd, hbvs, hblook, _, hbbody⟩
        rw [hp.l_binder_defeq] at hblook; injection hblook with hbd'; subst hbd'
        rcases evalListN_5_inv hbvs with ⟨_, _, _, _, _, _, _, _, _, _, b1, b2, b3, b4, b5, rfl, hb1, hb2, hb3, hb4, hb5⟩
        cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; cases evalN_var_eq hb3 rfl
        cases evalN_var_eq hb4 rfl; cases evalN_var_eq hb5 rfl
        have hm5le : m5 ≤ n := Nat.le_of_lt (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
          (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt)))))
        rcases evalN_binder_defeq_sound hp ih hm5le hws (wf_mem0 hp hwa) (wf_mem1 hp hwa) (wf_mem0 hp hwb) (wf_mem1 hp hwb) hbbody with ⟨hda, oa, ob, hoa, hob, hbo⟩
        exact TT.c_lam hda hoa hob hbo
      | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
        rcases matchClauseN_default_inv hmb2 with ⟨m4, hm4, hsr⟩
        exact callRest (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3
          (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt))))) rfl rfl rfl hsr
    | conMiss _ _ _ _ _ _ _ _ _ hma3 =>
      cases hma3 with
      | conHit m2 _ _ _ _ _ _ pvargs _ peq plen hmb_e => -- Pi da ba
        rcases vargs_2 plen with ⟨da, ba, rfl⟩; subst peq
        rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
        cases evalN_var_eq hvb rfl
        cases hmb with
        | conHit m4 _ _ _ _ _ _ tvargs _ teq tlen hbd =>
          rcases vargs_2 tlen with ⟨db, bb, rfl⟩; subst teq
          rcases evalN_global_inv hbd with ⟨m5, hm5, bvs, bd, hbvs, hblook, _, hbbody⟩
          rw [hp.l_binder_defeq] at hblook; injection hblook with hbd'; subst hbd'
          rcases evalListN_5_inv hbvs with ⟨_, _, _, _, _, _, _, _, _, _, b1, b2, b3, b4, b5, rfl, hb1, hb2, hb3, hb4, hb5⟩
          cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; cases evalN_var_eq hb3 rfl
          cases evalN_var_eq hb4 rfl; cases evalN_var_eq hb5 rfl
          have hm5le : m5 ≤ n := Nat.le_of_lt (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt))))))
          rcases evalN_binder_defeq_sound hp ih hm5le hws (wf_mem0 hp hwa) (wf_mem1 hp hwa) (wf_mem0 hp hwb) (wf_mem1 hp hwb) hbbody with ⟨hda, oa, ob, hoa, hob, hbo⟩
          exact TT.c_pi hda hoa hob hbo
        | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
          rcases matchClauseN_default_inv hmb2 with ⟨m4, hm4, hsr⟩
          exact callRest (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt)))))) rfl rfl rfl hsr
      | conMiss _ _ _ _ _ _ _ _ _ hma4 =>
        cases hma4 with
        | conHit m2 _ _ _ _ _ _ fvargs _ feq flen hmb_e => -- FVar j
          rcases vargs_1 flen with ⟨j, rfl⟩; subst feq
          rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
          cases evalN_var_eq hvb rfl
          have hm3lt : m3 < n := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt))))
          cases hmb with
          | conHit m4 _ _ _ _ _ _ tvargs _ teq tlen hor =>
            rcases vargs_1 tlen with ⟨k, rfl⟩; subst teq
            rcases evalN_or_true_inv hor with ⟨_, _, hjk⟩ | ⟨_, m5, _, hm5, _, hsr⟩
            · rcases evalN_int_eq_true_inv hjk with ⟨_, _, _, _, jI, kI, hj, hk, hjk_eq⟩
              cases evalN_var_eq hj rfl; cases evalN_var_eq hk rfl; subst hjk_eq
              exact TT.defeq_refl
            · exact callRest (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)) rfl rfl rfl hsr
          | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
            rcases matchClauseN_default_inv hmb2 with ⟨m4, hm4, hsr⟩
            exact callRest (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)) rfl rfl rfl hsr
        | conMiss _ _ _ _ _ _ _ _ _ hma5 =>
          cases hma5 with
          | conHit m2 _ _ _ _ _ _ cvargs _ ceq clen hmb_e => -- Const n ls
            rcases vargs_2 clen with ⟨n1, ls, rfl⟩; subst ceq
            rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
            cases evalN_var_eq hvb rfl
            have hm3lt : m3 < n := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt)))))
            cases hmb with
            | conHit m4 _ _ _ _ _ _ tvargs _ teq tlen hor =>
              rcases vargs_2 tlen with ⟨n2, ms, rfl⟩; subst teq
              rcases evalN_or_true_inv hor with ⟨_, _, hand⟩ | ⟨_, m5, _, hm5, _, hsr⟩
              · rcases evalN_and_true_inv hand with ⟨_, _, _, _, heq_nm, hlv⟩
                rcases evalN_equal_true_inv heq_nm with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
                cases evalN_var_eq hu1 rfl; cases evalN_var_eq hu2 rfl; subst hu_eq
                rcases evalN_global_inv hlv with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
                rw [hp.l_levels_equiv_p] at hllook; injection hllook with hld'; subst hld'
                rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
                cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl
                exact TT.c_const (evalN_to_eval hlbody)
              · exact callRest (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)) rfl rfl rfl hsr
            | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
              rcases matchClauseN_default_inv hmb2 with ⟨m4, hm4, hsr⟩
              exact callRest (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)) rfl rfl rfl hsr
          | conMiss _ _ _ _ _ _ _ _ _ hma6 =>
            cases hma6 with
            | conHit m2 _ _ _ _ _ _ pvargs _ peq plen hmb_e => -- Proj sa ia xa
              rcases vargs_3 plen with ⟨sa, ia, xa, rfl⟩; subst peq
              rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
              cases evalN_var_eq hvb rfl
              have hm3lt : m3 < n := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) hm1lt))))))
              cases hmb with
              | conHit m4 _ _ _ _ _ _ tvargs _ teq tlen hor =>
                rcases vargs_3 tlen with ⟨sb, ib, xb, rfl⟩; subst teq
                rcases evalN_or_true_inv hor with ⟨m5, hm5, hand1⟩ | ⟨_, m5, _, hm5, _, hsr⟩
                · rcases evalN_and_true_inv hand1 with ⟨_, m6, _, hm6, heq_s, hand2⟩
                  rcases evalN_equal_true_inv heq_s with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
                  cases evalN_var_eq hu1 rfl; cases evalN_var_eq hu2 rfl; subst hu_eq
                  rcases evalN_and_true_inv hand2 with ⟨_, m7, _, hm7, heq_i, hde_x⟩
                  rcases evalN_int_eq_true_inv heq_i with ⟨_, _, _, _, i1, i2, hi1, hi2, hi_eq⟩
                  cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl; subst hi_eq
                  rcases evalN_global_inv hde_x with ⟨m8, hm8, dvs, dd, hdvs, hdlook, _, hdbody⟩
                  rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
                  rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds0, dx1, dx2, rfl, hds0, hdx1, hdx2⟩
                  cases evalN_var_eq hds0 rfl; cases evalN_var_eq hdx1 rfl; cases evalN_var_eq hdx2 rfl
                  have hm8lt : m8 < n :=
                    Nat.lt_trans hm8 (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5
                      (Nat.lt_trans (Nat.lt_succ_self _) hm3lt))))
                  exact TT.c_proj (ih.defeq hm8lt hws (wf_mem2 hp hwa) (wf_mem2 hp hwb) hdbody)
                · exact callRest (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)) rfl rfl rfl hsr
              | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
                rcases matchClauseN_default_inv hmb2 with ⟨m4, hm4, hsr⟩
                exact callRest (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)) rfl rfl rfl hsr
            | conMiss _ _ _ _ _ _ _ _ _ hma7 =>
              cases hma7 with
              | conHit m2 _ _ _ _ _ _ avargs _ aeq alen hmb_e => -- App f x
                rcases vargs_2 alen with ⟨f, x, rfl⟩; subst aeq
                rcases evalN_matchE_inv hmb_e with ⟨m3, hm3, vb, hvb, hmb⟩
                cases evalN_var_eq hvb rfl
                have hm3lt : m3 < n := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt)))))))
                cases hmb with
                | conHit m4 _ _ _ _ _ _ tvargs _ teq tlen hor =>
                  rcases vargs_2 tlen with ⟨g, y, rfl⟩; subst teq
                  rcases evalN_or_true_inv hor with ⟨m5, hm5, hac⟩ | ⟨_, m5, _, hm5, _, hsr⟩
                  · rcases evalN_global_inv hac with ⟨m6, hm6, avs, ad, havs, halook, _, habody⟩
                    rw [hp.l_app_congruence_p] at halook; injection halook with had'; subst had'
                    rcases evalListN_3_inv havs with ⟨_, _, _, _, _, _, a1, a2, a3, rfl, ha1, ha2, ha3⟩
                    cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl; cases evalN_var_eq ha3 rfl
                    exact evalN_app_congruence_sound hp ih
                      (Nat.le_of_lt (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)))) hws hwa hwb habody
                  · exact callRest (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)) rfl rfl rfl hsr
                | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
                  rcases matchClauseN_default_inv hmb2 with ⟨m4, hm4, hsr⟩
                  exact callRest (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)) rfl rfl rfl hsr
              | conMiss _ _ _ _ _ _ _ _ _ hma8 =>
                rcases matchClauseN_default_inv hma8 with ⟨m2, hm2, hsr⟩
                exact callRest (Nat.lt_trans hm2 (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt)))))))) rfl rfl rfl hsr

private theorem evalN_delta_step_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwa : WFVal a) (hwb : WFVal b)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("a", a), ("b", b)]
      fn_delta_step.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b := by
  unfold fn_delta_step at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vda, hvda, hmda⟩
  rcases evalN_global_inv hvda with ⟨_, _, d1vs, d1d, hd1vs, hd1look, _, hd1body⟩
  rw [hp.l_delta_info] at hd1look; injection hd1look with hd1d'; subst hd1d'
  rcases evalListN_2_inv hd1vs with ⟨_, _, _, _, s1, a1, rfl, hs1, ha1⟩
  cases evalN_var_eq hs1 rfl; cases evalN_var_eq ha1 rfl
  have hm1lt : m1 < n := Nat.lt_of_lt_of_le hm1 hm
  cases hmda with
  | conHit m2 _ _ _ _ _ _ _ _ _ _ hdb_e => -- delta-info s a = None
    rcases evalN_matchE_inv hdb_e with ⟨m3, hm3, vdb, hvdb, hmdb⟩
    rcases evalN_global_inv hvdb with ⟨_, _, d2vs, d2d, hd2vs, hd2look, _, hd2body⟩
    rw [hp.l_delta_info] at hd2look; injection hd2look with hd2d'; subst hd2d'
    rcases evalListN_2_inv hd2vs with ⟨_, _, _, _, s2, b2, rfl, hs2, hb2⟩
    cases evalN_var_eq hs2 rfl; cases evalN_var_eq hb2 rfl
    cases hmdb with
    | conHit m4 _ _ _ _ _ _ _ _ _ _ hstr =>
      rcases evalN_global_inv hstr with ⟨m5, hm5, svs, sd, hsvs, hslook, _, hsbody⟩
      rw [hp.l_structural] at hslook; injection hslook with hsd'; subst hsd'
      rcases evalListN_3_inv hsvs with ⟨_, _, _, _, _, _, st1, st2, st3, rfl, hst1, hst2, hst3⟩
      cases evalN_var_eq hst1 rfl; cases evalN_var_eq hst2 rfl; cases evalN_var_eq hst3 rfl
      exact evalN_structural_sound hp ih
        (Nat.le_of_lt (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
          (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1lt))))) hws hwa hwb hsbody
    | conMiss _ _ _ _ _ _ _ _ _ hmdb2 =>
      cases hmdb2 with
      | conHit m4 _ _ _ _ _ _ cbvargs _ cbeq cblen hde =>
        rcases vargs_1 cblen with ⟨cb, rfl⟩; subst cbeq
        rcases evalN_global_inv hde with ⟨m5, hm5, dvs, dd, hdvs, hdlook, _, hdbody⟩
        rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
        rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, da0, ub, rfl, hds, hda0, hub⟩
        cases evalN_var_eq hds rfl; cases evalN_var_eq hda0 rfl
        rcases evalN_global_inv hub with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
        rw [hp.l_unfold] at hulook; injection hulook with hud'; subst hud'
        rcases evalListN_2_inv huvs with ⟨_, _, _, _, uc, ue, rfl, huc, hue⟩
        cases evalN_var_eq huc rfl; cases evalN_var_eq hue rfl
        have hunf : TT.DefEq E Δ Γ b ub := evalN_unfold_sound hp hd2body hubody
        have hcb_wf : WFVal cb := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwb) hd2body)
        have hub_wf : WFVal ub := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hcb_wf hwb) hubody
        have hm5lt : m5 < n :=
          Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1lt))))
        exact TT.defeq_trans (ih.defeq hm5lt hws hwa hub_wf hdbody) (TT.defeq_symm hunf)
      | conMiss _ _ _ _ _ _ _ _ _ hmdb3 => exact absurd hmdb3 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmda2 =>
    cases hmda2 with
    | conHit m2 _ _ _ _ _ _ cavargs _ caeq calen hdb_e => -- delta-info s a = Some ca
      rcases vargs_1 calen with ⟨ca, rfl⟩; subst caeq
      rcases evalN_matchE_inv hdb_e with ⟨m3, hm3, vdb, hvdb, hmdb⟩
      rcases evalN_global_inv hvdb with ⟨_, _, d2vs, d2d, hd2vs, hd2look, _, hd2body⟩
      rw [hp.l_delta_info] at hd2look; injection hd2look with hd2d'; subst hd2d'
      rcases evalListN_2_inv hd2vs with ⟨_, _, _, _, s2, b2, rfl, hs2, hb2⟩
      cases evalN_var_eq hs2 rfl; cases evalN_var_eq hb2 rfl
      have hm3lt : m3 < n := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt))
      cases hmdb with
      | conHit m4 _ _ _ _ _ _ _ _ _ _ hde =>
        rcases evalN_global_inv hde with ⟨m5, hm5, dvs, dd, hdvs, hdlook, _, hdbody⟩
        rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
        rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, ua, db0, rfl, hds, hua, hdb0⟩
        cases evalN_var_eq hds rfl; cases evalN_var_eq hdb0 rfl
        rcases evalN_global_inv hua with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
        rw [hp.l_unfold] at hulook; injection hulook with hud'; subst hud'
        rcases evalListN_2_inv huvs with ⟨_, _, _, _, uc, ue, rfl, huc, hue⟩
        cases evalN_var_eq huc rfl; cases evalN_var_eq hue rfl
        have hunf : TT.DefEq E Δ Γ a ua := evalN_unfold_sound hp hd1body hubody
        have hca_wf : WFVal ca := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwa) hd1body)
        have hua_wf : WFVal ua := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hca_wf hwa) hubody
        exact TT.defeq_trans hunf (ih.defeq (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)) hws hua_wf hwb hdbody)
      | conMiss _ _ _ _ _ _ _ _ _ hmdb2 =>
        cases hmdb2 with
        | conHit m4 _ _ _ _ _ _ cbvargs _ cbeq cblen hor1 =>
          rcases vargs_1 cblen with ⟨cb, rfl⟩; subst cbeq
          have hm4lt : m4 < n := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)
          rcases evalN_or_true_inv hor1 with ⟨_, _, hsce⟩ | ⟨_, m5, _, hm5, _, hor2⟩
          · rcases evalN_global_inv hsce with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
            rw [hp.l_same_const_equiv_p] at hslook; injection hslook with hsd'; subst hsd'
            rcases evalListN_2_inv hsvs with ⟨_, _, _, _, sa0, sb0, rfl, hsa0, hsb0⟩
            cases evalN_var_eq hsa0 rfl; cases evalN_var_eq hsb0 rfl
            exact evalN_same_const_equiv_sound hp hsbody
          · rcases evalN_or_true_inv hor2 with ⟨m6, hm6, hand1⟩ | ⟨_, m6, _, hm6, _, hord⟩
            · rcases evalN_and_true_inv hand1 with ⟨_, m7, _, hm7, _, hand2⟩
              rcases evalN_and_true_inv hand2 with ⟨_, m8, _, hm8, _, hand3⟩
              rcases evalN_and_true_inv hand3 with ⟨_, m9, _, hm9, _, hac⟩
              rcases evalN_global_inv hac with ⟨m10, hm10, avs, ad, havs, halook, _, habody⟩
              rw [hp.l_app_congruence_p] at halook; injection halook with had'; subst had'
              rcases evalListN_3_inv havs with ⟨_, _, _, _, _, _, a1, a2, a3, rfl, ha1, ha2, ha3⟩
              cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl; cases evalN_var_eq ha3 rfl
              exact evalN_app_congruence_sound hp ih
                (Nat.le_of_lt (Nat.lt_trans hm10 (Nat.lt_trans hm9 (Nat.lt_trans hm8
                  (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm4lt))))))) hws hwa hwb habody
            · rcases evalN_matchE_inv hord with ⟨m7, hm7, _, _, hmo⟩
              have hm7lt : m7 < n := Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm4lt))
              cases hmo with
              | conHit m8 _ _ _ _ _ _ _ _ _ _ hgt =>
                rcases evalN_global_inv hgt with ⟨m9, hm9, dvs, dd, hdvs, hdlook, _, hdbody⟩
                rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
                rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, ua, db0, rfl, hds, hua, hdb0⟩
                cases evalN_var_eq hds rfl; cases evalN_var_eq hdb0 rfl
                rcases evalN_global_inv hua with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
                rw [hp.l_unfold] at hulook; injection hulook with hud'; subst hud'
                rcases evalListN_2_inv huvs with ⟨_, _, _, _, uc, ue, rfl, huc, hue⟩
                cases evalN_var_eq huc rfl; cases evalN_var_eq hue rfl
                have hca_wf : WFVal ca := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwa) hd1body)
                have hua_wf : WFVal ua := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hca_wf hwa) hubody
                exact TT.defeq_trans (evalN_unfold_sound hp hd1body hubody)
                  (ih.defeq (Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self _) hm7lt)) hws hua_wf hwb hdbody)
              | conMiss _ _ _ _ _ _ _ _ _ hmo2 =>
                cases hmo2 with
                | conHit m8 _ _ _ _ _ _ _ _ _ _ hlt =>
                  rcases evalN_global_inv hlt with ⟨m9, hm9, dvs, dd, hdvs, hdlook, _, hdbody⟩
                  rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
                  rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, da0, ub, rfl, hds, hda0, hub⟩
                  cases evalN_var_eq hds rfl; cases evalN_var_eq hda0 rfl
                  rcases evalN_global_inv hub with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
                  rw [hp.l_unfold] at hulook; injection hulook with hud'; subst hud'
                  rcases evalListN_2_inv huvs with ⟨_, _, _, _, uc, ue, rfl, huc, hue⟩
                  cases evalN_var_eq huc rfl; cases evalN_var_eq hue rfl
                  have hcb_wf : WFVal cb := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwb) hd2body)
                  have hub_wf : WFVal ub := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hcb_wf hwb) hubody
                  exact TT.defeq_trans
                    (ih.defeq (Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm7lt))) hws hwa hub_wf hdbody)
                    (TT.defeq_symm (evalN_unfold_sound hp hd2body hubody))
                | conMiss _ _ _ _ _ _ _ _ _ hmo3 =>
                  cases hmo3 with
                  | conHit m8 _ _ _ _ _ _ _ _ _ _ heq =>
                    rcases evalN_global_inv heq with ⟨m9, hm9, dvs, dd, hdvs, hdlook, _, hdbody⟩
                    rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
                    rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, ua, ub, rfl, hds, hua, hub⟩
                    cases evalN_var_eq hds rfl
                    rcases evalN_global_inv hua with ⟨_, _, u1vs, u1d, hu1vs, hu1look, _, hu1body⟩
                    rw [hp.l_unfold] at hu1look; injection hu1look with hu1d'; subst hu1d'
                    rcases evalListN_2_inv hu1vs with ⟨_, _, _, _, uc1, ue1, rfl, huc1, hue1⟩
                    cases evalN_var_eq huc1 rfl; cases evalN_var_eq hue1 rfl
                    rcases evalN_global_inv hub with ⟨_, _, u2vs, u2d, hu2vs, hu2look, _, hu2body⟩
                    rw [hp.l_unfold] at hu2look; injection hu2look with hu2d'; subst hu2d'
                    rcases evalListN_2_inv hu2vs with ⟨_, _, _, _, uc2, ue2, rfl, huc2, hue2⟩
                    cases evalN_var_eq huc2 rfl; cases evalN_var_eq hue2 rfl
                    have hca_wf : WFVal ca := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwa) hd1body)
                    have hua_wf : WFVal ua := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hca_wf hwa) hu1body
                    have hcb_wf : WFVal cb := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwb) hd2body)
                    have hub_wf : WFVal ub := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hcb_wf hwb) hu2body
                    exact TT.defeq_trans (evalN_unfold_sound hp hd1body hu1body)
                      (TT.defeq_trans
                        (ih.defeq (Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self _)
                          (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm7lt)))) hws hua_wf hub_wf hdbody)
                        (TT.defeq_symm (evalN_unfold_sound hp hd2body hu2body)))
                  | conMiss _ _ _ _ _ _ _ _ _ hmo4 => exact absurd hmo4 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmdb3 => exact absurd hmdb3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmda3 => exact absurd hmda3 matchClauseN_nil_false

private theorem evalN_nat_step_now_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {side other r : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwside : WFVal side)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("side", side), ("other", other)]
      fn_nat_step_now.body (Result.val (Val.con "Some" [r]))) :
    TT.DefEq E Δ Γ side r := by
  unfold fn_nat_step_now at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, _, _, hmc⟩
  cases hmc with
  | conHit m2 _ _ _ _ _ _ _ _ _ _ hns =>
    rcases evalN_global_inv hns with ⟨m3, hm3, nvs, nd, hnvs, hnlook, hnlen, hnbody⟩
    rcases evalListN_2_inv hnvs with ⟨_, _, _, _, n1, n2, rfl, hn1, hn2⟩
    cases evalN_var_eq hn1 rfl; cases evalN_var_eq hn2 rfl
    exact hp.natStepSound hnlook hnlen hws hwside
      (fun hm' hws' hwe' hw => ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm' (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self m2) hm1))) hm) hws' hwe' hw)
      hnbody
  | conMiss _ _ _ _ _ _ _ _ _ hmc2 =>
    cases hmc2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hnone =>
      rcases evalN_con_inv hnone with ⟨_, _, _, _, hr⟩; simp at hr
    | conMiss _ _ _ _ _ _ _ _ _ hmc3 => exact absurd hmc3 matchClauseN_nil_false

private theorem evalN_lazy_delta_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwa : WFVal a) (hwb : WFVal b)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("a", a), ("b", b)]
      fn_lazy_delta.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b := by
  unfold fn_lazy_delta at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m1, hm1, ra, hra, hlet2⟩
  rcases evalN_global_inv hra with ⟨m1a, hm1a, r1vs, r1d, hr1vs, hr1look, _, hr1body⟩
  rw [hp.l_nat_step_now] at hr1look; injection hr1look with hr1d'; subst hr1d'
  rcases evalListN_3_inv hr1vs with ⟨_, _, _, _, _, _, rs1, ra1, rb1, rfl, hrs1, hra1, hrb1⟩
  cases evalN_var_eq hrs1 rfl; cases evalN_var_eq hra1 rfl; cases evalN_var_eq hrb1 rfl
  rcases evalN_letE_inv hlet2 with ⟨m2, hm2, rb, hrb, hmatch1⟩
  rcases evalN_global_inv hrb with ⟨m2a, hm2a, r2vs, r2d, hr2vs, hr2look, _, hr2body⟩
  rw [hp.l_nat_step_now] at hr2look; injection hr2look with hr2d'; subst hr2d'
  rcases evalListN_3_inv hr2vs with ⟨_, _, _, _, _, _, rs2, rb2, ra2, rfl, hrs2, hrb2, hra2⟩
  cases evalN_var_eq hrs2 rfl; cases evalN_var_eq hrb2 rfl; cases evalN_var_eq hra2 rfl
  rcases evalN_matchE_inv hmatch1 with ⟨m3, hm3, vra, hvra, hmra⟩
  cases evalN_var_eq hvra rfl
  have hm3lt : m3 < n := Nat.lt_of_lt_of_le (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)) hm
  have hm1ale : m1a ≤ n := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm1a hm1) hm)
  have hm2ale : m2a ≤ n := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm2a (Nat.lt_trans hm2 hm1)) hm)
  cases hmra with
  | conHit m4 _ _ _ _ _ _ avargs _ aeq alen hmatch2 =>
    rcases vargs_1 alen with ⟨a1, rfl⟩; subst aeq
    have ha_a1 : TT.DefEq E Δ Γ a a1 := evalN_nat_step_now_sound hp ih hm1ale hws hwa hr1body
    have ha1_wf : WFVal a1 := wf_mem0 hp (hp.wf_eval hp.l_nat_step_now (by simp) (wf_args3 hws hwa hwb) hr1body)
    rcases evalN_matchE_inv hmatch2 with ⟨m5, hm5, vrb, hvrb, hmrb⟩
    cases evalN_var_eq hvrb rfl
    cases hmrb with
    | conHit m6 _ _ _ _ _ _ bvargs _ beq blen hde =>
      rcases vargs_1 blen with ⟨b1, rfl⟩; subst beq
      have hb_b1 : TT.DefEq E Δ Γ b b1 := evalN_nat_step_now_sound hp ih hm2ale hws hwb hr2body
      have hb1_wf : WFVal b1 := wf_mem0 hp (hp.wf_eval hp.l_nat_step_now (by simp) (wf_args3 hws hwb hwa) hr2body)
      rcases evalN_global_inv hde with ⟨m7, hm7, dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
      rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, da', db', rfl, hds, hda', hdb'⟩
      cases evalN_var_eq hds rfl; cases evalN_var_eq hda' rfl; cases evalN_var_eq hdb' rfl
      exact TT.defeq_trans ha_a1 (TT.defeq_trans
        (ih.defeq (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
          (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)))) hws ha1_wf hb1_wf hdbody)
        (TT.defeq_symm hb_b1))
    | conMiss _ _ _ _ _ _ _ _ _ hmrb2 =>
      cases hmrb2 with
      | conHit m6 _ _ _ _ _ _ _ _ _ _ hde =>
        rcases evalN_global_inv hde with ⟨m7, hm7, dvs, dd, hdvs, hdlook, _, hdbody⟩
        rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
        rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, da', db', rfl, hds, hda', hdb'⟩
        cases evalN_var_eq hds rfl; cases evalN_var_eq hda' rfl; cases evalN_var_eq hdb' rfl
        exact TT.defeq_trans ha_a1 (ih.defeq (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
          (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt))))) hws ha1_wf hwb hdbody)
      | conMiss _ _ _ _ _ _ _ _ _ hmrb3 => exact absurd hmrb3 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmra2 =>
    cases hmra2 with
    | conHit m4 _ _ _ _ _ _ _ _ _ _ hmatch2 =>
      rcases evalN_matchE_inv hmatch2 with ⟨m5, hm5, vrb, hvrb, hmrb⟩
      cases evalN_var_eq hvrb rfl
      cases hmrb with
      | conHit m6 _ _ _ _ _ _ bvargs _ beq blen hde =>
        rcases vargs_1 blen with ⟨b1, rfl⟩; subst beq
        have hb_b1 : TT.DefEq E Δ Γ b b1 := evalN_nat_step_now_sound hp ih hm2ale hws hwb hr2body
        have hb1_wf : WFVal b1 := wf_mem0 hp (hp.wf_eval hp.l_nat_step_now (by simp) (wf_args3 hws hwb hwa) hr2body)
        rcases evalN_global_inv hde with ⟨m7, hm7, dvs, dd, hdvs, hdlook, _, hdbody⟩
        rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
        rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, da', db', rfl, hds, hda', hdb'⟩
        cases evalN_var_eq hds rfl; cases evalN_var_eq hda' rfl; cases evalN_var_eq hdb' rfl
        exact TT.defeq_trans
          (ih.defeq (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt))))) hws hwa hb1_wf hdbody)
          (TT.defeq_symm hb_b1)
      | conMiss _ _ _ _ _ _ _ _ _ hmrb2 =>
        cases hmrb2 with
        | conHit m6 _ _ _ _ _ _ _ _ _ _ hds =>
          rcases evalN_global_inv hds with ⟨m7, hm7, dvs, dd, hdvs, hdlook, _, hdbody⟩
          rw [hp.l_delta_step] at hdlook; injection hdlook with hdd'; subst hdd'
          rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, da', db', rfl, hds', hda', hdb'⟩
          cases evalN_var_eq hds' rfl; cases evalN_var_eq hda' rfl; cases evalN_var_eq hdb' rfl
          exact evalN_delta_step_sound hp ih
            (Nat.le_of_lt (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5
                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt))))))) hws hwa hwb hdbody
        | conMiss _ _ _ _ _ _ _ _ _ hmrb3 => exact absurd hmrb3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmra3 => exact absurd hmra3 matchClauseN_nil_false

private theorem evalN_beta_zeta_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ {m : Nat} {E Δ : Val} {Γ : CtxData} {e e' : Val},
      WFVal (mkScope E Δ Γ) → WFVal e →
      EvalN p m [("s", mkScope E Δ Γ), ("e", e)] fn_beta_zeta.body (Result.val e') →
      TT.DefEq E Δ Γ e e' ∧ WFVal e' := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro E Δ Γ e e' hs he h
    unfold fn_beta_zeta at h; dsimp only at h
    rcases evalN_letE_inv h with ⟨m1, hm1, f, hf, hlet2⟩
    rcases evalN_global_inv hf with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
    rw [hp.l_app_head] at hhlook; injection hhlook with hhd; subst hhd
    rcases evalListN_1_inv hhvs with ⟨_, _, h1, rfl, hh1⟩; cases evalN_var_eq hh1 rfl
    rcases evalN_letE_inv hlet2 with ⟨m2, hm2, argsV, hargsV, hmatch⟩
    rcases evalN_global_inv hargsV with ⟨_, _, avs, ad, havs, halook, _, habody⟩
    rw [hp.l_app_args] at halook; injection halook with had; subst had
    rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
    rcases evalN_app_args_inv hp habody with ⟨hd_e, args, rfl, he_eq, hnot_e⟩
    have hf_eq : f = hd_e := by rw [he_eq] at hhbody; exact evalN_app_head_unique hp hnot_e hhbody
    subst hf_eq
    have he_wf := he; rw [he_eq] at he_wf; rcases wf_applyArgs_inv hp he_wf with ⟨hwf_f, hwf_args⟩
    rcases evalN_matchE_inv hmatch with ⟨m3, hm3, vf, hvf, hmf⟩
    cases evalN_var_eq hvf rfl
    have hm3lt : m3 < m := Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1)
    cases hmf with
    | conHit m4 _ _ _ _ _ _ lvargs _ leq llen hlam => -- Lam d b
      rcases vargs_2 llen with ⟨d, b, rfl⟩; subst leq
      rcases evalN_matchE_inv hlam with ⟨m5, hm5, va, hva, hma⟩
      cases evalN_var_eq hva rfl
      cases args with
      | nil =>
        rcases matchClauseN_con_miss (by decide) hma with ⟨_, _, hma2⟩
        rcases matchClauseN_con_hit rfl hma2 with ⟨_, _, hret⟩
        cases evalN_var_eq hret rfl
        exact ⟨TT.defeq_refl, he⟩
      | cons a rest =>
        rcases matchClauseN_con_hit rfl hma with ⟨m6, hm6, hrec⟩
        rcases evalN_global_inv hrec with ⟨m7, hm7, bzvs, bzd, hbzvs, hbzlook, _, hbzbody⟩
        rw [hp.l_beta_zeta] at hbzlook; injection hbzlook with hbzd'; subst hbzd'
        rcases evalListN_2_inv hbzvs with ⟨_, _, _, _, bzs, bze, rfl, hbzs, hbze⟩
        cases evalN_var_eq hbzs rfl
        rcases evalN_global_inv hbze with ⟨_, _, apvs, apd, hapvs, haplook, _, hapbody⟩
        rw [hp.l_apply_args] at haplook; injection haplook with hapd'; subst hapd'
        rcases evalListN_2_inv hapvs with ⟨_, _, _, _, ap1, ap2, rfl, hap1, hap2⟩
        cases evalN_var_eq hap2 rfl
        rcases evalN_global_inv hap1 with ⟨_, _, ivs, id0, hivs, hilook, _, hibody⟩
        rw [hp.l_instantiate] at hilook; injection hilook with hid0'; subst hid0'
        rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
        cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl
        have hap_eq := evalN_apply_args_inv hp hapbody; subst hap_eq
        have hstep_de : TT.DefEq E Δ Γ e (applyArgs ap1 rest) := by
          rw [he_eq]; dsimp only [applyArgs]
          exact defeq_applyArgs rest (TT.defeq_of_reduces (TT.r_beta (evalN_to_eval hibody)))
        have hap1_wf : WFVal ap1 :=
          hp.wf_eval hp.l_instantiate (by simp) (wf_args2 (wf_mem1 hp hwf_f) (hwf_args a (List.Mem.head _))) hibody
        have hnext_wf : WFVal (applyArgs ap1 rest) :=
          wf_applyArgs hp hap1_wf (fun u hu => hwf_args u (List.Mem.tail _ hu))
        have hm7lt : m7 < m :=
          Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)))
        rcases ihm m7 hm7lt hs hnext_wf hbzbody with ⟨hrec_de, hwfe'⟩
        exact ⟨TT.defeq_trans hstep_de hrec_de, hwfe'⟩
    | conMiss _ _ _ _ _ _ _ _ _ hmf2 =>
      cases hmf2 with
      | conHit m4 _ _ _ _ _ _ lvargs _ leq llen hlet => -- Let t v b
        rcases vargs_3 llen with ⟨t, v, b, rfl⟩; subst leq
        rcases evalN_global_inv hlet with ⟨m5, hm5, bzvs, bzd, hbzvs, hbzlook, _, hbzbody⟩
        rw [hp.l_beta_zeta] at hbzlook; injection hbzlook with hbzd'; subst hbzd'
        rcases evalListN_2_inv hbzvs with ⟨_, _, _, _, bzs, bze, rfl, hbzs, hbze⟩
        cases evalN_var_eq hbzs rfl
        rcases evalN_global_inv hbze with ⟨_, _, apvs, apd, hapvs, haplook, _, hapbody⟩
        rw [hp.l_apply_args] at haplook; injection haplook with hapd'; subst hapd'
        rcases evalListN_2_inv hapvs with ⟨_, _, _, _, ap1, ap2, rfl, hap1, hap2⟩
        cases evalN_var_eq hap2 rfl
        rcases evalN_global_inv hap1 with ⟨_, _, ivs, id0, hivs, hilook, _, hibody⟩
        rw [hp.l_instantiate] at hilook; injection hilook with hid0'; subst hid0'
        rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
        cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl
        have hap_eq := evalN_apply_args_inv hp hapbody; subst hap_eq
        have hstep_de : TT.DefEq E Δ Γ e (applyArgs ap1 args) := by
          rw [he_eq]
          exact defeq_applyArgs args (TT.defeq_of_reduces (TT.r_zeta (evalN_to_eval hibody)))
        have hap1_wf : WFVal ap1 :=
          hp.wf_eval hp.l_instantiate (by simp) (wf_args2 (wf_mem2 hp hwf_f) (wf_mem1 hp hwf_f)) hibody
        have hnext_wf : WFVal (applyArgs ap1 args) := wf_applyArgs hp hap1_wf hwf_args
        have hm5lt : m5 < m :=
          Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt))
        rcases ihm m5 hm5lt hs hnext_wf hbzbody with ⟨hrec_de, hwfe'⟩
        exact ⟨TT.defeq_trans hstep_de hrec_de, hwfe'⟩
      | conMiss _ _ _ _ _ _ _ _ _ hmf3 =>
        cases hmf3 with
        | conHit m4 _ _ _ _ _ _ fvargs _ feq flen hfvar => -- FVar k
          rcases vargs_1 flen with ⟨kv, rfl⟩; subst feq
          rcases evalN_matchE_inv hfvar with ⟨m5, hm5, vl, hvl, hml⟩
          rcases evalN_global_inv hvl with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
          rw [hp.l_scope_local] at hllook; injection hllook with hld'; subst hld'
          rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
          cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl
          have hkv_int : ∃ kI : Int, kv = Val.int kI := by
            unfold fn_scope_local at hlbody; dsimp only at hlbody
            rcases evalN_matchE_inv hlbody with ⟨_, _, vs', hvs', hms'⟩
            cases evalN_var_eq hvs' rfl
            rcases matchClauseN_con_hit rfl hms' with ⟨_, _, hb1⟩
            rcases evalN_matchE_inv hb1 with ⟨_, _, vc', hvc', hmc'⟩
            cases evalN_var_eq hvc' rfl
            rcases matchClauseN_con_hit rfl hmc' with ⟨_, _, hb2⟩
            rcases evalN_matchE_inv hb2 with ⟨_, _, vb', hvb', _⟩
            rcases evalN_matchE_inv hvb' with ⟨_, _, vn', hvn', _⟩
            rcases evalN_global_inv hvn' with ⟨_, _, nvs', nd', hnvs', hnlook', _, _⟩
            rw [hp.l_not] at hnlook'; injection hnlook' with hnd'; subst hnd'
            rcases evalListN_1_inv hnvs' with ⟨_, _, vlt', rfl, hvlt'⟩
            rcases evalN_int_lt_inv hvlt' with ⟨_, _, _, _, a', _, ha', _, _⟩
            exact ⟨a', (evalN_var_eq ha' rfl).symm⟩
          rcases hkv_int with ⟨kI, rfl⟩
          rcases evalN_scope_local_inv hp hlbody with ⟨_, _, hlook_k⟩
          cases hml with
          | conHit m6 _ _ _ _ _ _ dvargs _ deq dlen hrec =>
            rcases vargs_2 dlen with ⟨t, v, rfl⟩; subst deq
            rcases evalN_global_inv hrec with ⟨m7, hm7, bzvs, bzd, hbzvs, hbzlook, _, hbzbody⟩
            rw [hp.l_beta_zeta] at hbzlook; injection hbzlook with hbzd'; subst hbzd'
            rcases evalListN_2_inv hbzvs with ⟨_, _, _, _, bzs, bze, rfl, hbzs, hbze⟩
            cases evalN_var_eq hbzs rfl
            rcases evalN_global_inv hbze with ⟨_, _, apvs, apd, hapvs, haplook, _, hapbody⟩
            rw [hp.l_apply_args] at haplook; injection haplook with hapd'; subst hapd'
            rcases evalListN_2_inv hapvs with ⟨_, _, _, _, ap1, ap2, rfl, hap1, hap2⟩
            cases evalN_var_eq hap1 rfl; cases evalN_var_eq hap2 rfl
            have hap_eq := evalN_apply_args_inv hp hapbody; subst hap_eq
            have hstep_de : TT.DefEq E Δ Γ e (applyArgs v args) := by
              rw [he_eq]
              exact defeq_applyArgs args (TT.defeq_of_reduces (TT.r_zeta_fvar hlook_k))
            have hvl_wf : WFVal (Val.con "LocalDef" [t, v]) :=
              hp.wf_eval hp.l_scope_local (by simp) (wf_args2 hs (hp.wf_int kI)) hlbody
            have hnext_wf : WFVal (applyArgs v args) := wf_applyArgs hp (wf_mem1 hp hvl_wf) hwf_args
            have hm7lt : m7 < m :=
              Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
                (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)))))
            rcases ihm m7 hm7lt hs hnext_wf hbzbody with ⟨hrec_de, hwfe'⟩
            exact ⟨TT.defeq_trans hstep_de hrec_de, hwfe'⟩
          | conMiss _ _ _ _ _ _ _ _ _ hml2 =>
            cases hml2 with
            | conHit _ _ _ _ _ _ _ tvargs _ _ tlen hret =>
              rcases vargs_1 tlen with ⟨_, rfl⟩
              cases evalN_var_eq hret rfl
              exact ⟨TT.defeq_refl, he⟩
            | conMiss _ _ _ _ _ _ _ _ _ hml3 => exact absurd hml3 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmf4 =>
          rcases matchClauseN_default_inv hmf4 with ⟨_, _, hret⟩
          cases evalN_var_eq hret rfl
          exact ⟨TT.defeq_refl, he⟩

private theorem evalN_proj_congr_and_struct_sound
    {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} (ih : CoreSound TT WFVal n) :
    ∀ (m : Nat), m ≤ n →
      (∀ {E Δ : Val} {Γ : CtxData} {a b : Val},
        WFVal (mkScope E Δ Γ) → WFVal a → WFVal b →
        EvalN p m [("s", mkScope E Δ Γ), ("a", a), ("b", b)]
          fn_proj_congr_p.body (Result.val (Val.con "True" [])) →
        TT.DefEq E Δ Γ a b) ∧
      (∀ {E Δ : Val} {Γ : CtxData} {x y : Val},
        WFVal (mkScope E Δ Γ) → WFVal x → WFVal y →
        EvalN p m [("s", mkScope E Δ Γ), ("x", x), ("y", y)]
          fn_proj_struct_eq_p.body (Result.val (Val.con "True" [])) →
        TT.DefEq E Δ Γ x y) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro hm
    refine ⟨?_, ?_⟩
    · intro E Δ Γ a b hws hwa hwb h
      unfold fn_proj_congr_p at h; dsimp only at h
      rcases evalN_matchE_inv h with ⟨m1, hm1, vha, hvha, hmha⟩
      rcases evalN_global_inv hvha with ⟨_, _, h1vs, h1d, hh1vs, hh1look, _, hh1body⟩
      rw [hp.l_app_head] at hh1look; injection hh1look with hh1d'; subst hh1d'
      rcases evalListN_1_inv hh1vs with ⟨_, _, hv1, rfl, hhv1⟩; cases evalN_var_eq hhv1 rfl
      cases hmha with
      | conHit m2 _ _ _ _ _ _ pavargs _ paeq palen hmhb_e =>
        rcases vargs_3 palen with ⟨sa, iaV, xa, rfl⟩; subst paeq
        rcases evalN_matchE_inv hmhb_e with ⟨m3, hm3, vhb, hvhb, hmhb⟩
        rcases evalN_global_inv hvhb with ⟨_, _, h2vs, h2d, hh2vs, hh2look, _, hh2body⟩
        rw [hp.l_app_head] at hh2look; injection hh2look with hh2d'; subst hh2d'
        rcases evalListN_1_inv hh2vs with ⟨_, _, hv2, rfl, hhv2⟩; cases evalN_var_eq hhv2 rfl
        have hm3lt : m3 < m := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1)
        cases hmhb with
        | conHit m4 _ _ _ _ _ _ pbvargs _ pbeq pblen hand1 =>
          rcases vargs_3 pblen with ⟨sb, ibV, xb, rfl⟩; subst pbeq
          have hm4lt : m4 < m := Nat.lt_trans (Nat.lt_succ_self _) hm3lt
          rcases evalN_and_true_inv hand1 with ⟨_, m5, _, hm5, hsa_eq, hand2⟩
          rcases evalN_equal_true_inv hsa_eq with ⟨_, _, _, _, sa1, sb1, hsa1, hsb1, hsab⟩
          cases evalN_var_eq hsa1 rfl; cases evalN_var_eq hsb1 rfl; subst hsab
          rcases evalN_and_true_inv hand2 with ⟨_, m6, _, hm6, hia_eq, hlet1⟩
          rcases evalN_int_eq_true_inv hia_eq with ⟨_, _, _, _, ia1, ib1, hia1, hib1, hiab⟩
          cases evalN_var_eq hia1 rfl; cases evalN_var_eq hib1 rfl; subst hiab
          rcases evalN_letE_inv hlet1 with ⟨m7, hm7, xsV, hxsV, hlet2⟩
          rcases evalN_global_inv hxsV with ⟨_, _, xvs, xd, hxvs, hxlook, _, hxbody⟩
          rw [hp.l_app_args] at hxlook; injection hxlook with hxd'; subst hxd'
          rcases evalListN_1_inv hxvs with ⟨_, _, xv1, rfl, hxv1⟩; cases evalN_var_eq hxv1 rfl
          rcases evalN_app_args_inv hp hxbody with ⟨ha_hd, xs, rfl, ha_eq, hnot_a⟩
          have hha_eq : Val.con "Proj" [sa, Val.int ia1, xa] = ha_hd := by
            rw [ha_eq] at hh1body; exact evalN_app_head_unique hp hnot_a hh1body
          subst hha_eq
          rcases evalN_letE_inv hlet2 with ⟨m8, hm8, ysV, hysV, hand3⟩
          rcases evalN_global_inv hysV with ⟨_, _, yvs, yd, hyvs, hylook, _, hybody⟩
          rw [hp.l_app_args] at hylook; injection hylook with hyd'; subst hyd'
          rcases evalListN_1_inv hyvs with ⟨_, _, yv1, rfl, hyv1⟩; cases evalN_var_eq hyv1 rfl
          rcases evalN_app_args_inv hp hybody with ⟨hb_hd, ys, rfl, hb_eq, hnot_b⟩
          have hhb_eq : Val.con "Proj" [sa, Val.int ia1, xb] = hb_hd := by
            rw [hb_eq] at hh2body; exact evalN_app_head_unique hp hnot_b hh2body
          subst hhb_eq
          have hwa' := hwa; rw [ha_eq] at hwa'; rcases wf_applyArgs_inv hp hwa' with ⟨hwf_ahd, hwf_xs⟩
          have hwb' := hwb; rw [hb_eq] at hwb'; rcases wf_applyArgs_inv hp hwb' with ⟨hwf_bhd, hwf_ys⟩
          rcases evalN_and_true_inv hand3 with ⟨_, m9, _, hm9, hleneq, hand4⟩
          rcases evalN_int_eq_true_inv hleneq with ⟨_, _, _, _, l1, l2, hl1, hl2, _⟩
          rcases evalN_global_inv hl1 with ⟨_, _, l1vs, l1d, hl1vs, hl1look, _, hl1body⟩
          rw [hp.l_length] at hl1look; injection hl1look with hl1d'; subst hl1d'
          rcases evalListN_1_inv hl1vs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
          rcases evalN_length_inv hp hl1body with ⟨_, hxs_eq, hl1_val⟩
          cases encodeValList_inj hxs_eq; injection hl1_val with hl1_eq; cases hl1_eq
          rcases evalN_global_inv hl2 with ⟨_, _, l2vs, l2d, hl2vs, hl2look, _, hl2body⟩
          rw [hp.l_length] at hl2look; injection hl2look with hl2d'; subst hl2d'
          rcases evalListN_1_inv hl2vs with ⟨_, _, lv2, rfl, hlv2⟩; cases evalN_var_eq hlv2 rfl
          rcases evalN_length_inv hp hl2body with ⟨_, hys_eq, hl2_val⟩
          cases encodeValList_inj hys_eq; injection hl2_val with hl2_eq; cases hl2_eq
          have hlen_nat : xs.length = ys.length := by omega
          rcases evalN_and_true_inv hand4 with ⟨m10, m11, hm10, hm11, hpse, hargs⟩
          have hm9lt : m9 < m :=
            Nat.lt_trans hm9 (Nat.lt_trans hm8 (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm4lt))))
          rcases evalN_global_inv hpse with ⟨m10', hm10', psvs, psd, hpsvs, hpslook, _, hpsbody⟩
          rw [hp.l_proj_struct_eq_p] at hpslook; injection hpslook with hpsd'; subst hpsd'
          rcases evalListN_3_inv hpsvs with ⟨_, _, _, _, _, _, ps0, pxa, pxb, rfl, hps0, hpxa, hpxb⟩
          cases evalN_var_eq hps0 rfl
          rcases evalN_global_inv hpxa with ⟨_, _, bz1vs, bz1d, hbz1vs, hbz1look, _, hbz1body⟩
          rw [hp.l_beta_zeta] at hbz1look; injection hbz1look with hbz1d'; subst hbz1d'
          rcases evalListN_2_inv hbz1vs with ⟨_, _, _, _, bzs1, bzx1, rfl, hbzs1, hbzx1⟩
          cases evalN_var_eq hbzs1 rfl; cases evalN_var_eq hbzx1 rfl
          rcases evalN_beta_zeta_sound hp hws (wf_mem2 hp hwf_ahd) hbz1body with ⟨hxa_de, hpxa_wf⟩
          rcases evalN_global_inv hpxb with ⟨_, _, bz2vs, bz2d, hbz2vs, hbz2look, _, hbz2body⟩
          rw [hp.l_beta_zeta] at hbz2look; injection hbz2look with hbz2d'; subst hbz2d'
          rcases evalListN_2_inv hbz2vs with ⟨_, _, _, _, bzs2, bzx2, rfl, hbzs2, hbzx2⟩
          cases evalN_var_eq hbzs2 rfl; cases evalN_var_eq hbzx2 rfl
          rcases evalN_beta_zeta_sound hp hws (wf_mem2 hp hwf_bhd) hbz2body with ⟨hxb_de, hpxb_wf⟩
          have hm10'lt : m10' < m := Nat.lt_trans hm10' (Nat.lt_trans hm10 hm9lt)
          have hstruct_mid : TT.DefEq E Δ Γ pxa pxb :=
            (ihm m10' hm10'lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm10'lt hm))).2 hws hpxa_wf hpxb_wf hpsbody
          have hstruct_de : TT.DefEq E Δ Γ xa xb :=
            TT.defeq_trans hxa_de (TT.defeq_trans hstruct_mid (TT.defeq_symm hxb_de))
          rcases evalN_global_inv hargs with ⟨m11', hm11', avs, ad, havs, halook, _, habody⟩
          rw [hp.l_args_defeq_p] at halook; injection halook with had'; subst had'
          rcases evalListN_3_inv havs with ⟨_, _, _, _, _, _, as0, axs, ays, rfl, has0, haxs, hays⟩
          cases evalN_var_eq has0 rfl; cases evalN_var_eq haxs rfl; cases evalN_var_eq hays rfl
          have hm11'lt : m11' < m := Nat.lt_trans hm11' (Nat.lt_trans hm11 hm9lt)
          have hpw := evalN_args_defeq_sound hp ih
            (Nat.le_of_lt (Nat.lt_of_lt_of_le hm11'lt hm)) hws hwf_xs hwf_ys hlen_nat habody
          rw [ha_eq, hb_eq]
          exact defeq_applyArgs_pairwise (TT.c_proj hstruct_de) hpw
        | conMiss _ _ _ _ _ _ _ _ _ hmhb2 =>
          rcases matchClauseN_default_inv hmhb2 with ⟨_, _, hfalse⟩
          rcases evalN_con_inv hfalse with ⟨_, _, fvs, hfvs, hfr⟩
          rw [evalListN_nil_inv hfvs] at hfr; simp at hfr
      | conMiss _ _ _ _ _ _ _ _ _ hmha2 =>
        rcases matchClauseN_default_inv hmha2 with ⟨_, _, hfalse⟩
        rcases evalN_con_inv hfalse with ⟨_, _, fvs, hfvs, hfr⟩
        rw [evalListN_nil_inv hfvs] at hfr; simp at hfr
    · intro E Δ Γ x y hws hwx hwy h
      unfold fn_proj_struct_eq_p at h; dsimp only at h
      rcases evalN_or_true_inv h with ⟨_, _, heq_xy⟩ | ⟨_, m0, _, hm0, _, hdx_e⟩
      · rcases evalN_equal_true_inv heq_xy with ⟨_, _, _, _, x1, y1, hx1, hy1, hxy⟩
        cases evalN_var_eq hx1 rfl; cases evalN_var_eq hy1 rfl; subst hxy
        exact TT.defeq_refl
      · rcases evalN_matchE_inv hdx_e with ⟨m1, hm1, vdx, hvdx, hmdx⟩
        rcases evalN_global_inv hvdx with ⟨_, _, d1vs, d1d, hd1vs, hd1look, _, hd1body⟩
        rw [hp.l_delta_info] at hd1look; injection hd1look with hd1d'; subst hd1d'
        rcases evalListN_2_inv hd1vs with ⟨_, _, _, _, s1, a1, rfl, hs1, ha1⟩
        cases evalN_var_eq hs1 rfl; cases evalN_var_eq ha1 rfl
        have hm1lt : m1 < m := Nat.lt_trans hm1 hm0
        cases hmdx with
        | conHit m2 _ _ _ _ _ _ _ _ _ _ hdy_e => -- delta-info s x = None
          rcases evalN_matchE_inv hdy_e with ⟨m3, hm3, vdy, hvdy, hmdy⟩
          rcases evalN_global_inv hvdy with ⟨_, _, d2vs, d2d, hd2vs, hd2look, _, hd2body⟩
          rw [hp.l_delta_info] at hd2look; injection hd2look with hd2d'; subst hd2d'
          rcases evalListN_2_inv hd2vs with ⟨_, _, _, _, s2, b2, rfl, hs2, hb2⟩
          cases evalN_var_eq hs2 rfl; cases evalN_var_eq hb2 rfl
          have hm3lt : m3 < m := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) hm1lt)
          cases hmdy with
          | conHit m4 _ _ _ _ _ _ _ _ _ _ hpc =>
            rcases evalN_global_inv hpc with ⟨m5, hm5, pcvs, pcd, hpcvs, hpclook, _, hpcbody⟩
            rw [hp.l_proj_congr_p] at hpclook; injection hpclook with hpcd'; subst hpcd'
            rcases evalListN_3_inv hpcvs with ⟨_, _, _, _, _, _, ps, px, py, rfl, hps, hpx, hpy⟩
            cases evalN_var_eq hps rfl; cases evalN_var_eq hpx rfl; cases evalN_var_eq hpy rfl
            have hm5lt : m5 < m := Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)
            exact (ihm m5 hm5lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm5lt hm))).1 hws hwx hwy hpcbody
          | conMiss _ _ _ _ _ _ _ _ _ hmdy2 =>
            cases hmdy2 with
            | conHit m4 _ _ _ _ _ _ cyvargs _ cyeq cylen hand =>
              rcases vargs_1 cylen with ⟨cy, rfl⟩; subst cyeq
              rcases evalN_and_true_inv hand with ⟨_, m5, _, hm5, _, hrec⟩
              rcases evalN_global_inv hrec with ⟨m6, hm6, rvs, rd, hrvs, hrlook, _, hrbody⟩
              rw [hp.l_proj_struct_eq_p] at hrlook; injection hrlook with hrd'; subst hrd'
              rcases evalListN_3_inv hrvs with ⟨_, _, _, _, _, _, rs, rx, ry, rfl, hrs, hrx, hry⟩
              cases evalN_var_eq hrs rfl; cases evalN_var_eq hrx rfl
              rcases evalN_global_inv hry with ⟨_, _, bzvs, bzd, hbzvs, hbzlook, _, hbzbody⟩
              rw [hp.l_beta_zeta] at hbzlook; injection hbzlook with hbzd'; subst hbzd'
              rcases evalListN_2_inv hbzvs with ⟨_, _, _, _, bzs, uy, rfl, hbzs, huy⟩
              cases evalN_var_eq hbzs rfl
              rcases evalN_global_inv huy with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
              rw [hp.l_unfold] at hulook; injection hulook with hud'; subst hud'
              rcases evalListN_2_inv huvs with ⟨_, _, _, _, uc, ue, rfl, huc, hue⟩
              cases evalN_var_eq huc rfl; cases evalN_var_eq hue rfl
              have hunf : TT.DefEq E Δ Γ y uy := evalN_unfold_sound hp hd2body hubody
              have hcy_wf : WFVal cy := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwy) hd2body)
              have huy_wf : WFVal uy := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hcy_wf hwy) hubody
              rcases evalN_beta_zeta_sound hp hws huy_wf hbzbody with ⟨hbz_de, hry_wf⟩
              have hm6lt : m6 < m :=
                Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)))
              exact TT.defeq_trans
                ((ihm m6 hm6lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm6lt hm))).2 hws hwx hry_wf hrbody)
                (TT.defeq_symm (TT.defeq_trans hunf hbz_de))
            | conMiss _ _ _ _ _ _ _ _ _ hmdy3 => exact absurd hmdy3 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmdx2 =>
          cases hmdx2 with
          | conHit m2 _ _ _ _ _ _ cxvargs _ cxeq cxlen hdy_e => -- delta-info s x = Some cx
            rcases vargs_1 cxlen with ⟨cx, rfl⟩; subst cxeq
            rcases evalN_matchE_inv hdy_e with ⟨m3, hm3, vdy, hvdy, hmdy⟩
            rcases evalN_global_inv hvdy with ⟨_, _, d2vs, d2d, hd2vs, hd2look, _, hd2body⟩
            rw [hp.l_delta_info] at hd2look; injection hd2look with hd2d'; subst hd2d'
            rcases evalListN_2_inv hd2vs with ⟨_, _, _, _, s2, b2, rfl, hs2, hb2⟩
            cases evalN_var_eq hs2 rfl; cases evalN_var_eq hb2 rfl
            have hm3lt : m3 < m := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt))
            cases hmdy with
            | conHit m4 _ _ _ _ _ _ _ _ _ _ hand =>
              rcases evalN_and_true_inv hand with ⟨_, m5, _, hm5, _, hrec⟩
              rcases evalN_global_inv hrec with ⟨m6, hm6, rvs, rd, hrvs, hrlook, _, hrbody⟩
              rw [hp.l_proj_struct_eq_p] at hrlook; injection hrlook with hrd'; subst hrd'
              rcases evalListN_3_inv hrvs with ⟨_, _, _, _, _, _, rs, rx, ry, rfl, hrs, hrx, hry⟩
              cases evalN_var_eq hrs rfl; cases evalN_var_eq hry rfl
              rcases evalN_global_inv hrx with ⟨_, _, bzvs, bzd, hbzvs, hbzlook, _, hbzbody⟩
              rw [hp.l_beta_zeta] at hbzlook; injection hbzlook with hbzd'; subst hbzd'
              rcases evalListN_2_inv hbzvs with ⟨_, _, _, _, bzs, ux, rfl, hbzs, hux⟩
              cases evalN_var_eq hbzs rfl
              rcases evalN_global_inv hux with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
              rw [hp.l_unfold] at hulook; injection hulook with hud'; subst hud'
              rcases evalListN_2_inv huvs with ⟨_, _, _, _, uc, ue, rfl, huc, hue⟩
              cases evalN_var_eq huc rfl; cases evalN_var_eq hue rfl
              have hunf : TT.DefEq E Δ Γ x ux := evalN_unfold_sound hp hd1body hubody
              have hcx_wf : WFVal cx := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwx) hd1body)
              have hux_wf : WFVal ux := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hcx_wf hwx) hubody
              rcases evalN_beta_zeta_sound hp hws hux_wf hbzbody with ⟨hbz_de, hrx_wf⟩
              have hm6lt : m6 < m :=
                Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt))
              exact TT.defeq_trans (TT.defeq_trans hunf hbz_de)
                ((ihm m6 hm6lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm6lt hm))).2 hws hrx_wf hwy hrbody)
            | conMiss _ _ _ _ _ _ _ _ _ hmdy2 =>
              cases hmdy2 with
              | conHit m4 _ _ _ _ _ _ cyvargs _ cyeq cylen hor1 =>
                rcases vargs_1 cylen with ⟨cy, rfl⟩; subst cyeq
                have hm4lt : m4 < m := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)
                rcases evalN_or_true_inv hor1 with ⟨_, _, hsce⟩ | ⟨_, m5, _, hm5, _, hor2⟩
                · rcases evalN_global_inv hsce with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
                  rw [hp.l_same_const_equiv_p] at hslook; injection hslook with hsd'; subst hsd'
                  rcases evalListN_2_inv hsvs with ⟨_, _, _, _, sa0, sb0, rfl, hsa0, hsb0⟩
                  cases evalN_var_eq hsa0 rfl; cases evalN_var_eq hsb0 rfl
                  exact evalN_same_const_equiv_sound hp hsbody
                · rcases evalN_or_true_inv hor2 with ⟨m6, hm6, hand1⟩ | ⟨_, m6, _, hm6, _, hord⟩
                  · rcases evalN_and_true_inv hand1 with ⟨_, m7, _, hm7, _, hand2⟩
                    rcases evalN_and_true_inv hand2 with ⟨_, m8, _, hm8, _, hand3⟩
                    rcases evalN_and_true_inv hand3 with ⟨_, m9, _, hm9, _, hac⟩
                    rcases evalN_global_inv hac with ⟨m10, hm10, avs, ad, havs, halook, _, habody⟩
                    rw [hp.l_app_congruence_p] at halook; injection halook with had'; subst had'
                    rcases evalListN_3_inv havs with ⟨_, _, _, _, _, _, a1, a2, a3, rfl, ha1, ha2, ha3⟩
                    cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl; cases evalN_var_eq ha3 rfl
                    have hm10lt : m10 < m :=
                      Nat.lt_trans hm10 (Nat.lt_trans hm9 (Nat.lt_trans hm8
                        (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm4lt)))))
                    exact evalN_app_congruence_sound hp ih
                      (Nat.le_of_lt (Nat.lt_of_lt_of_le hm10lt hm)) hws hwx hwy habody
                  · rcases evalN_matchE_inv hord with ⟨m7, hm7, _, _, hmo⟩
                    have hm7lt : m7 < m := Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 hm4lt))
                    cases hmo with
                    | conHit m8 _ _ _ _ _ _ _ _ _ _ hgt =>
                      rcases evalN_global_inv hgt with ⟨m9, hm9, rvs, rd, hrvs, hrlook, _, hrbody⟩
                      rw [hp.l_proj_struct_eq_p] at hrlook; injection hrlook with hrd'; subst hrd'
                      rcases evalListN_3_inv hrvs with ⟨_, _, _, _, _, _, rs, rx, ry, rfl, hrs, hrx, hry⟩
                      cases evalN_var_eq hrs rfl; cases evalN_var_eq hry rfl
                      rcases evalN_global_inv hrx with ⟨_, _, bzvs, bzd, hbzvs, hbzlook, _, hbzbody⟩
                      rw [hp.l_beta_zeta] at hbzlook; injection hbzlook with hbzd'; subst hbzd'
                      rcases evalListN_2_inv hbzvs with ⟨_, _, _, _, bzs, ux, rfl, hbzs, hux⟩
                      cases evalN_var_eq hbzs rfl
                      rcases evalN_global_inv hux with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
                      rw [hp.l_unfold] at hulook; injection hulook with hud'; subst hud'
                      rcases evalListN_2_inv huvs with ⟨_, _, _, _, uc, ue, rfl, huc, hue⟩
                      cases evalN_var_eq huc rfl; cases evalN_var_eq hue rfl
                      have hunf : TT.DefEq E Δ Γ x ux := evalN_unfold_sound hp hd1body hubody
                      have hcx_wf : WFVal cx := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwx) hd1body)
                      have hux_wf : WFVal ux := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hcx_wf hwx) hubody
                      rcases evalN_beta_zeta_sound hp hws hux_wf hbzbody with ⟨hbz_de, hrx_wf⟩
                      have hm9lt : m9 < m := Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self _) hm7lt)
                      exact TT.defeq_trans (TT.defeq_trans hunf hbz_de)
                        ((ihm m9 hm9lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm9lt hm))).2 hws hrx_wf hwy hrbody)
                    | conMiss _ _ _ _ _ _ _ _ _ hmo2 =>
                      cases hmo2 with
                      | conHit m8 _ _ _ _ _ _ _ _ _ _ hlt =>
                        rcases evalN_global_inv hlt with ⟨m9, hm9, rvs, rd, hrvs, hrlook, _, hrbody⟩
                        rw [hp.l_proj_struct_eq_p] at hrlook; injection hrlook with hrd'; subst hrd'
                        rcases evalListN_3_inv hrvs with ⟨_, _, _, _, _, _, rs, rx, ry, rfl, hrs, hrx, hry⟩
                        cases evalN_var_eq hrs rfl; cases evalN_var_eq hrx rfl
                        rcases evalN_global_inv hry with ⟨_, _, bzvs, bzd, hbzvs, hbzlook, _, hbzbody⟩
                        rw [hp.l_beta_zeta] at hbzlook; injection hbzlook with hbzd'; subst hbzd'
                        rcases evalListN_2_inv hbzvs with ⟨_, _, _, _, bzs, uy, rfl, hbzs, huy⟩
                        cases evalN_var_eq hbzs rfl
                        rcases evalN_global_inv huy with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
                        rw [hp.l_unfold] at hulook; injection hulook with hud'; subst hud'
                        rcases evalListN_2_inv huvs with ⟨_, _, _, _, uc, ue, rfl, huc, hue⟩
                        cases evalN_var_eq huc rfl; cases evalN_var_eq hue rfl
                        have hunf : TT.DefEq E Δ Γ y uy := evalN_unfold_sound hp hd2body hubody
                        have hcy_wf : WFVal cy := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwy) hd2body)
                        have huy_wf : WFVal uy := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hcy_wf hwy) hubody
                        rcases evalN_beta_zeta_sound hp hws huy_wf hbzbody with ⟨hbz_de, hry_wf⟩
                        have hm9lt : m9 < m :=
                          Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm7lt))
                        exact TT.defeq_trans
                          ((ihm m9 hm9lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm9lt hm))).2 hws hwx hry_wf hrbody)
                          (TT.defeq_symm (TT.defeq_trans hunf hbz_de))
                      | conMiss _ _ _ _ _ _ _ _ _ hmo3 =>
                        cases hmo3 with
                        | conHit m8 _ _ _ _ _ _ _ _ _ _ heq =>
                          rcases evalN_global_inv heq with ⟨m9, hm9, rvs, rd, hrvs, hrlook, _, hrbody⟩
                          rw [hp.l_proj_struct_eq_p] at hrlook; injection hrlook with hrd'; subst hrd'
                          rcases evalListN_3_inv hrvs with ⟨_, _, _, _, _, _, rs, rx, ry, rfl, hrs, hrx, hry⟩
                          cases evalN_var_eq hrs rfl
                          rcases evalN_global_inv hrx with ⟨_, _, bz1vs, bz1d, hbz1vs, hbz1look, _, hbz1body⟩
                          rw [hp.l_beta_zeta] at hbz1look; injection hbz1look with hbz1d'; subst hbz1d'
                          rcases evalListN_2_inv hbz1vs with ⟨_, _, _, _, bzs1, ux, rfl, hbzs1, hux⟩
                          cases evalN_var_eq hbzs1 rfl
                          rcases evalN_global_inv hux with ⟨_, _, u1vs, u1d, hu1vs, hu1look, _, hu1body⟩
                          rw [hp.l_unfold] at hu1look; injection hu1look with hu1d'; subst hu1d'
                          rcases evalListN_2_inv hu1vs with ⟨_, _, _, _, uc1, ue1, rfl, huc1, hue1⟩
                          cases evalN_var_eq huc1 rfl; cases evalN_var_eq hue1 rfl
                          rcases evalN_global_inv hry with ⟨_, _, bz2vs, bz2d, hbz2vs, hbz2look, _, hbz2body⟩
                          rw [hp.l_beta_zeta] at hbz2look; injection hbz2look with hbz2d'; subst hbz2d'
                          rcases evalListN_2_inv hbz2vs with ⟨_, _, _, _, bzs2, uy, rfl, hbzs2, huy⟩
                          cases evalN_var_eq hbzs2 rfl
                          rcases evalN_global_inv huy with ⟨_, _, u2vs, u2d, hu2vs, hu2look, _, hu2body⟩
                          rw [hp.l_unfold] at hu2look; injection hu2look with hu2d'; subst hu2d'
                          rcases evalListN_2_inv hu2vs with ⟨_, _, _, _, uc2, ue2, rfl, huc2, hue2⟩
                          cases evalN_var_eq huc2 rfl; cases evalN_var_eq hue2 rfl
                          have hunf1 : TT.DefEq E Δ Γ x ux := evalN_unfold_sound hp hd1body hu1body
                          have hcx_wf : WFVal cx := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwx) hd1body)
                          have hux_wf : WFVal ux := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hcx_wf hwx) hu1body
                          rcases evalN_beta_zeta_sound hp hws hux_wf hbz1body with ⟨hbz1_de, hrx_wf⟩
                          have hunf2 : TT.DefEq E Δ Γ y uy := evalN_unfold_sound hp hd2body hu2body
                          have hcy_wf : WFVal cy := wf_mem0 hp (hp.wf_eval hp.l_delta_info (by simp) (wf_args2 hws hwy) hd2body)
                          have huy_wf : WFVal uy := hp.wf_eval hp.l_unfold (by simp) (wf_args2 hcy_wf hwy) hu2body
                          rcases evalN_beta_zeta_sound hp hws huy_wf hbz2body with ⟨hbz2_de, hry_wf⟩
                          have hm9lt : m9 < m :=
                            Nat.lt_trans hm9 (Nat.lt_trans (Nat.lt_succ_self _)
                              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm7lt)))
                          exact TT.defeq_trans (TT.defeq_trans hunf1 hbz1_de)
                            (TT.defeq_trans
                              ((ihm m9 hm9lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm9lt hm))).2 hws hrx_wf hry_wf hrbody)
                              (TT.defeq_symm (TT.defeq_trans hunf2 hbz2_de)))
                        | conMiss _ _ _ _ _ _ _ _ _ hmo4 => exact absurd hmo4 matchClauseN_nil_false
              | conMiss _ _ _ _ _ _ _ _ _ hmdy3 => exact absurd hmdy3 matchClauseN_nil_false
          | conMiss _ _ _ _ _ _ _ _ _ hmdx3 => exact absurd hmdx3 matchClauseN_nil_false

private theorem evalN_defeq_reduce_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwa : WFVal a) (hwb : WFVal b)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("a", a), ("b", b)]
      fn_defeq_reduce.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b := by
  unfold fn_defeq_reduce at h; dsimp only at h
  rcases evalN_or_true_inv h with ⟨m0, hm0, hpc⟩ | ⟨_, m0, _, hm0, _, hrest⟩
  · rcases evalN_global_inv hpc with ⟨m0', hm0', pvs, pd, hpvs, hplook, _, hpbody⟩
    rw [hp.l_proj_congr_p] at hplook; injection hplook with hpd'; subst hpd'
    rcases evalListN_3_inv hpvs with ⟨_, _, _, _, _, _, ps, pa0, pb0, rfl, hps, hpa0, hpb0⟩
    cases evalN_var_eq hps rfl
    rcases evalN_global_inv hpa0 with ⟨_, _, bz1vs, bz1d, hbz1vs, hbz1look, _, hbz1body⟩
    rw [hp.l_beta_zeta] at hbz1look; injection hbz1look with hbz1d'; subst hbz1d'
    rcases evalListN_2_inv hbz1vs with ⟨_, _, _, _, bzs1, bza1, rfl, hbzs1, hbza1⟩
    cases evalN_var_eq hbzs1 rfl; cases evalN_var_eq hbza1 rfl
    rcases evalN_beta_zeta_sound hp hws hwa hbz1body with ⟨ha_de, hpa0_wf⟩
    rcases evalN_global_inv hpb0 with ⟨_, _, bz2vs, bz2d, hbz2vs, hbz2look, _, hbz2body⟩
    rw [hp.l_beta_zeta] at hbz2look; injection hbz2look with hbz2d'; subst hbz2d'
    rcases evalListN_2_inv hbz2vs with ⟨_, _, _, _, bzs2, bzb1, rfl, hbzs2, hbzb1⟩
    cases evalN_var_eq hbzs2 rfl; cases evalN_var_eq hbzb1 rfl
    rcases evalN_beta_zeta_sound hp hws hwb hbz2body with ⟨hb_de, hpb0_wf⟩
    have hm0'le : m0' ≤ n := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm0' hm0) hm)
    have hmid := (evalN_proj_congr_and_struct_sound hp ih m0' hm0'le).1 hws hpa0_wf hpb0_wf hpbody
    exact TT.defeq_trans ha_de (TT.defeq_trans hmid (TT.defeq_symm hb_de))
  have hm : m0 ≤ n := Nat.le_of_lt (Nat.lt_of_lt_of_le hm0 hm)
  have h := hrest
  rcases evalN_letE_inv h with ⟨m1, hm1, ra, hra, hlet2⟩
  rcases evalN_global_inv hra with ⟨m1', hm1', r1vs, r1d, hr1vs, hr1look, _, hr1body⟩
  rw [hp.l_reduce_core] at hr1look; injection hr1look with hr1d'; subst hr1d'
  rcases evalListN_2_inv hr1vs with ⟨_, _, _, _, rs1, ra1, rfl, hrs1, hra1⟩
  cases evalN_var_eq hrs1 rfl; cases evalN_var_eq hra1 rfl
  rcases evalN_letE_inv hlet2 with ⟨m2, hm2, rb, hrb, hmatch1⟩
  rcases evalN_global_inv hrb with ⟨m2', hm2', r2vs, r2d, hr2vs, hr2look, _, hr2body⟩
  rw [hp.l_reduce_core] at hr2look; injection hr2look with hr2d'; subst hr2d'
  rcases evalListN_2_inv hr2vs with ⟨_, _, _, _, rs2, rb2, rfl, hrs2, hrb2⟩
  cases evalN_var_eq hrs2 rfl; cases evalN_var_eq hrb2 rfl
  rcases evalN_matchE_inv hmatch1 with ⟨m3, hm3, vra, hvra, hmra⟩
  cases evalN_var_eq hvra rfl
  have hm1lt : m1 < n := Nat.lt_of_lt_of_le hm1 hm
  have hm3lt : m3 < n := Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1lt)
  cases hmra with
  | conHit m4 _ _ _ _ _ _ avargs _ aeq alen hmatch2 =>
    rcases vargs_1 alen with ⟨a1, rfl⟩; subst aeq
    have ha_a1 : TT.DefEq E Δ Γ a a1 :=
      evalN_reduce_core_sound hp ih (Nat.le_of_lt (Nat.lt_trans hm1' hm1lt)) hws hwa hr1body
    have ha1_wf : WFVal a1 := wf_mem0 hp (hp.wf_eval hp.l_reduce_core (by simp) (wf_args2 hws hwa) hr1body)
    rcases evalN_matchE_inv hmatch2 with ⟨m5, hm5, vrb, hvrb, hmrb⟩
    cases evalN_var_eq hvrb rfl
    cases hmrb with
    | conHit m6 _ _ _ _ _ _ bvargs _ beq blen hde =>
      rcases vargs_1 blen with ⟨b1, rfl⟩; subst beq
      have hb_b1 : TT.DefEq E Δ Γ b b1 :=
        evalN_reduce_core_sound hp ih (Nat.le_of_lt (Nat.lt_trans hm2' (Nat.lt_trans hm2 hm1lt))) hws hwb hr2body
      have hb1_wf : WFVal b1 := wf_mem0 hp (hp.wf_eval hp.l_reduce_core (by simp) (wf_args2 hws hwb) hr2body)
      rcases evalN_global_inv hde with ⟨m7, hm7, dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
      rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, da', db', rfl, hds, hda', hdb'⟩
      cases evalN_var_eq hds rfl; cases evalN_var_eq hda' rfl; cases evalN_var_eq hdb' rfl
      exact TT.defeq_trans ha_a1 (TT.defeq_trans
        (ih.defeq (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
          (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)))) hws ha1_wf hb1_wf hdbody)
        (TT.defeq_symm hb_b1))
    | conMiss _ _ _ _ _ _ _ _ _ hmrb2 =>
      cases hmrb2 with
      | conHit m6 _ _ _ _ _ _ _ _ _ _ hde =>
        rcases evalN_global_inv hde with ⟨m7, hm7, dvs, dd, hdvs, hdlook, _, hdbody⟩
        rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
        rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, da', db', rfl, hds, hda', hdb'⟩
        cases evalN_var_eq hds rfl; cases evalN_var_eq hda' rfl; cases evalN_var_eq hdb' rfl
        exact TT.defeq_trans ha_a1 (ih.defeq (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
          (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt))))) hws ha1_wf hwb hdbody)
      | conMiss _ _ _ _ _ _ _ _ _ hmrb3 => exact absurd hmrb3 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmra2 =>
    cases hmra2 with
    | conHit m4 _ _ _ _ _ _ _ _ _ _ hmatch2 =>
      rcases evalN_matchE_inv hmatch2 with ⟨m5, hm5, vrb, hvrb, hmrb⟩
      cases evalN_var_eq hvrb rfl
      cases hmrb with
      | conHit m6 _ _ _ _ _ _ bvargs _ beq blen hde =>
        rcases vargs_1 blen with ⟨b1, rfl⟩; subst beq
        have hb_b1 : TT.DefEq E Δ Γ b b1 :=
          evalN_reduce_core_sound hp ih (Nat.le_of_lt (Nat.lt_trans hm2' (Nat.lt_trans hm2 hm1lt))) hws hwb hr2body
        have hb1_wf : WFVal b1 := wf_mem0 hp (hp.wf_eval hp.l_reduce_core (by simp) (wf_args2 hws hwb) hr2body)
        rcases evalN_global_inv hde with ⟨m7, hm7, dvs, dd, hdvs, hdlook, _, hdbody⟩
        rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
        rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, da', db', rfl, hds, hda', hdb'⟩
        cases evalN_var_eq hds rfl; cases evalN_var_eq hda' rfl; cases evalN_var_eq hdb' rfl
        exact TT.defeq_trans
          (ih.defeq (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt))))) hws hwa hb1_wf hdbody)
          (TT.defeq_symm hb_b1)
      | conMiss _ _ _ _ _ _ _ _ _ hmrb2 =>
        cases hmrb2 with
        | conHit m6 _ _ _ _ _ _ _ _ _ _ hor =>
          have hm6lt : m6 < n :=
            Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt))))
          rcases evalN_or_true_inv hor with ⟨m7, hm7, hpi⟩ | ⟨_, m7, _, hm7, _, hld⟩
          · rcases evalN_global_inv hpi with ⟨m8, hm8, pvs, pd, hpvs, hplook, _, hpbody⟩
            rw [hp.l_proof_irrel_p] at hplook; injection hplook with hpd'; subst hpd'
            rcases evalListN_3_inv hpvs with ⟨_, _, _, _, _, _, p1, p2, p3, rfl, hp1, hp2, hp3⟩
            cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl; cases evalN_var_eq hp3 rfl
            exact evalN_proof_irrel_sound hp ih (Nat.le_of_lt (Nat.lt_trans hm8 (Nat.lt_trans hm7 hm6lt))) hws hwa hwb hpbody
          · rcases evalN_global_inv hld with ⟨m8, hm8, lvs, ld, hlvs, hllook, _, hlbody⟩
            rw [hp.l_lazy_delta] at hllook; injection hllook with hld'; subst hld'
            rcases evalListN_3_inv hlvs with ⟨_, _, _, _, _, _, l1, l2, l3, rfl, hl1, hl2, hl3⟩
            cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl; cases evalN_var_eq hl3 rfl
            exact evalN_lazy_delta_sound hp ih (Nat.le_of_lt (Nat.lt_trans hm8 (Nat.lt_trans hm7 hm6lt))) hws hwa hwb hlbody
        | conMiss _ _ _ _ _ _ _ _ _ hmrb3 => exact absurd hmrb3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmra3 => exact absurd hmra3 matchClauseN_nil_false

private theorem evalN_defeq_in_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwa : WFVal a) (hwb : WFVal b)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("a", a), ("b", b)]
      fn_defeq_in.body (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b := by
  have callRed : ∀ {k : Nat} {env : Env}, k < n →
      lookupEnv env "s" = some (mkScope E Δ Γ) →
      lookupEnv env "a" = some a → lookupEnv env "b" = some b →
      EvalN p k env (Expr.global "defeq-reduce" [Expr.var "s", Expr.var "a", Expr.var "b"])
        (Result.val (Val.con "True" [])) →
      TT.DefEq E Δ Γ a b := by
    intro k env hk hs ha hb hdr
    rcases evalN_global_inv hdr with ⟨k', hk', rvs, rd, hrvs, hrlook, _, hrbody⟩
    rw [hp.l_defeq_reduce] at hrlook; injection hrlook with hrd'; subst hrd'
    rcases evalListN_3_inv hrvs with ⟨_, _, _, _, _, _, r1, r2, r3, rfl, hr1, hr2, hr3⟩
    cases evalN_var_eq hr1 hs; cases evalN_var_eq hr2 ha; cases evalN_var_eq hr3 hb
    exact evalN_defeq_reduce_sound hp ih (Nat.le_of_lt (Nat.lt_trans hk' hk)) hws hwa hwb hrbody
  unfold fn_defeq_in at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, veq, hveq, hmeq⟩
  have hm1lt : m1 < n := Nat.lt_of_lt_of_le hm1 hm
  cases hmeq with
  | conHit _ _ _ _ _ _ _ bvargs _ beq blen _ =>
    rw [vargs_0 blen] at beq; subst beq
    rcases evalN_equal_true_inv hveq with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
    cases evalN_var_eq hu1 rfl; cases evalN_var_eq hu2 rfl; subst hu_eq
    exact TT.defeq_refl
  | conMiss _ _ _ _ _ _ _ _ _ hmeq2 =>
    cases hmeq2 with
    | conHit m2 _ _ _ _ _ _ _ _ _ _ hma_e =>
      rcases evalN_matchE_inv hma_e with ⟨m3, hm3, va, hva, hma⟩
      cases evalN_var_eq hva rfl
      have hm3lt : m3 < n := Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt))
      cases hma with
      | conHit m4 _ _ _ _ _ _ svargs _ seq slen hmb_e => -- Sort u
        rcases vargs_1 slen with ⟨u, rfl⟩; subst seq
        rcases evalN_matchE_inv hmb_e with ⟨m5, hm5, vb, hvb, hmb⟩
        cases evalN_var_eq hvb rfl
        cases hmb with
        | conHit _ _ _ _ _ _ _ tvargs _ teq tlen hle =>
          rcases vargs_1 tlen with ⟨v, rfl⟩; subst teq
          rcases evalN_global_inv hle with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
          rw [hp.l_level_equiv] at hllook; injection hllook with hld'; subst hld'
          rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
          cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl
          exact TT.c_sort (evalN_to_eval hlbody)
        | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
          rcases matchClauseN_default_inv hmb2 with ⟨m6, hm6, hdr⟩
          exact callRed (Nat.lt_trans hm6 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)))) rfl rfl rfl hdr
      | conMiss _ _ _ _ _ _ _ _ _ hma2 =>
        cases hma2 with
        | conHit m4 _ _ _ _ _ _ lvargs _ leq llen hmb_e => -- Lam da ba
          rcases vargs_2 llen with ⟨da, ba, rfl⟩; subst leq
          rcases evalN_matchE_inv hmb_e with ⟨m5, hm5, vb, hvb, hmb⟩
          cases evalN_var_eq hvb rfl
          cases hmb with
          | conHit m6 _ _ _ _ _ _ tvargs _ teq tlen hbd =>
            rcases vargs_2 tlen with ⟨db, bb, rfl⟩; subst teq
            rcases evalN_global_inv hbd with ⟨m7, hm7, bvs, bd, hbvs, hblook, _, hbbody⟩
            rw [hp.l_binder_defeq] at hblook; injection hblook with hbd'; subst hbd'
            rcases evalListN_5_inv hbvs with ⟨_, _, _, _, _, _, _, _, _, _, b1, b2, b3, b4, b5, rfl, hb1, hb2, hb3, hb4, hb5⟩
            cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; cases evalN_var_eq hb3 rfl
            cases evalN_var_eq hb4 rfl; cases evalN_var_eq hb5 rfl
            have hm7le : m7 ≤ n := Nat.le_of_lt (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)))))
            rcases evalN_binder_defeq_sound hp ih hm7le hws (wf_mem0 hp hwa) (wf_mem1 hp hwa) (wf_mem0 hp hwb) (wf_mem1 hp hwb) hbbody with ⟨hda, oa, ob, hoa, hob, hbo⟩
            exact TT.c_lam hda hoa hob hbo
          | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
            rcases matchClauseN_default_inv hmb2 with ⟨m6, hm6, hdr⟩
            exact callRed (Nat.lt_trans hm6 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt))))) rfl rfl rfl hdr
        | conMiss _ _ _ _ _ _ _ _ _ hma3 =>
          cases hma3 with
          | conHit m4 _ _ _ _ _ _ pvargs _ peq plen hmb_e => -- Pi da ba
            rcases vargs_2 plen with ⟨da, ba, rfl⟩; subst peq
            rcases evalN_matchE_inv hmb_e with ⟨m5, hm5, vb, hvb, hmb⟩
            cases evalN_var_eq hvb rfl
            cases hmb with
            | conHit m6 _ _ _ _ _ _ tvargs _ teq tlen hbd =>
              rcases vargs_2 tlen with ⟨db, bb, rfl⟩; subst teq
              rcases evalN_global_inv hbd with ⟨m7, hm7, bvs, bd, hbvs, hblook, _, hbbody⟩
              rw [hp.l_binder_defeq] at hblook; injection hblook with hbd'; subst hbd'
              rcases evalListN_5_inv hbvs with ⟨_, _, _, _, _, _, _, _, _, _, b1, b2, b3, b4, b5, rfl, hb1, hb2, hb3, hb4, hb5⟩
              cases evalN_var_eq hb1 rfl; cases evalN_var_eq hb2 rfl; cases evalN_var_eq hb3 rfl
              cases evalN_var_eq hb4 rfl; cases evalN_var_eq hb5 rfl
              have hm7le : m7 ≤ n := Nat.le_of_lt (Nat.lt_trans hm7 (Nat.lt_trans (Nat.lt_succ_self _)
                (Nat.lt_trans hm5 (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt))))))
              rcases evalN_binder_defeq_sound hp ih hm7le hws (wf_mem0 hp hwa) (wf_mem1 hp hwa) (wf_mem0 hp hwb) (wf_mem1 hp hwb) hbbody with ⟨hda, oa, ob, hoa, hob, hbo⟩
              exact TT.c_pi hda hoa hob hbo
            | conMiss _ _ _ _ _ _ _ _ _ hmb2 =>
              rcases matchClauseN_default_inv hmb2 with ⟨m6, hm6, hdr⟩
              exact callRed (Nat.lt_trans hm6 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm5
                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)))))) rfl rfl rfl hdr
          | conMiss _ _ _ _ _ _ _ _ _ hma4 =>
            rcases matchClauseN_default_inv hma4 with ⟨m4, hm4, hdr⟩
            exact callRed (Nat.lt_trans hm4 (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm3lt)))) rfl rfl rfl hdr
    | conMiss _ _ _ _ _ _ _ _ _ hmeq3 => exact absurd hmeq3 matchClauseN_nil_false

/-! #### 6c. Type inference soundness (`kernel/infer.kc`, O-INF-1) -/

private theorem evalN_ensure_sort_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {ty u : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwty : WFVal ty)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("ty", ty)] fn_ensure_sort.body (Result.val u)) :
    TT.DefEq E Δ Γ ty (Val.con "Sort" [u]) := by
  unfold fn_ensure_sort at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vw, hvw, hmw⟩
  rcases evalN_global_inv hvw with ⟨m2, hm2, wvs, wd, hwvs, hwlook, _, hwbody⟩
  rw [hp.l_whnf] at hwlook; injection hwlook with hwd'; subst hwd'
  rcases evalListN_2_inv hwvs with ⟨_, _, _, _, ws, wty, rfl, hws', hwty'⟩
  cases evalN_var_eq hws' rfl; cases evalN_var_eq hwty' rfl
  cases hmw with
  | conHit _ _ _ _ _ _ _ svargs _ seq slen hret =>
    rcases vargs_1 slen with ⟨u', rfl⟩; subst seq
    cases evalN_var_eq hret rfl
    exact ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm) hws hwty hwbody
  | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
    rcases matchClauseN_default_inv hmw2 with ⟨_, _, hab⟩
    exact absurd hab evalN_abort_val_false

private theorem evalN_ensure_pi_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {ty r : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwty : WFVal ty)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("ty", ty)] fn_ensure_pi.body (Result.val r)) :
    ∃ d b, r = Val.con "Pi" [d, b] ∧ TT.DefEq E Δ Γ ty (Val.con "Pi" [d, b]) := by
  unfold fn_ensure_pi at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m1, hm1, w, hw, hmatch⟩
  rcases evalN_global_inv hw with ⟨m2, hm2, wvs, wd, hwvs, hwlook, _, hwbody⟩
  rw [hp.l_whnf] at hwlook; injection hwlook with hwd'; subst hwd'
  rcases evalListN_2_inv hwvs with ⟨_, _, _, _, ws, wty, rfl, hws', hwty'⟩
  cases evalN_var_eq hws' rfl; cases evalN_var_eq hwty' rfl
  rcases evalN_matchE_inv hmatch with ⟨_, _, vw, hvw, hmw⟩
  cases evalN_var_eq hvw rfl
  cases hmw with
  | conHit _ _ _ _ _ _ _ pvargs _ peq plen hret =>
    rcases vargs_2 plen with ⟨d, b, rfl⟩; subst peq
    cases evalN_var_eq hret rfl
    exact ⟨d, b, rfl, ih.whnf (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm) hws hwty hwbody⟩
  | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
    rcases matchClauseN_default_inv hmw2 with ⟨_, _, hab⟩
    exact absurd hab evalN_abort_val_false

private theorem evalN_ensure_defeq_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {expected actual r : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwe : WFVal expected) (hwa : WFVal actual)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("expected", expected), ("actual", actual)]
      fn_ensure_defeq.body (Result.val r)) :
    TT.DefEq E Δ Γ expected actual := by
  unfold fn_ensure_defeq at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, vd, hvd, hmd⟩
  rcases evalN_global_inv hvd with ⟨m2, hm2, dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_defeq] at hdlook; injection hdlook with hdd'; subst hdd'
  rcases evalListN_3_inv hdvs with ⟨_, _, _, _, _, _, ds, de, da, rfl, hds, hde, hda⟩
  cases evalN_var_eq hds rfl; cases evalN_var_eq hde rfl; cases evalN_var_eq hda rfl
  cases hmd with
  | conHit _ _ _ _ _ _ _ bvargs _ beq blen _ =>
    rw [vargs_0 blen] at beq; subst beq
    exact ih.defeq (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm) hws hwe hwa hdbody
  | conMiss _ _ _ _ _ _ _ _ _ hmd2 =>
    cases hmd2 with
    | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
    | conMiss _ _ _ _ _ _ _ _ _ hmd3 => exact absurd hmd3 matchClauseN_nil_false

private theorem evalN_proj_fields_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n : Nat} (ih : CoreSound TT WFVal n) :
    ∀ {m : Nat}, m ≤ n → ∀ {E Δ : Val} {Γ : CtxData} {sn x r res : Val} {isProp : Bool} {j i : Int},
      WFVal (mkScope E Δ Γ) → WFVal sn → WFVal x → WFVal r →
      EvalN p m
        [("s", mkScope E Δ Γ), ("sn", sn), ("x", x), ("is-prop", boolVal isProp),
         ("j", Val.int j), ("i", Val.int i), ("r", r)]
        fn_proj_fields.body (Result.val res) →
      ProjFieldsRel p TT.HasType TT.DefEq E Δ Γ sn x isProp j i r res := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro hm E Δ Γ sn x r res isProp j i hws hwsn hwx hwr h
    unfold fn_proj_fields at h; dsimp only at h
    rcases evalN_matchE_inv h with ⟨m1, hm1, vpi, hvpi, hmpi⟩
    rcases evalN_global_inv hvpi with ⟨m2, hm2, pvs, pd, hpvs, hplook, _, hpbody⟩
    rw [hp.l_proj_pi] at hplook; injection hplook with hpd'; subst hpd'
    rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
    cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
    rcases evalN_proj_pi_sound hp ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hm2 hm1) hm)) hws hwr hpbody
      with ⟨d, b, rfl, hpi_de⟩
    have hpi_wf : WFVal (Val.con "Pi" [d, b]) := hp.wf_eval hp.l_proj_pi (by simp) (wf_args2 hws hwr) hpbody
    have hd_wf : WFVal d := wf_mem0 hp hpi_wf
    have hb_wf : WFVal b := wf_mem1 hp hpi_wf
    rcases matchClauseN_con_hit rfl hmpi with ⟨m3, hm3, hif_lt⟩
    rcases evalN_matchE_inv hif_lt with ⟨m4, hm4, vlt, hvlt, hmlt⟩
    rcases evalN_int_lt_inv hvlt with ⟨_, _, _, _, j', i', hj', hi', hvlt_eq⟩
    have hj'' := evalN_var_eq hj' rfl; injection hj'' with hj'''; cases hj'''
    have hi'' := evalN_var_eq hi' rfl; injection hi'' with hi'''; cases hi'''
    subst hvlt_eq
    by_cases hji : j < i
    · simp only [hji, decide_true, boolVal] at hmlt
      rcases matchClauseN_con_hit rfl hmlt with ⟨m5, hm5, hif_prop⟩
      rcases evalN_matchE_inv hif_prop with ⟨m6, hm6, vchk, hvchk, hmchk⟩
      cases hmchk with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
      | conMiss _ _ _ _ _ _ _ _ _ hmchk2 =>
        cases hmchk2 with
        | conHit m7 _ _ _ _ _ _ bvargs _ beq blen hrec =>
          rw [vargs_0 blen] at beq; subst beq
          -- If isProp = true and bvars-below? b 0 = False, then proposition? s d must have returned True
          have hprop_req : isProp = true →
              Eval p [("e", b), ("off", Val.int 0)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∨
              ∃ td u, TT.HasType E Δ Γ d td ∧ TT.DefEq E Δ Γ td (Val.con "Sort" [u]) ∧
                Eval p [("a", u), ("b", Val.con "Zero" [])] fn_level_equiv.body (Result.val (Val.con "True" [])) := by
            intro hip
            subst hip
            rcases evalN_matchE_inv hvchk with ⟨m6', hm6', vip, hvip, hmip⟩
            cases evalN_var_eq hvip rfl
            rcases matchClauseN_con_hit rfl hmip with ⟨m6'', hm6'', hand2⟩
            rcases evalN_matchE_inv hand2 with ⟨m6''', hm6''', vnb, hvnb, hmnb⟩
            rcases evalN_global_inv hvnb with ⟨_, _, n1vs, n1d, hn1vs, hn1look, _, hn1body⟩
            rw [hp.l_not] at hn1look; injection hn1look with hn1d'; subst hn1d'
            rcases evalListN_1_inv hn1vs with ⟨_, _, vbv, rfl, hvbv⟩
            rcases evalN_global_inv hvbv with ⟨_, _, bvvs, bvd, hbvvs, hbvlook, _, hbvbody⟩
            rw [hp.l_bvars_below_p] at hbvlook; injection hbvlook with hbvd'; subst hbvd'
            rcases evalListN_2_inv hbvvs with ⟨_, _, _, _, bv1, bv2, rfl, hbv1, hbv2⟩
            cases evalN_var_eq hbv1 rfl
            have hbv2' := evalN_int_inv hbv2; injection hbv2' with hbv2''; subst hbv2''
            rcases evalN_not_inv hn1body with ⟨ht, _⟩ | ⟨_, hnb_t⟩
            · subst ht; exact Or.inl (evalN_to_eval hbvbody)
            · subst hnb_t
              rcases matchClauseN_con_hit rfl hmnb with ⟨m6'''', hm6'''', hnotp⟩
              rcases evalN_global_inv hnotp with ⟨m6p, hm6p, n2vs, n2d, hn2vs, hn2look, _, hn2body⟩
              rw [hp.l_not] at hn2look; injection hn2look with hn2d'; subst hn2d'
              rcases evalListN_1_inv hn2vs with ⟨m6p', hm6p', vp, rfl, hvp⟩
              have hvp_t : vp = Val.con "True" [] := by
                rcases evalN_not_inv hn2body with ⟨ht, _⟩ | ⟨_, hc⟩
                · exact ht
                · simp at hc
              subst hvp_t
              rcases evalN_global_inv hvp with ⟨m6p'', hm6p'', prvs, prd, hprvs, hprlook, _, hprbody⟩
              rw [hp.l_proposition_p] at hprlook; injection hprlook with hprd'; subst hprd'
              rcases evalListN_2_inv hprvs with ⟨_, _, _, _, pr1, pr2, rfl, hpr1, hpr2⟩
              cases evalN_var_eq hpr1 rfl; cases evalN_var_eq hpr2 rfl
              have hm6p''lt : m6p'' ≤ n :=
                Nat.le_of_lt (Nat.lt_of_lt_of_le
                  (Nat.lt_trans hm6p'' (Nat.lt_trans hm6p' (Nat.lt_trans hm6p (Nat.lt_trans hm6''''
                    (Nat.lt_trans hm6''' (Nat.lt_trans hm6'' (Nat.lt_trans hm6'
                      (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans hm4 (Nat.lt_trans hm3 hm1))))))))))) hm)
              exact Or.inr (evalN_proposition_sound hp ih hm6p''lt hws hd_wf hprbody)
          rcases evalN_global_inv hrec with ⟨m8, hm8, rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [hp.l_proj_fields] at hrlook; injection hrlook with hrd'; subst hrd'
          rcases evalListN_7_inv hrvs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, r1, r2, r3, r4, r5, r6, r7, rfl, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩
          cases evalN_var_eq hr1 rfl; cases evalN_var_eq hr2 rfl; cases evalN_var_eq hr3 rfl
          cases evalN_var_eq hr4 rfl; cases evalN_var_eq hr6 rfl
          rcases evalN_int_add_inv hr5 with ⟨_, _, _, _, j1, o1, hj1, ho1, hadd⟩
          have hj1' := evalN_var_eq hj1 rfl; injection hj1' with hj1''; cases hj1''
          have ho1' := evalN_int_inv ho1; injection ho1' with ho1''; injection ho1'' with ho1'''; cases ho1'''
          subst hadd
          rcases evalN_global_inv hr7 with ⟨_, _, ivs, id0, hivs, hilook, _, hibody⟩
          rw [hp.l_instantiate] at hilook; injection hilook with hid0'; subst hid0'
          rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
          cases evalN_var_eq hi1 rfl
          rcases evalN_con_inv hi2 with ⟨_, _, p2vs, hp2vs, hp2r⟩
          rcases evalListN_3_inv hp2vs with ⟨_, _, _, _, _, _, p2_1, p2_2, p2_3, rfl, hp2_1, hp2_2, hp2_3⟩
          cases evalN_var_eq hp2_1 rfl; cases evalN_var_eq hp2_2 rfl; cases evalN_var_eq hp2_3 rfl
          injection hp2r with hp2r'; subst hp2r'
          have hproj_wf : WFVal (Val.con "Proj" [sn, Val.int j, x]) :=
            wf_con3 hp (by decide) (by decide) hwsn (hp.wf_int j) hwx
          have hr7_wf : WFVal r7 := hp.wf_eval hp.l_instantiate (by simp) (wf_args2 hb_wf hproj_wf) hibody
          have hm8lt : m8 < m :=
            Nat.lt_trans hm8 (Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm6
                (Nat.lt_trans hm5 (Nat.lt_trans hm4 (Nat.lt_trans hm3 hm1))))))
          have hrest := ihm m8 hm8lt (Nat.le_of_lt (Nat.lt_of_lt_of_le hm8lt hm)) hws hwsn hwx hr7_wf hrbody
          exact ProjFieldsRel.step hji hpi_de hprop_req (evalN_to_eval hibody) hrest
        | conMiss _ _ _ _ _ _ _ _ _ hmchk3 => exact absurd hmchk3 matchClauseN_nil_false
    · simp only [hji, decide_false, boolVal] at hmlt
      rcases matchClauseN_con_miss (by decide) hmlt with ⟨m5, hm5, hmlt2⟩
      rcases matchClauseN_con_hit rfl hmlt2 with ⟨m6, hm6, hif_prop⟩
      rcases evalN_matchE_inv hif_prop with ⟨m7, hm7, vchk, hvchk, hmchk⟩
      cases hmchk with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
      | conMiss _ _ _ _ _ _ _ _ _ hmchk2 =>
        cases hmchk2 with
        | conHit _ _ _ _ _ _ _ bvargs _ beq blen hret =>
          rw [vargs_0 blen] at beq; subst beq
          cases evalN_var_eq hret rfl
          have hprop_req : isProp = true →
              ∃ td u, TT.HasType E Δ Γ res td ∧ TT.DefEq E Δ Γ td (Val.con "Sort" [u]) ∧
                Eval p [("a", u), ("b", Val.con "Zero" [])] fn_level_equiv.body (Result.val (Val.con "True" [])) := by
            intro hip; subst hip
            rcases evalN_matchE_inv hvchk with ⟨m7', hm7', vip, hvip, hmip⟩
            cases evalN_var_eq hvip rfl
            rcases matchClauseN_con_hit rfl hmip with ⟨m7'', hm7'', hnotp⟩
            rcases evalN_global_inv hnotp with ⟨m7p, hm7p, n2vs, n2d, hn2vs, hn2look, _, hn2body⟩
            rw [hp.l_not] at hn2look; injection hn2look with hn2d'; subst hn2d'
            rcases evalListN_1_inv hn2vs with ⟨m7p', hm7p', vp, rfl, hvp⟩
            have hvp_t : vp = Val.con "True" [] := by
              rcases evalN_not_inv hn2body with ⟨ht, _⟩ | ⟨_, hc⟩
              · exact ht
              · simp at hc
            subst hvp_t
            rcases evalN_global_inv hvp with ⟨m7p'', hm7p'', prvs, prd, hprvs, hprlook, _, hprbody⟩
            rw [hp.l_proposition_p] at hprlook; injection hprlook with hprd'; subst hprd'
            rcases evalListN_2_inv hprvs with ⟨_, _, _, _, pr1, pr2, rfl, hpr1, hpr2⟩
            cases evalN_var_eq hpr1 rfl; cases evalN_var_eq hpr2 rfl
            have hm7p''lt : m7p'' ≤ n :=
              Nat.le_of_lt (Nat.lt_of_lt_of_le
                (Nat.lt_trans hm7p'' (Nat.lt_trans hm7p' (Nat.lt_trans hm7p
                  (Nat.lt_trans hm7'' (Nat.lt_trans hm7' (Nat.lt_trans hm7
                    (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans hm4 (Nat.lt_trans hm3 hm1)))))))))) hm)
            exact evalN_proposition_sound hp ih hm7p''lt hws hd_wf hprbody
          exact ProjFieldsRel.stop hji hpi_de hprop_req
        | conMiss _ _ _ _ _ _ _ _ _ hmchk3 => exact absurd hmchk3 matchClauseN_nil_false

private theorem evalN_infer_proj_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {sn i x T : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwsn : WFVal sn) (hwx : WFVal x)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("sn", sn), ("i", i), ("x", x)]
      fn_infer_proj.body (Result.val T)) :
    TT.HasType E Δ Γ (Val.con "Proj" [sn, i, x]) T := by
  unfold fn_infer_proj at h; dsimp only at h
  rcases evalN_letE_inv h with ⟨m1, hm1, st, hst, hlet2⟩
  rcases evalN_global_inv hst with ⟨m2, hm2, wvs, wd, hwvs, hwlook, _, hwbody⟩
  rw [hp.l_whnf] at hwlook; injection hwlook with hwd'; subst hwd'
  rcases evalListN_2_inv hwvs with ⟨_, m3, _, hm3, ws, xt, rfl, hws', hxt⟩
  cases evalN_var_eq hws' rfl
  rcases evalN_global_inv hxt with ⟨m4, hm4, ivs, id0, hivs, hilook, _, hibody⟩
  rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
  rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, ix0, rfl, his0, hix0⟩
  cases evalN_var_eq his0 rfl; cases evalN_var_eq hix0 rfl
  have hm1lt : m1 < n := Nat.lt_of_lt_of_le hm1 hm
  have hx_ty : TT.HasType E Δ Γ x xt := ih.infer (Nat.lt_trans hm4 (Nat.lt_trans hm3 (Nat.lt_trans hm2 hm1lt))) hws hwx hibody
  have hxt_wf : WFVal xt := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwx) hibody
  have hst_eq : TT.DefEq E Δ Γ xt st := ih.whnf (Nat.lt_trans hm2 hm1lt) hws hxt_wf hwbody
  have hst_wf : WFVal st := hp.wf_eval hp.l_whnf (by simp) (wf_args2 hws hxt_wf) hwbody
  rcases evalN_letE_inv hlet2 with ⟨m5, hm5, argsV, hargsV, hmatch_hd⟩
  rcases evalN_global_inv hargsV with ⟨_, _, avs, ad, havs, halook, _, habody⟩
  rw [hp.l_app_args] at halook; injection halook with had'; subst had'
  rcases evalListN_1_inv havs with ⟨_, _, a1, rfl, ha1⟩; cases evalN_var_eq ha1 rfl
  rcases evalN_app_args_inv hp habody with ⟨hd_st, args, rfl, hst_app, hnot_st⟩
  rcases evalN_matchE_inv hmatch_hd with ⟨m6, hm6, vh, hvh, hmh⟩
  rcases evalN_global_inv hvh with ⟨_, _, hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_app_head] at hhlook; injection hhlook with hhd'; subst hhd'
  rcases evalListN_1_inv hhvs with ⟨_, _, h1, rfl, hh1⟩; cases evalN_var_eq hh1 rfl
  cases hmh with
  | conHit m7 _ _ _ _ _ _ cvargs _ ceq clen hif_eq =>
    rcases vargs_2 clen with ⟨nm, ls, rfl⟩; subst ceq
    have hhd_st : Val.con "Const" [nm, ls] = hd_st := by
      rw [hst_app] at hhbody; exact evalN_app_head_unique hp hnot_st hhbody
    subst hhd_st
    rcases evalN_matchE_inv hif_eq with ⟨m8, hm8, veq, hveq, hmeq⟩
    cases hmeq with
    | conHit m9 _ _ _ _ _ _ bvargs _ beq blen hproj =>
      rw [vargs_0 blen] at beq; subst beq
      rcases evalN_equal_true_inv hveq with ⟨_, _, _, _, u1, u2, hu1, hu2, hu_eq⟩
      cases evalN_var_eq hu1 rfl; cases evalN_var_eq hu2 rfl; subst hu_eq
      rcases evalN_matchE_inv hproj with ⟨m10, hm10, vp, hvp, hmp⟩
      rcases evalN_global_inv hvp with ⟨_, _, pvs, pd, hpvs, hplook, _, hpbody⟩
      rw [hp.l_projectable_p] at hplook; injection hplook with hpd'; subst hpd'
      rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
      rcases evalN_global_inv hp1 with ⟨_, _, evs, ed, hevs, helook, _, hebody⟩
      rw [hp.l_scope_env] at helook; injection helook with hed'; subst hed'
      rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩; cases evalN_var_eq he1 rfl
      cases evalN_scope_env_inv hebody; cases evalN_var_eq hp2 rfl
      cases hmp with
      | conHit m11 _ _ _ _ _ _ pvargs _ peq plen hpair =>
        rcases vargs_1 plen with ⟨pair, rfl⟩; subst peq
        rcases evalN_matchE_inv hpair with ⟨m12, hm12, vp', hvp', hmp'⟩
        cases evalN_var_eq hvp' rfl
        cases hmp' with
        | conHit m13 _ _ _ _ _ _ mkvargs _ mkeq mklen hind =>
          rcases vargs_2 mklen with ⟨ind, cinfo, rfl⟩; subst mkeq
          rcases evalN_matchE_inv hind with ⟨m14, hm14, vi, hvi, hmi⟩
          cases evalN_var_eq hvi rfl
          cases hmi with
          | conHit m15 _ _ _ _ _ _ ivargs _ ieq ilen hcond1 =>
            rcases vargs_7 ilen with ⟨p0v, nidx, all, ctors, isRec, isRefl, lvl, rfl⟩; subst ieq
            -- Guard 1: not (= (length args) p)
            rcases evalN_matchE_inv hcond1 with ⟨m16, hm16, vg1, hvg1, hmg1⟩
            cases hmg1 with
            | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
            | conMiss _ _ _ _ _ _ _ _ _ hmg1' =>
              cases hmg1' with
              | conHit m17 _ _ _ _ _ _ g1vargs _ g1eq g1len hcond2 =>
                rw [vargs_0 g1len] at g1eq; subst g1eq
                rcases evalN_global_inv hvg1 with ⟨_, _, n1vs, n1d, hn1vs, hn1look, _, hn1body⟩
                rw [hp.l_not] at hn1look; injection hn1look with hn1d'; subst hn1d'
                rcases evalListN_1_inv hn1vs with ⟨_, _, veq1, rfl, hveq1⟩
                have hveq1_t : veq1 = Val.con "True" [] := by
                  rcases evalN_not_inv hn1body with ⟨ht, _⟩ | ⟨_, hc⟩
                  · exact ht
                  · simp at hc
                subst hveq1_t
                rcases evalN_int_eq_true_inv hveq1 with ⟨_, _, _, _, l1, p0, hl1, hp0, hl_eq⟩
                rcases evalN_global_inv hl1 with ⟨_, _, l1vs, l1d, hl1vs, hl1look, _, hl1body⟩
                rw [hp.l_length] at hl1look; injection hl1look with hl1d'; subst hl1d'
                rcases evalListN_1_inv hl1vs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
                rcases evalN_length_inv hp hl1body with ⟨args', ha_eq, hl1_val⟩
                cases encodeValList_inj ha_eq; injection hl1_val with hl1_eq; cases hl1_eq
                cases evalN_var_eq hp0 rfl
                -- Guard 2: not (< i (ctor-num-fields cinfo))
                rcases evalN_matchE_inv hcond2 with ⟨m18, hm18, vg2, hvg2, hmg2⟩
                cases hmg2 with
                | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
                | conMiss _ _ _ _ _ _ _ _ _ hmg2' =>
                  cases hmg2' with
                  | conHit m19 _ _ _ _ _ _ g2vargs _ g2eq g2len hcond3 =>
                    rw [vargs_0 g2len] at g2eq; subst g2eq
                    rcases evalN_global_inv hvg2 with ⟨_, _, n2vs, n2d, hn2vs, hn2look, _, hn2body⟩
                    rw [hp.l_not] at hn2look; injection hn2look with hn2d'; subst hn2d'
                    rcases evalListN_1_inv hn2vs with ⟨_, _, vlt2, rfl, hvlt2⟩
                    have hvlt2_t : vlt2 = Val.con "True" [] := by
                      rcases evalN_not_inv hn2body with ⟨ht, _⟩ | ⟨_, hc⟩
                      · exact ht
                      · simp at hc
                    subst hvlt2_t
                    rcases evalN_int_lt_inv hvlt2 with ⟨_, _, _, _, iI, nf, hi1, hnf1, hlt2_eq⟩
                    cases evalN_var_eq hi1 rfl
                    rcases evalN_global_inv hnf1 with ⟨_, _, nfvs, nfd, hnfvs, hnflook, _, hnfbody⟩
                    rw [hp.l_ctor_num_fields] at hnflook; injection hnflook with hnfd'; subst hnfd'
                    rcases evalListN_1_inv hnfvs with ⟨_, _, nf1, rfl, hnf1'⟩; cases evalN_var_eq hnf1' rfl
                    have hi_lt : iI < nf := by
                      by_cases hlt : iI < nf
                      · exact hlt
                      · simp [hlt, boolVal] at hlt2_eq
                    -- Guard 3: not (= (length ls) (length (constant-uparams cinfo)))
                    rcases evalN_matchE_inv hcond3 with ⟨m20, hm20, vg3, hvg3, hmg3⟩
                    cases hmg3 with
                    | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
                    | conMiss _ _ _ _ _ _ _ _ _ hmg3' =>
                      cases hmg3' with
                      | conHit m21 _ _ _ _ _ _ g3vargs _ g3eq g3len hlet_ip =>
                        rw [vargs_0 g3len] at g3eq; subst g3eq
                        rcases evalN_global_inv hvg3 with ⟨_, _, n3vs, n3d, hn3vs, hn3look, _, hn3body⟩
                        rw [hp.l_not] at hn3look; injection hn3look with hn3d'; subst hn3d'
                        rcases evalListN_1_inv hn3vs with ⟨_, _, veq3, rfl, hveq3⟩
                        have hveq3_t : veq3 = Val.con "True" [] := by
                          rcases evalN_not_inv hn3body with ⟨ht, _⟩ | ⟨_, hc⟩
                          · exact ht
                          · simp at hc
                        subst hveq3_t
                        rcases evalN_int_eq_true_inv hveq3 with ⟨_, _, _, _, lls, lcus, hlls, hlcus, hlen_ls⟩
                        rcases evalN_global_inv hlls with ⟨_, _, lsvs, lsd, hlsvs, hlslook, _, hlsbody⟩
                        rw [hp.l_length] at hlslook; injection hlslook with hlsd'; subst hlsd'
                        rcases evalListN_1_inv hlsvs with ⟨_, _, lsv1, rfl, hlsv1⟩; cases evalN_var_eq hlsv1 rfl
                        rcases evalN_length_inv hp hlsbody with ⟨lsL, hls_eq, hlls_val⟩
                        injection hlls_val with hlls_eq; cases hlls_eq
                        rcases evalN_global_inv hlcus with ⟨_, _, lcvs, lcd, hlcvs, hlclook, _, hlcbody⟩
                        rw [hp.l_length] at hlclook; injection hlclook with hlcd'; subst hlcd'
                        rcases evalListN_1_inv hlcvs with ⟨_, _, cus, rfl, hcus⟩
                        rcases evalN_global_inv hcus with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
                        rw [hp.l_constant_uparams] at hulook; injection hulook with hud'; subst hud'
                        rcases evalListN_1_inv huvs with ⟨_, _, u1, rfl, hu1⟩; cases evalN_var_eq hu1 rfl
                        rcases evalN_length_inv hp hlcbody with ⟨cusL, hcus_eq, hlcus_val⟩
                        injection hlcus_val with hlcus_eq; cases hlcus_eq
                        have hlen_nat : lsL.length = cusL.length := by omega
                        -- let* ((is-prop ...) (ctype ...)) (proj-fields ...)
                        rcases evalN_letE_inv hlet_ip with ⟨m22, hm22, isPropV, _, hlet_ct⟩
                        rcases evalN_letE_inv hlet_ct with ⟨m23, hm23, ctyInst, hctyInst, hpf⟩
                        rcases evalN_global_inv hctyInst with ⟨_, _, ilvs, ild, hilvs, hillook, _, hilbody⟩
                        rw [hp.l_instantiate_levels] at hillook; injection hillook with hild'; subst hild'
                        rcases evalListN_2_inv hilvs with ⟨_, _, _, _, ctype, substV, rfl, hctype, hsubstV⟩
                        rcases evalN_global_inv hctype with ⟨_, _, ctvs, ctd, hctvs, hctlook, _, hctbody⟩
                        rw [hp.l_constant_type] at hctlook; injection hctlook with hctd'; subst hctd'
                        rcases evalListN_1_inv hctvs with ⟨_, _, ct1, rfl, hct1⟩; cases evalN_var_eq hct1 rfl
                        rcases evalN_global_inv hsubstV with ⟨_, _, zvs, zd, hzvs, hzlook, _, hzbody⟩
                        rw [hp.l_zip_pairs] at hzlook; injection hzlook with hzd'; subst hzd'
                        rcases evalListN_2_inv hzvs with ⟨_, _, _, _, cus2, z2, rfl, hcus2, hz2⟩
                        cases evalN_var_eq hz2 rfl
                        rcases evalN_global_inv hcus2 with ⟨_, _, u2vs, u2d, hu2vs, hu2look, _, hu2body⟩
                        rw [hp.l_constant_uparams] at hu2look; injection hu2look with hu2d'; subst hu2d'
                        rcases evalListN_1_inv hu2vs with ⟨_, _, u2_1, rfl, hu2_1⟩; cases evalN_var_eq hu2_1 rfl
                        have hcus_eq2 : cus2 = cus := by
                          have := eval_det (evalN_to_eval hu2body) (evalN_to_eval hubody)
                          injection this
                        subst hcus_eq2
                        rcases evalN_global_inv hpf with ⟨m24, hm24, pfvs, pfd, hpfvs, hpflook, _, hpfbody⟩
                        rw [hp.l_proj_fields] at hpflook; injection hpflook with hpfd'; subst hpfd'
                        rcases evalListN_7_inv hpfvs with ⟨_, _, _, _, _, _, m25, _, _, _, _, _, _, hm25,
                          pf1, pf2, pf3, pf4, pf5, pf6, r0, rfl, hpf1, hpf2, hpf3, hpf4, hpf5, hpf6, hr0⟩
                        cases evalN_var_eq hpf1 rfl; cases evalN_var_eq hpf2 rfl
                        cases evalN_var_eq hpf3 rfl; cases evalN_var_eq hpf4 rfl
                        have hpf5' := evalN_int_inv hpf5; injection hpf5' with hpf5''; subst hpf5''
                        cases evalN_var_eq hpf6 rfl
                        -- Extract that isPropV is boolVal isProp directly from hpfbody's match on is-prop
                        have hisProp_bool : ∃ isProp : Bool, isPropV = boolVal isProp := by
                          unfold fn_proj_fields at hpfbody; dsimp only at hpfbody
                          rcases evalN_matchE_inv hpfbody with ⟨_, _, _, _, hmpi'⟩
                          cases hmpi' with
                          | conHit _ _ _ _ _ _ _ pvs' _ _ plen' hif' =>
                            rcases vargs_2 plen' with ⟨_, _, rfl⟩
                            rcases evalN_matchE_inv hif' with ⟨_, _, _, _, hmlt'⟩
                            cases hmlt' with
                            | conHit _ _ _ _ _ _ _ bvs' _ _ blen' hifp' =>
                              rw [vargs_0 blen'] at hifp'
                              rcases evalN_matchE_inv hifp' with ⟨_, _, _, hvchk', _⟩
                              rcases evalN_matchE_inv hvchk' with ⟨_, _, vip', hvip', hmip'⟩
                              cases evalN_var_eq hvip' rfl
                              cases hmip' with
                              | conHit _ _ _ _ _ _ _ vargs _ heq hlen _ =>
                                rw [vargs_0 hlen] at heq; exact ⟨true, heq⟩
                              | conMiss _ _ _ _ _ _ _ _ _ hmip2' =>
                                cases hmip2' with
                                | conHit _ _ _ _ _ _ _ vargs _ heq hlen _ =>
                                  rw [vargs_0 hlen] at heq; exact ⟨false, heq⟩
                                | conMiss _ _ _ _ _ _ _ _ _ hmip3' => exact absurd hmip3' matchClauseN_nil_false
                            | conMiss _ _ _ _ _ _ _ _ _ hmlt2' =>
                              cases hmlt2' with
                              | conHit _ _ _ _ _ _ _ bvs' _ _ blen' hifp' =>
                                rw [vargs_0 blen'] at hifp'
                                rcases evalN_matchE_inv hifp' with ⟨_, _, _, hvchk', _⟩
                                rcases evalN_matchE_inv hvchk' with ⟨_, _, vip', hvip', hmip'⟩
                                cases evalN_var_eq hvip' rfl
                                cases hmip' with
                                | conHit _ _ _ _ _ _ _ vargs _ heq hlen _ =>
                                  rw [vargs_0 hlen] at heq; exact ⟨true, heq⟩
                                | conMiss _ _ _ _ _ _ _ _ _ hmip2' =>
                                  cases hmip2' with
                                  | conHit _ _ _ _ _ _ _ vargs _ heq hlen _ =>
                                    rw [vargs_0 hlen] at heq; exact ⟨false, heq⟩
                                  | conMiss _ _ _ _ _ _ _ _ _ hmip3' => exact absurd hmip3' matchClauseN_nil_false
                              | conMiss _ _ _ _ _ _ _ _ _ hmlt3' => exact absurd hmlt3' matchClauseN_nil_false
                          | conMiss _ _ _ _ _ _ _ _ _ hmpi2' => exact absurd hmpi2' matchClauseN_nil_false
                        rcases evalN_global_inv hr0 with ⟨m26, hm26, pavs, pad, hpavs, hpalook, _, hpabody⟩
                        rw [hp.l_proj_args] at hpalook; injection hpalook with hpad'; subst hpad'
                        rcases evalListN_3_inv hpavs with ⟨_, _, _, _, _, _, pa1, pa2, pa3, rfl, hpa1, hpa2, hpa3⟩
                        cases evalN_var_eq hpa1 rfl; cases evalN_var_eq hpa2 rfl; cases evalN_var_eq hpa3 rfl
                        have hm23lt : m23 < n :=
                          Nat.lt_trans hm23 (Nat.lt_trans hm22 (Nat.lt_trans (Nat.lt_succ_self _)
                            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm20
                              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                                (Nat.lt_trans hm18 (Nat.lt_trans (Nat.lt_succ_self _)
                                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm16
                                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm14
                                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm12
                                        (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm10
                                          (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm8
                                            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hm6
                                              (Nat.lt_trans hm5 hm1lt)))))))))))))))))))))
                        have ⟨hhd_wf, hargs_wf⟩ := wf_applyArgs_inv hp (hst_app ▸ hst_wf)
                        have hls_wf : WFVal ls := wf_mem1 hp hhd_wf
                        have hp_wf := hp.wf_eval hp.l_projectable_p (by simp) (wf_args2 (wf_mem0 hp hws) hwsn) hpbody
                        have hcinfo_wf : WFVal cinfo := wf_mem1 hp (wf_mem0 hp hp_wf)
                        have hctype_wf : WFVal ctype := hp.wf_eval hp.l_constant_type (by simp) (wf_args1 hcinfo_wf) hctbody
                        have hcus_wf := hp.wf_eval hp.l_constant_uparams (by simp) (wf_args1 hcinfo_wf) hubody
                        have hsubst_wf : WFVal substV := hp.wf_eval hp.l_zip_pairs (by simp) (wf_args2 hcus_wf hls_wf) hzbody
                        have hctyInst_wf : WFVal ctyInst := hp.wf_eval hp.l_instantiate_levels (by simp) (wf_args2 hctype_wf hsubst_wf) hilbody
                        have hr0_wf : WFVal r0 := hp.wf_eval hp.l_proj_args (by simp) (wf_args3 hws hctyInst_wf (wf_encodeValList hp hargs_wf)) hpabody
                        have hpa_rel := evalN_proj_args_sound hp ih
                          (Nat.le_of_lt (Nat.lt_trans hm26 (Nat.lt_trans hm25 (Nat.lt_trans hm24 hm23lt)))) hws hctyInst_wf hargs_wf hpabody
                        rcases hisProp_bool with ⟨isProp, rfl⟩
                        have hpf_rel := evalN_proj_fields_sound hp ih
                          (Nat.le_of_lt (Nat.lt_trans hm24 hm23lt)) hws hwsn hwx hr0_wf hpfbody
                        exact TT.t_proj hx_ty hst_eq hst_app (evalN_to_eval hpbody) hl_eq
                          (evalN_to_eval hnfbody) hi_lt (evalN_to_eval hubody) hls_eq hcus_eq hlen_nat
                          (evalN_to_eval hctbody) (evalN_to_eval hzbody) (evalN_to_eval hilbody)
                          hpa_rel hpf_rel
                      | conMiss _ _ _ _ _ _ _ _ _ hmg3'' => exact absurd hmg3'' matchClauseN_nil_false
                  | conMiss _ _ _ _ _ _ _ _ _ hmg2'' => exact absurd hmg2'' matchClauseN_nil_false
              | conMiss _ _ _ _ _ _ _ _ _ hmg1'' => exact absurd hmg1'' matchClauseN_nil_false
          | conMiss _ _ _ _ _ _ _ _ _ hmi2 => exact absurd hmi2 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hmp2 => exact absurd hmp2 matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hmp2 =>
        cases hmp2 with
        | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
        | conMiss _ _ _ _ _ _ _ _ _ hmp3 => exact absurd hmp3 matchClauseN_nil_false
    | conMiss _ _ _ _ _ _ _ _ _ hmeq2 =>
      cases hmeq2 with
      | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
      | conMiss _ _ _ _ _ _ _ _ _ hmeq3 => exact absurd hmeq3 matchClauseN_nil_false
  | conMiss _ _ _ _ _ _ _ _ _ hmh2 =>
    rcases matchClauseN_default_inv hmh2 with ⟨_, _, hab⟩
    exact absurd hab evalN_abort_val_false

private theorem evalN_infer_in_sound {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {n m : Nat} (ih : CoreSound TT WFVal n) (hm : m ≤ n)
    {E Δ : Val} {Γ : CtxData} {e T : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwe : WFVal e)
    (h : EvalN p m [("s", mkScope E Δ Γ), ("e", e)] fn_infer_in.body (Result.val T)) :
    TT.HasType E Δ Γ e T := by
  unfold fn_infer_in at h; dsimp only at h
  rcases evalN_matchE_inv h with ⟨m1, hm1, ve, hve, hme⟩
  cases evalN_var_eq hve rfl
  have hm1lt : m1 < n := Nat.lt_of_lt_of_le hm1 hm
  cases hme with
  | conHit _ _ _ _ _ _ _ _ _ _ _ hab => -- BVar i
    exact absurd hab evalN_abort_val_false
  | conMiss _ _ _ _ _ _ _ _ _ hme2 =>
    cases hme2 with
    | conHit _ _ _ _ _ _ _ fvargs _ feq flen hfvar => -- FVar k (T-VAR)
      rcases vargs_1 flen with ⟨kv, rfl⟩; subst feq
      rcases evalN_global_inv hfvar with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [hp.l_local_type] at hllook; injection hllook with hld'; subst hld'
      rcases evalListN_1_inv hlvs with ⟨_, _, entry, rfl, hentry⟩
      rcases evalN_global_inv hentry with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
      rw [hp.l_scope_local] at hslook; injection hslook with hsd'; subst hsd'
      rcases evalListN_2_inv hsvs with ⟨_, _, _, _, s1, s2, rfl, hs1, hs2⟩
      cases evalN_var_eq hs1 rfl; cases evalN_var_eq hs2 rfl
      have hkv_int : ∃ kI : Int, kv = Val.int kI := by
        unfold fn_scope_local at hsbody; dsimp only at hsbody
        rcases evalN_matchE_inv hsbody with ⟨_, _, vs', hvs', hms'⟩
        cases evalN_var_eq hvs' rfl
        rcases matchClauseN_con_hit rfl hms' with ⟨_, _, hb1⟩
        rcases evalN_matchE_inv hb1 with ⟨_, _, vc', hvc', hmc'⟩
        cases evalN_var_eq hvc' rfl
        rcases matchClauseN_con_hit rfl hmc' with ⟨_, _, hb2⟩
        rcases evalN_matchE_inv hb2 with ⟨_, _, vb', hvb', _⟩
        rcases evalN_matchE_inv hvb' with ⟨_, _, vn', hvn', _⟩
        rcases evalN_global_inv hvn' with ⟨_, _, nvs', nd', hnvs', hnlook', _, _⟩
        rw [hp.l_not] at hnlook'; injection hnlook' with hnd'; subst hnd'
        rcases evalListN_1_inv hnvs' with ⟨_, _, vlt', rfl, hvlt'⟩
        rcases evalN_int_lt_inv hvlt' with ⟨_, _, _, _, a', _, ha', _, _⟩
        exact ⟨a', (evalN_var_eq ha' rfl).symm⟩
      rcases hkv_int with ⟨kI, rfl⟩
      rcases evalN_scope_local_inv hp hsbody with ⟨_, _, hlook_k⟩
      exact TT.t_var hlook_k (evalN_local_type_inv hlbody)
    | conMiss _ _ _ _ _ _ _ _ _ hme3 =>
      cases hme3 with
      | conHit _ _ _ _ _ _ _ svargs _ seq slen hsort => -- Sort l (T-SORT)
        rcases vargs_1 slen with ⟨l, rfl⟩; subst seq
        rcases evalN_global_inv hsort with ⟨_, _, svs, sd, hsvs, hslook, _, hsbody⟩
        rw [hp.l_infer_sort] at hslook; injection hslook with hsd'; subst hsd'
        rcases evalListN_2_inv hsvs with ⟨_, _, _, _, s1, s2, rfl, hs1, hs2⟩
        cases evalN_var_eq hs1 rfl; cases evalN_var_eq hs2 rfl
        unfold fn_infer_sort at hsbody; dsimp only at hsbody
        rcases evalN_matchE_inv hsbody with ⟨_, _, vw, hvw, hmw⟩
        rcases evalN_global_inv hvw with ⟨_, _, wvs, wd, hwvs, hwlook, _, hwbody⟩
        rw [hp.l_well_scoped_p] at hwlook; injection hwlook with hwd'; subst hwd'
        rcases evalListN_2_inv hwvs with ⟨_, _, _, _, w1, w2, rfl, hw1, hw2⟩
        cases evalN_var_eq hw1 rfl; cases evalN_var_eq hw2 rfl
        cases hmw with
        | conHit _ _ _ _ _ _ _ bvargs _ beq blen hret =>
          rw [vargs_0 blen] at beq; subst beq
          rcases evalN_con_inv hret with ⟨_, _, s1vs, hs1vs, hs1r⟩
          rcases evalListN_1_inv hs1vs with ⟨_, _, sc, rfl, hsc⟩
          rcases evalN_con_inv hsc with ⟨_, _, s2vs, hs2vs, hs2r⟩
          rcases evalListN_1_inv hs2vs with ⟨_, _, l', rfl, hl'⟩
          cases evalN_var_eq hl' rfl
          injection hs2r with hs2r'; subst hs2r'
          injection hs1r with hs1r'; subst hs1r'
          exact TT.t_sort (evalN_to_eval hwbody)
        | conMiss _ _ _ _ _ _ _ _ _ hmw2 =>
          cases hmw2 with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
          | conMiss _ _ _ _ _ _ _ _ _ hmw3 => exact absurd hmw3 matchClauseN_nil_false
      | conMiss _ _ _ _ _ _ _ _ _ hme4 =>
        cases hme4 with
        | conHit _ _ _ _ _ _ _ cvargs _ ceq clen hconst => -- Const c ls (T-CONST)
          rcases vargs_2 clen with ⟨c, ls, rfl⟩; subst ceq
          rcases evalN_global_inv hconst with ⟨_, _, cvs, cd, hcvs, hclook, _, hcbody⟩
          rw [hp.l_infer_const] at hclook; injection hclook with hcd'; subst hcd'
          rcases evalListN_3_inv hcvs with ⟨_, _, _, _, _, _, c1, c2, c3, rfl, hc1, hc2, hc3⟩
          cases evalN_var_eq hc1 rfl; cases evalN_var_eq hc2 rfl; cases evalN_var_eq hc3 rfl
          unfold fn_infer_const at hcbody; dsimp only at hcbody
          rcases evalN_matchE_inv hcbody with ⟨_, _, vl, hvl, hml⟩
          rcases evalN_global_inv hvl with ⟨_, _, lvs, ld, hlvs, hllook, _, hlbody⟩
          rw [hp.l_env_lookup] at hllook; injection hllook with hld'; subst hld'
          rcases evalListN_2_inv hlvs with ⟨_, _, _, _, l1, l2, rfl, hl1, hl2⟩
          rcases evalN_global_inv hl1 with ⟨_, _, evs, ed, hevs, helook, _, hebody⟩
          rw [hp.l_scope_env] at helook; injection helook with hed'; subst hed'
          rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩; cases evalN_var_eq he1 rfl
          cases evalN_scope_env_inv hebody; cases evalN_var_eq hl2 rfl
          cases hml with
          | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
          | conMiss _ _ _ _ _ _ _ _ _ hml2 =>
            cases hml2 with
            | conHit _ _ _ _ _ _ _ ivargs _ ieq ilen hlet =>
              rcases vargs_1 ilen with ⟨info, rfl⟩; subst ieq
              rcases evalN_letE_inv hlet with ⟨_, _, us, hus, hcond1⟩
              rcases evalN_global_inv hus with ⟨_, _, uvs, ud, huvs, hulook, _, hubody⟩
              rw [hp.l_constant_uparams] at hulook; injection hulook with hud'; subst hud'
              rcases evalListN_1_inv huvs with ⟨_, _, u1, rfl, hu1⟩; cases evalN_var_eq hu1 rfl
              rcases evalN_matchE_inv hcond1 with ⟨_, _, vg1, hvg1, hmg1⟩
              cases hmg1 with
              | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
              | conMiss _ _ _ _ _ _ _ _ _ hmg1' =>
                cases hmg1' with
                | conHit _ _ _ _ _ _ _ g1vargs _ g1eq g1len hcond2 =>
                  rw [vargs_0 g1len] at g1eq; subst g1eq
                  rcases evalN_global_inv hvg1 with ⟨_, _, n1vs, n1d, hn1vs, hn1look, _, hn1body⟩
                  rw [hp.l_not] at hn1look; injection hn1look with hn1d'; subst hn1d'
                  rcases evalListN_1_inv hn1vs with ⟨_, _, veq1, rfl, hveq1⟩
                  have hveq1_t : veq1 = Val.con "True" [] := by
                    rcases evalN_not_inv hn1body with ⟨ht, _⟩ | ⟨_, hc⟩
                    · exact ht
                    · simp at hc
                  subst hveq1_t
                  rcases evalN_int_eq_true_inv hveq1 with ⟨_, _, _, _, lls, lus, hlls, hlus, hlen_eq⟩
                  rcases evalN_global_inv hlls with ⟨_, _, l1vs, l1d, hl1vs, hl1look, _, hl1body⟩
                  rw [hp.l_length] at hl1look; injection hl1look with hl1d'; subst hl1d'
                  rcases evalListN_1_inv hl1vs with ⟨_, _, lv1, rfl, hlv1⟩; cases evalN_var_eq hlv1 rfl
                  rcases evalN_length_inv hp hl1body with ⟨lsL, hls_eq, hlls_val⟩
                  injection hlls_val with hlls_eq; cases hlls_eq
                  rcases evalN_global_inv hlus with ⟨_, _, l2vs, l2d, hl2vs, hl2look, _, hl2body⟩
                  rw [hp.l_length] at hl2look; injection hl2look with hl2d'; subst hl2d'
                  rcases evalListN_1_inv hl2vs with ⟨_, _, lv2, rfl, hlv2⟩; cases evalN_var_eq hlv2 rfl
                  rcases evalN_length_inv hp hl2body with ⟨usL, hus_eq, hlus_val⟩
                  injection hlus_val with hlus_eq; cases hlus_eq
                  have hlen_nat : lsL.length = usL.length := by omega
                  rcases evalN_matchE_inv hcond2 with ⟨_, _, vg2, hvg2, hmg2⟩
                  cases hmg2 with
                  | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
                  | conMiss _ _ _ _ _ _ _ _ _ hmg2' =>
                    cases hmg2' with
                    | conHit _ _ _ _ _ _ _ g2vargs _ g2eq g2len hinst =>
                      rw [vargs_0 g2len] at g2eq; subst g2eq
                      rcases evalN_global_inv hvg2 with ⟨_, _, n2vs, n2d, hn2vs, hn2look, _, hn2body⟩
                      rw [hp.l_not] at hn2look; injection hn2look with hn2d'; subst hn2d'
                      rcases evalListN_1_inv hn2vs with ⟨_, _, vall, rfl, hvall⟩
                      have hvall_t : vall = Val.con "True" [] := by
                        rcases evalN_not_inv hn2body with ⟨ht, _⟩ | ⟨_, hc⟩
                        · exact ht
                        · simp at hc
                      subst hvall_t
                      rcases evalN_global_inv hvall with ⟨_, _, avs, ad, havs, halook, _, habody⟩
                      rw [hp.l_all_p] at halook; injection halook with had'; subst had'
                      rcases evalListN_2_inv havs with ⟨_, _, _, _, a1, a2, rfl, ha1, ha2⟩
                      cases ha1
                      cases evalN_var_eq ha2 rfl
                      rw [hls_eq] at habody
                      have hws_all := evalN_all_well_scoped_inv hp (s := mkScope E Δ Γ) rfl habody
                      rcases evalN_global_inv hinst with ⟨_, _, ilvs, ild, hilvs, hillook, _, hilbody⟩
                      rw [hp.l_instantiate_levels] at hillook; injection hillook with hild'; subst hild'
                      rcases evalListN_2_inv hilvs with ⟨_, _, _, _, ty, substV, rfl, hty, hsubstV⟩
                      rcases evalN_global_inv hty with ⟨_, _, ctvs, ctd, hctvs, hctlook, _, hctbody⟩
                      rw [hp.l_constant_type] at hctlook; injection hctlook with hctd'; subst hctd'
                      rcases evalListN_1_inv hctvs with ⟨_, _, ct1, rfl, hct1⟩; cases evalN_var_eq hct1 rfl
                      rcases evalN_global_inv hsubstV with ⟨_, _, zvs, zd, hzvs, hzlook, _, hzbody⟩
                      rw [hp.l_zip_pairs] at hzlook; injection hzlook with hzd'; subst hzd'
                      rcases evalListN_2_inv hzvs with ⟨_, _, _, _, z1, z2, rfl, hz1, hz2⟩
                      cases evalN_var_eq hz1 rfl; cases evalN_var_eq hz2 rfl
                      exact TT.t_const (evalN_to_eval hlbody) (evalN_to_eval hubody) (evalN_to_eval hctbody)
                        hls_eq hus_eq hlen_nat hws_all (evalN_to_eval hzbody) (evalN_to_eval hilbody)
                    | conMiss _ _ _ _ _ _ _ _ _ hmg2'' => exact absurd hmg2'' matchClauseN_nil_false
                | conMiss _ _ _ _ _ _ _ _ _ hmg1'' => exact absurd hmg1'' matchClauseN_nil_false
            | conMiss _ _ _ _ _ _ _ _ _ hml3 => exact absurd hml3 matchClauseN_nil_false
        | conMiss _ _ _ _ _ _ _ _ _ hme5 =>
          cases hme5 with
          | conHit m2 _ _ _ _ _ _ avargs _ aeq alen happ => -- App f a (T-APP)
            rcases vargs_2 alen with ⟨f, a, rfl⟩; subst aeq
            rcases evalN_global_inv happ with ⟨m3, hm3, avs, ad, havs, halook, _, habody⟩
            rw [hp.l_infer_app] at halook; injection halook with had'; subst had'
            rcases evalListN_3_inv havs with ⟨_, _, _, _, _, _, a1, a2, a3, rfl, ha1, ha2, ha3⟩
            cases evalN_var_eq ha1 rfl; cases evalN_var_eq ha2 rfl; cases evalN_var_eq ha3 rfl
            unfold fn_infer_app at habody; dsimp only at habody
            have hm3lt : m3 < n :=
              Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt)))))
            rcases evalN_matchE_inv habody with ⟨m4, hm4, vpi, hvpi, hmpi⟩
            rcases evalN_global_inv hvpi with ⟨m5, hm5, pvs, pd, hpvs, hplook, _, hpbody⟩
            rw [hp.l_ensure_pi] at hplook; injection hplook with hpd'; subst hpd'
            rcases evalListN_2_inv hpvs with ⟨_, m6, _, hm6, ps0, ft, rfl, hps0, hft⟩
            cases evalN_var_eq hps0 rfl
            rcases evalN_global_inv hft with ⟨m7, hm7, ivs, id0, hivs, hilook, _, hibody⟩
            rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
            rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, if0, rfl, his0, hif0⟩
            cases evalN_var_eq his0 rfl; cases evalN_var_eq hif0 rfl
            have hf_wf : WFVal f := wf_mem0 hp hwe
            have ha_wf : WFVal a := wf_mem1 hp hwe
            have hf_ty : TT.HasType E Δ Γ f ft :=
              ih.infer (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans hm4 hm3lt)))) hws hf_wf hibody
            have hft_wf : WFVal ft := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hf_wf) hibody
            rcases evalN_ensure_pi_sound hp ih (Nat.le_of_lt (Nat.lt_trans hm5 (Nat.lt_trans hm4 hm3lt))) hws hft_wf hpbody
              with ⟨dom, cod, rfl, hft_eq⟩
            have hdom_wf : WFVal dom := wf_mem0 hp (hp.wf_eval hp.l_ensure_pi (by simp) (wf_args2 hws hft_wf) hpbody)
            rcases matchClauseN_con_hit rfl hmpi with ⟨m8, hm8, hlet⟩
            rcases evalN_letE_inv hlet with ⟨m9, hm9, argTy, hargTy, hseq⟩
            rcases evalN_global_inv hargTy with ⟨m10, hm10, ivs2, id2, hivs2, hilook2, _, hibody2⟩
            rw [hp.l_infer] at hilook2; injection hilook2 with hid2'; subst hid2'
            rcases evalListN_2_inv hivs2 with ⟨_, _, _, _, is2, ia2, rfl, his2, hia2⟩
            cases evalN_var_eq his2 rfl; cases evalN_var_eq hia2 rfl
            have ha_ty : TT.HasType E Δ Γ a argTy :=
              ih.infer (Nat.lt_trans hm10 (Nat.lt_trans hm9 (Nat.lt_trans hm8 (Nat.lt_trans hm4 hm3lt)))) hws ha_wf hibody2
            have hargTy_wf : WFVal argTy := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws ha_wf) hibody2
            rcases evalN_global_inv hseq with ⟨m11, hm11, sqvs, sqd, hsqvs, hsqlook, _, hsqbody⟩
            rw [hp.l_seq] at hsqlook; injection hsqlook with hsqd'; subst hsqd'
            rcases evalListN_2_inv hsqvs with ⟨m12, _, hm12, _, sq1, sq2, rfl, hsq1, hsq2⟩
            have hT_eq := evalN_seq_inv hsqbody; subst hT_eq
            rcases evalN_global_inv hsq1 with ⟨m13, hm13, edvs, edd, hedvs, hedlook, _, hedbody⟩
            rw [hp.l_ensure_defeq] at hedlook; injection hedlook with hedd'; subst hedd'
            rcases evalListN_3_inv hedvs with ⟨_, _, _, _, _, _, ed1, ed2, ed3, rfl, hed1, hed2, hed3⟩
            cases evalN_var_eq hed1 rfl; cases evalN_var_eq hed2 rfl; cases evalN_var_eq hed3 rfl
            have hdom_eq : TT.DefEq E Δ Γ dom argTy :=
              evalN_ensure_defeq_sound hp ih
                (Nat.le_of_lt (Nat.lt_trans hm13 (Nat.lt_trans hm12 (Nat.lt_trans hm11
                  (Nat.lt_trans hm9 (Nat.lt_trans hm8 (Nat.lt_trans hm4 hm3lt))))))) hws hdom_wf hargTy_wf hedbody
            rcases evalN_global_inv hsq2 with ⟨_, _, instvs, instd, hinstvs, hinstlook, _, hinstbody⟩
            rw [hp.l_instantiate] at hinstlook; injection hinstlook with hinstd'; subst hinstd'
            rcases evalListN_2_inv hinstvs with ⟨_, _, _, _, in1, in2, rfl, hin1, hin2⟩
            cases evalN_var_eq hin1 rfl; cases evalN_var_eq hin2 rfl
            exact TT.t_app hf_ty hft_eq ha_ty hdom_eq (evalN_to_eval hinstbody)
          | conMiss _ _ _ _ _ _ _ _ _ hme6 =>
            cases hme6 with
            | conHit m2 _ _ _ _ _ _ lvargs _ leq llen hlam => -- Lam d b (T-LAM)
              rcases vargs_2 llen with ⟨d, b, rfl⟩; subst leq
              rcases evalN_global_inv hlam with ⟨m3, hm3, lvs, ld, hlvs, hllook, _, hlbody⟩
              rw [hp.l_infer_lam] at hllook; injection hllook with hld'; subst hld'
              rcases evalListN_3_inv hlvs with ⟨_, _, _, _, _, _, l1, l2, l3, rfl, hl1, hl2, hl3⟩
              cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl; cases evalN_var_eq hl3 rfl
              unfold fn_infer_lam at hlbody; dsimp only at hlbody
              have hm3lt : m3 < n :=
                Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans (Nat.lt_succ_self _) hm1lt))))))
              rcases evalN_letE_inv hlbody with ⟨m4, hm4, u, hu, hlet2⟩
              rcases evalN_global_inv hu with ⟨m5, hm5, esvs, esd, hesvs, heslook, _, hesbody⟩
              rw [hp.l_ensure_sort] at heslook; injection heslook with hesd'; subst hesd'
              rcases evalListN_2_inv hesvs with ⟨_, m6, _, hm6, es1, dt, rfl, hes1, hdt⟩
              cases evalN_var_eq hes1 rfl
              rcases evalN_global_inv hdt with ⟨m7, hm7, ivs, id0, hivs, hilook, _, hibody⟩
              rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
              rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, id1, rfl, his0, hid1⟩
              cases evalN_var_eq his0 rfl; cases evalN_var_eq hid1 rfl
              have hd_wf : WFVal d := wf_mem0 hp hwe
              have hb_wf : WFVal b := wf_mem1 hp hwe
              have hd_ty : TT.HasType E Δ Γ d dt :=
                ih.infer (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans hm4 hm3lt)))) hws hd_wf hibody
              have hdt_wf : WFVal dt := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hd_wf) hibody
              have hdt_eq : TT.DefEq E Δ Γ dt (Val.con "Sort" [u]) :=
                evalN_ensure_sort_sound hp ih (Nat.le_of_lt (Nat.lt_trans hm5 (Nat.lt_trans hm4 hm3lt))) hws hdt_wf hesbody
              rcases evalN_letE_inv hlet2 with ⟨m8, hm8, kv, hkv, hlet3⟩
              rcases evalN_global_inv hkv with ⟨_, _, dvs, dd, hdvs, hdlook, _, hdbody⟩
              rw [hp.l_scope_depth] at hdlook; injection hdlook with hdd'; subst hdd'
              rcases evalListN_1_inv hdvs with ⟨_, _, ds, rfl, hds⟩; cases evalN_var_eq hds rfl
              have hkv_eq := evalN_scope_depth_inv hdbody; subst hkv_eq
              rcases evalN_letE_inv hlet3 with ⟨m9, hm9, inner, hinner, hlet4⟩
              rcases evalN_global_inv hinner with ⟨_, _, pvs, pd, hpvs, hplook, _, hpbody⟩
              rw [hp.l_scope_push] at hplook; injection hplook with hpd'; subst hpd'
              rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
              cases evalN_var_eq hp1 rfl
              rcases evalN_con_inv hp2 with ⟨_, _, ldv, hldv, hldr⟩
              rcases evalListN_1_inv hldv with ⟨_, _, ld1, rfl, hld1⟩; cases evalN_var_eq hld1 rfl
              injection hldr with hldr'; subst hldr'
              have hinner_eq := evalN_scope_push_inv hpbody; subst hinner_eq
              rcases evalN_letE_inv hlet4 with ⟨m10, hm10, bodyTy, hbodyTy, hpi_con⟩
              rcases evalN_global_inv hbodyTy with ⟨m11, hm11, bvs, bd, hbvs, hblook, _, hbbody⟩
              rw [hp.l_infer] at hblook; injection hblook with hbd'; subst hbd'
              rcases evalListN_2_inv hbvs with ⟨_, _, _, _, bs0, ob, rfl, hbs0, hob⟩
              cases evalN_var_eq hbs0 rfl
              rcases evalN_global_inv hob with ⟨_, _, ovs, od, hovs, holook, _, hobody⟩
              rw [hp.l_open_body] at holook; injection holook with hod'; subst hod'
              rcases evalListN_2_inv hovs with ⟨_, _, _, _, o1, o2, rfl, ho1, ho2⟩
              cases evalN_var_eq ho1 rfl; cases evalN_var_eq ho2 rfl
              have hinner_wf : WFVal (mkScope E Δ (Γ.push (Val.con "LocalDecl" [d]))) :=
                wf_scope_push hp hws (wf_con1 hp (by decide) (by decide) hd_wf)
              have hob_wf : WFVal ob := hp.wf_eval hp.l_open_body (by simp) (wf_args2 hb_wf (hp.wf_int _)) hobody
              have hbt_ty : TT.HasType E Δ (Γ.push (Val.con "LocalDecl" [d])) ob bodyTy :=
                ih.infer (Nat.lt_trans hm11 (Nat.lt_trans hm10 (Nat.lt_trans hm9
                  (Nat.lt_trans hm8 (Nat.lt_trans hm4 hm3lt))))) hinner_wf hob_wf hbbody
              rcases evalN_con_inv hpi_con with ⟨_, _, pivs, hpivs, hpir⟩
              rcases evalListN_2_inv hpivs with ⟨_, _, _, _, pi1, absBT, rfl, hpi1, habsBT⟩
              cases evalN_var_eq hpi1 rfl
              rcases evalN_global_inv habsBT with ⟨_, _, abvs, abd, habvs, hablook, _, habbody⟩
              rw [hp.l_abstract] at hablook; injection hablook with habd'; subst habd'
              rcases evalListN_2_inv habvs with ⟨_, _, _, _, ab1, ab2, rfl, hab1, hab2⟩
              cases evalN_var_eq hab1 rfl; cases evalN_var_eq hab2 rfl
              injection hpir with hpir'; subst hpir'
              exact TT.t_lam hd_ty hdt_eq (evalN_to_eval hobody) hbt_ty (evalN_to_eval habbody)
            | conMiss _ _ _ _ _ _ _ _ _ hme7 =>
              cases hme7 with
              | conHit m2 _ _ _ _ _ _ pvargs _ peq plen hpi => -- Pi d b (T-PI)
                rcases vargs_2 plen with ⟨d, b, rfl⟩; subst peq
                rcases evalN_global_inv hpi with ⟨m3, hm3, pvs, pd, hpvs, hplook, _, hpbody⟩
                rw [hp.l_infer_pi] at hplook; injection hplook with hpd'; subst hpd'
                rcases evalListN_3_inv hpvs with ⟨_, _, _, _, _, _, p1, p2, p3, rfl, hp1, hp2, hp3⟩
                cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl; cases evalN_var_eq hp3 rfl
                unfold fn_infer_pi at hpbody; dsimp only at hpbody
                have hm3lt : m3 < n :=
                  Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                        (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _) hm1lt)))))))
                rcases evalN_letE_inv hpbody with ⟨m4, hm4, u, hu, hlet2⟩
                rcases evalN_global_inv hu with ⟨m5, hm5, esvs, esd, hesvs, heslook, _, hesbody⟩
                rw [hp.l_ensure_sort] at heslook; injection heslook with hesd'; subst hesd'
                rcases evalListN_2_inv hesvs with ⟨_, m6, _, hm6, es1, dt, rfl, hes1, hdt⟩
                cases evalN_var_eq hes1 rfl
                rcases evalN_global_inv hdt with ⟨m7, hm7, ivs, id0, hivs, hilook, _, hibody⟩
                rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
                rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, id1, rfl, his0, hid1⟩
                cases evalN_var_eq his0 rfl; cases evalN_var_eq hid1 rfl
                have hd_wf : WFVal d := wf_mem0 hp hwe
                have hb_wf : WFVal b := wf_mem1 hp hwe
                have hd_ty : TT.HasType E Δ Γ d dt :=
                  ih.infer (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans hm4 hm3lt)))) hws hd_wf hibody
                have hdt_wf : WFVal dt := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hd_wf) hibody
                have hdt_eq : TT.DefEq E Δ Γ dt (Val.con "Sort" [u]) :=
                  evalN_ensure_sort_sound hp ih (Nat.le_of_lt (Nat.lt_trans hm5 (Nat.lt_trans hm4 hm3lt))) hws hdt_wf hesbody
                rcases evalN_letE_inv hlet2 with ⟨m8, hm8, kv, hkv, hlet3⟩
                rcases evalN_global_inv hkv with ⟨_, _, dvs, dd, hdvs, hdlook, _, hdbody⟩
                rw [hp.l_scope_depth] at hdlook; injection hdlook with hdd'; subst hdd'
                rcases evalListN_1_inv hdvs with ⟨_, _, ds, rfl, hds⟩; cases evalN_var_eq hds rfl
                have hkv_eq := evalN_scope_depth_inv hdbody; subst hkv_eq
                rcases evalN_letE_inv hlet3 with ⟨m9, hm9, inner, hinner, hlet4⟩
                rcases evalN_global_inv hinner with ⟨_, _, p2vs, p2d, hp2vs, hp2look, _, hp2body⟩
                rw [hp.l_scope_push] at hp2look; injection hp2look with hp2d'; subst hp2d'
                rcases evalListN_2_inv hp2vs with ⟨_, _, _, _, p2_1, p2_2, rfl, hp2_1, hp2_2⟩
                cases evalN_var_eq hp2_1 rfl
                rcases evalN_con_inv hp2_2 with ⟨_, _, ldv, hldv, hldr⟩
                rcases evalListN_1_inv hldv with ⟨_, _, ld1, rfl, hld1⟩; cases evalN_var_eq hld1 rfl
                injection hldr with hldr'; subst hldr'
                have hinner_eq := evalN_scope_push_inv hp2body; subst hinner_eq
                rcases evalN_letE_inv hlet4 with ⟨m10, hm10, v, hv, hsort_con⟩
                rcases evalN_global_inv hv with ⟨m11, hm11, es2vs, es2d, hes2vs, hes2look, _, hes2body⟩
                rw [hp.l_ensure_sort] at hes2look; injection hes2look with hes2d'; subst hes2d'
                rcases evalListN_2_inv hes2vs with ⟨_, m12, _, hm12, es2_1, bt, rfl, hes2_1, hbt⟩
                cases evalN_var_eq hes2_1 rfl
                rcases evalN_global_inv hbt with ⟨m13, hm13, bvs, bd, hbvs, hblook, _, hbbody⟩
                rw [hp.l_infer] at hblook; injection hblook with hbd'; subst hbd'
                rcases evalListN_2_inv hbvs with ⟨_, _, _, _, bs0, ob, rfl, hbs0, hob⟩
                cases evalN_var_eq hbs0 rfl
                rcases evalN_global_inv hob with ⟨_, _, ovs, od, hovs, holook, _, hobody⟩
                rw [hp.l_open_body] at holook; injection holook with hod'; subst hod'
                rcases evalListN_2_inv hovs with ⟨_, _, _, _, o1, o2, rfl, ho1, ho2⟩
                cases evalN_var_eq ho1 rfl; cases evalN_var_eq ho2 rfl
                have hm11lt : m11 < n :=
                  Nat.lt_trans hm11 (Nat.lt_trans hm10 (Nat.lt_trans hm9 (Nat.lt_trans hm8 (Nat.lt_trans hm4 hm3lt))))
                have hinner_wf : WFVal (mkScope E Δ (Γ.push (Val.con "LocalDecl" [d]))) :=
                  wf_scope_push hp hws (wf_con1 hp (by decide) (by decide) hd_wf)
                have hob_wf : WFVal ob := hp.wf_eval hp.l_open_body (by simp) (wf_args2 hb_wf (hp.wf_int _)) hobody
                have hbt_ty : TT.HasType E Δ (Γ.push (Val.con "LocalDecl" [d])) ob bt :=
                  ih.infer (Nat.lt_trans hm13 (Nat.lt_trans hm12 hm11lt)) hinner_wf hob_wf hbbody
                have hbt_wf : WFVal bt := hp.wf_eval hp.l_infer (by simp) (wf_args2 hinner_wf hob_wf) hbbody
                have hbt_eq : TT.DefEq E Δ (Γ.push (Val.con "LocalDecl" [d])) bt (Val.con "Sort" [v]) :=
                  evalN_ensure_sort_sound hp ih (Nat.le_of_lt hm11lt) hinner_wf hbt_wf hes2body
                rcases evalN_con_inv hsort_con with ⟨_, _, s1vs, hs1vs, hs1r⟩
                rcases evalListN_1_inv hs1vs with ⟨_, _, imx, rfl, himx⟩
                rcases evalN_con_inv himx with ⟨_, _, imvs, himvs, himr⟩
                rcases evalListN_2_inv himvs with ⟨_, _, _, _, im1, im2, rfl, him1, him2⟩
                cases evalN_var_eq him1 rfl; cases evalN_var_eq him2 rfl
                injection himr with himr'; subst himr'
                injection hs1r with hs1r'; subst hs1r'
                exact TT.t_pi hd_ty hdt_eq (evalN_to_eval hobody) hbt_ty hbt_eq
              | conMiss _ _ _ _ _ _ _ _ _ hme8 =>
                cases hme8 with
                | conHit m2 _ _ _ _ _ _ ltvargs _ lteq ltlen hlet_e => -- Let t v b (T-LET)
                  rcases vargs_3 ltlen with ⟨t, v, b, rfl⟩; subst lteq
                  rcases evalN_global_inv hlet_e with ⟨m3, hm3, lvs, ld, hlvs, hllook, _, hlbody⟩
                  rw [hp.l_infer_let] at hllook; injection hllook with hld'; subst hld'
                  rcases evalListN_4_inv hlvs with ⟨_, _, _, _, _, _, _, _, l1, l2, l3, l4, rfl, hl1, hl2, hl3, hl4⟩
                  cases evalN_var_eq hl1 rfl; cases evalN_var_eq hl2 rfl
                  cases evalN_var_eq hl3 rfl; cases evalN_var_eq hl4 rfl
                  unfold fn_infer_let at hlbody; dsimp only at hlbody
                  have hm3lt : m3 < n :=
                    Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                        (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                          (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                            (Nat.lt_trans (Nat.lt_succ_self _) hm1lt))))))))
                  rcases evalN_letE_inv hlbody with ⟨m4, hm4, u, hu, hlet2⟩
                  rcases evalN_global_inv hu with ⟨m5, hm5, esvs, esd, hesvs, heslook, _, hesbody⟩
                  rw [hp.l_ensure_sort] at heslook; injection heslook with hesd'; subst hesd'
                  rcases evalListN_2_inv hesvs with ⟨_, m6, _, hm6, es1, tt, rfl, hes1, htt⟩
                  cases evalN_var_eq hes1 rfl
                  rcases evalN_global_inv htt with ⟨m7, hm7, ivs, id0, hivs, hilook, _, hibody⟩
                  rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
                  rcases evalListN_2_inv hivs with ⟨_, _, _, _, is0, it0, rfl, his0, hit0⟩
                  cases evalN_var_eq his0 rfl; cases evalN_var_eq hit0 rfl
                  have ht_wf : WFVal t := wf_mem0 hp hwe
                  have hv_wf : WFVal v := wf_mem1 hp hwe
                  have hb_wf : WFVal b := wf_mem2 hp hwe
                  have ht_ty : TT.HasType E Δ Γ t tt :=
                    ih.infer (Nat.lt_trans hm7 (Nat.lt_trans hm6 (Nat.lt_trans hm5 (Nat.lt_trans hm4 hm3lt)))) hws ht_wf hibody
                  have htt_wf : WFVal tt := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws ht_wf) hibody
                  have htt_eq : TT.DefEq E Δ Γ tt (Val.con "Sort" [u]) :=
                    evalN_ensure_sort_sound hp ih (Nat.le_of_lt (Nat.lt_trans hm5 (Nat.lt_trans hm4 hm3lt))) hws htt_wf hesbody
                  rcases evalN_letE_inv hlet2 with ⟨m8, hm8, valTy, hvalTy, hlet3⟩
                  rcases evalN_global_inv hvalTy with ⟨m9, hm9, vvs, vd, hvvs, hvlook, _, hvbody⟩
                  rw [hp.l_infer] at hvlook; injection hvlook with hvd'; subst hvd'
                  rcases evalListN_2_inv hvvs with ⟨_, _, _, _, vs0, vv0, rfl, hvs0, hvv0⟩
                  cases evalN_var_eq hvs0 rfl; cases evalN_var_eq hvv0 rfl
                  have hv_ty : TT.HasType E Δ Γ v valTy :=
                    ih.infer (Nat.lt_trans hm9 (Nat.lt_trans hm8 (Nat.lt_trans hm4 hm3lt))) hws hv_wf hvbody
                  have hvalTy_wf : WFVal valTy := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hv_wf) hvbody
                  rcases evalN_letE_inv hlet3 with ⟨m10, hm10, _, hok, hlet4⟩
                  rcases evalN_global_inv hok with ⟨m11, hm11, edvs, edd, hedvs, hedlook, _, hedbody⟩
                  rw [hp.l_ensure_defeq] at hedlook; injection hedlook with hedd'; subst hedd'
                  rcases evalListN_3_inv hedvs with ⟨_, _, _, _, _, _, ed1, ed2, ed3, rfl, hed1, hed2, hed3⟩
                  cases evalN_var_eq hed1 rfl; cases evalN_var_eq hed2 rfl; cases evalN_var_eq hed3 rfl
                  have htv_eq : TT.DefEq E Δ Γ t valTy :=
                    evalN_ensure_defeq_sound hp ih
                      (Nat.le_of_lt (Nat.lt_trans hm11 (Nat.lt_trans hm10 (Nat.lt_trans hm8 (Nat.lt_trans hm4 hm3lt)))))
                      hws ht_wf hvalTy_wf hedbody
                  rcases evalN_letE_inv hlet4 with ⟨m12, hm12, kv, hkv, hlet5⟩
                  rcases evalN_global_inv hkv with ⟨_, _, dvs, dd, hdvs, hdlook, _, hdbody⟩
                  rw [hp.l_scope_depth] at hdlook; injection hdlook with hdd'; subst hdd'
                  rcases evalListN_1_inv hdvs with ⟨_, _, ds, rfl, hds⟩; cases evalN_var_eq hds rfl
                  have hkv_eq := evalN_scope_depth_inv hdbody; subst hkv_eq
                  rcases evalN_letE_inv hlet5 with ⟨m13, hm13, inner, hinner, hlet6⟩
                  rcases evalN_global_inv hinner with ⟨_, _, pvs, pd, hpvs, hplook, _, hpbody⟩
                  rw [hp.l_scope_push] at hplook; injection hplook with hpd'; subst hpd'
                  rcases evalListN_2_inv hpvs with ⟨_, _, _, _, p1, p2, rfl, hp1, hp2⟩
                  cases evalN_var_eq hp1 rfl
                  rcases evalN_con_inv hp2 with ⟨_, _, ldv, hldv, hldr⟩
                  rcases evalListN_2_inv hldv with ⟨_, _, _, _, ld1, ld2, rfl, hld1, hld2⟩
                  cases evalN_var_eq hld1 rfl; cases evalN_var_eq hld2 rfl
                  injection hldr with hldr'; subst hldr'
                  have hinner_eq := evalN_scope_push_inv hpbody; subst hinner_eq
                  rcases evalN_letE_inv hlet6 with ⟨m14, hm14, bodyTy, hbodyTy, hinst⟩
                  rcases evalN_global_inv hbodyTy with ⟨m15, hm15, bvs, bd, hbvs, hblook, _, hbbody⟩
                  rw [hp.l_infer] at hblook; injection hblook with hbd'; subst hbd'
                  rcases evalListN_2_inv hbvs with ⟨_, _, _, _, bs0, ob, rfl, hbs0, hob⟩
                  cases evalN_var_eq hbs0 rfl
                  rcases evalN_global_inv hob with ⟨_, _, ovs, od, hovs, holook, _, hobody⟩
                  rw [hp.l_open_body] at holook; injection holook with hod'; subst hod'
                  rcases evalListN_2_inv hovs with ⟨_, _, _, _, o1, o2, rfl, ho1, ho2⟩
                  cases evalN_var_eq ho1 rfl; cases evalN_var_eq ho2 rfl
                  have hinner_wf : WFVal (mkScope E Δ (Γ.push (Val.con "LocalDef" [t, v]))) :=
                    wf_scope_push hp hws (wf_con2 hp (by decide) (by decide) ht_wf hv_wf)
                  have hob_wf : WFVal ob := hp.wf_eval hp.l_open_body (by simp) (wf_args2 hb_wf (hp.wf_int _)) hobody
                  have hbt_ty : TT.HasType E Δ (Γ.push (Val.con "LocalDef" [t, v])) ob bodyTy :=
                    ih.infer (Nat.lt_trans hm15 (Nat.lt_trans hm14 (Nat.lt_trans hm13
                      (Nat.lt_trans hm12 (Nat.lt_trans hm10 (Nat.lt_trans hm8 (Nat.lt_trans hm4 hm3lt))))))) hinner_wf hob_wf hbbody
                  rcases evalN_global_inv hinst with ⟨_, _, invs, ind0, hinvs, hinlook, _, hinbody⟩
                  rw [hp.l_instantiate] at hinlook; injection hinlook with hind0'; subst hind0'
                  rcases evalListN_2_inv hinvs with ⟨_, _, _, _, absBT, in2, rfl, habsBT, hin2⟩
                  cases evalN_var_eq hin2 rfl
                  rcases evalN_global_inv habsBT with ⟨_, _, abvs, abd, habvs, hablook, _, habbody⟩
                  rw [hp.l_abstract] at hablook; injection hablook with habd'; subst habd'
                  rcases evalListN_2_inv habvs with ⟨_, _, _, _, ab1, ab2, rfl, hab1, hab2⟩
                  cases evalN_var_eq hab1 rfl; cases evalN_var_eq hab2 rfl
                  exact TT.t_let ht_ty htt_eq hv_ty htv_eq (evalN_to_eval hobody) hbt_ty
                    (evalN_to_eval habbody) (evalN_to_eval hinbody)
                | conMiss _ _ _ _ _ _ _ _ _ hme9 =>
                  cases hme9 with
                  | conHit _ _ _ _ _ _ _ nvargs _ neq nlen hnat => -- NatLit n (T-NATLIT)
                    rcases vargs_1 nlen with ⟨nv, rfl⟩; subst neq
                    rcases evalN_matchE_inv hnat with ⟨_, _, vns, hvns, hmns⟩
                    rcases evalN_global_inv hvns with ⟨_, _, nsvs, nsd, hnsvs, hnslook, hnslen, hnsbody⟩
                    rcases evalListN_1_inv hnsvs with ⟨_, _, ns1, rfl, hns1⟩
                    rcases evalN_global_inv hns1 with ⟨_, _, evs, ed, hevs, helook, _, hebody⟩
                    rw [hp.l_scope_env] at helook; injection helook with hed'; subst hed'
                    rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩; cases evalN_var_eq he1 rfl
                    cases evalN_scope_env_inv hebody
                    cases hmns with
                    | conHit _ _ _ _ _ _ _ bvargs _ beq blen hnt =>
                      rw [vargs_0 blen] at beq; subst beq
                      rcases evalN_global_inv hnt with ⟨_, _, ntvs, ntd, hntvs, hntlook, hntlen, hntbody⟩
                      rw [evalListN_nil_inv hntvs] at hntlen hntbody
                      exact hp.natShapeSound hnslook hnslen (evalN_to_eval hnsbody) hntlook hntlen
                        (by simpa using evalN_to_eval hntbody)
                    | conMiss _ _ _ _ _ _ _ _ _ hmns2 =>
                      cases hmns2 with
                      | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
                      | conMiss _ _ _ _ _ _ _ _ _ hmns3 => exact absurd hmns3 matchClauseN_nil_false
                  | conMiss _ _ _ _ _ _ _ _ _ hme10 =>
                    cases hme10 with
                    | conHit _ _ _ _ _ _ _ svargs _ seq slen hstr => -- StrLit cs (T-STRLIT)
                      rcases vargs_1 slen with ⟨cs, rfl⟩; subst seq
                      rcases evalN_matchE_inv hstr with ⟨_, _, vss, hvss, hmss⟩
                      rcases evalN_global_inv hvss with ⟨_, _, ssvs, ssd, hssvs, hsslook, hsslen, hssbody⟩
                      rcases evalListN_1_inv hssvs with ⟨_, _, ss1, rfl, hss1⟩
                      rcases evalN_global_inv hss1 with ⟨_, _, evs, ed, hevs, helook, _, hebody⟩
                      rw [hp.l_scope_env] at helook; injection helook with hed'; subst hed'
                      rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩; cases evalN_var_eq he1 rfl
                      cases evalN_scope_env_inv hebody
                      cases hmss with
                      | conHit _ _ _ _ _ _ _ bvargs _ beq blen hst_con =>
                        rw [vargs_0 blen] at beq; subst beq
                        -- Evaluate (Const (Str (Anon) "String") (Nil))
                        rcases evalN_con_inv hst_con with ⟨_, _, c1vs, hc1vs, hc1r⟩
                        rcases evalListN_2_inv hc1vs with ⟨_, _, _, _, nmv, nilv, rfl, hnmv, hnilv⟩
                        rcases evalN_con_inv hnilv with ⟨_, _, n0vs, hn0vs, hn0r⟩
                        rw [evalListN_nil_inv hn0vs] at hn0r; injection hn0r with hn0r'; subst hn0r'
                        rcases evalN_con_inv hnmv with ⟨_, _, strvs, hstrvs, hstrr⟩
                        rcases evalListN_2_inv hstrvs with ⟨_, _, _, _, anv, csv, rfl, hanv, hcsv⟩
                        rcases evalN_con_inv hanv with ⟨_, _, a0vs, ha0vs, ha0r⟩
                        rw [evalListN_nil_inv ha0vs] at ha0r; injection ha0r with ha0r'; subst ha0r'
                        -- Unpack "String" = [83, 116, 114, 105, 110, 103]
                        rcases evalN_con_inv hcsv with ⟨_, _, k1, hk1, hr1⟩
                        rcases evalListN_2_inv hk1 with ⟨_, _, _, _, x1, y1, rfl, hx1, hy1⟩
                        have hx1' := evalN_int_inv hx1; injection hx1' with hx1''; subst hx1''
                        rcases evalN_con_inv hy1 with ⟨_, _, k2, hk2, hr2⟩
                        rcases evalListN_2_inv hk2 with ⟨_, _, _, _, x2, y2, rfl, hx2, hy2⟩
                        have hx2' := evalN_int_inv hx2; injection hx2' with hx2''; subst hx2''
                        rcases evalN_con_inv hy2 with ⟨_, _, k3, hk3, hr3⟩
                        rcases evalListN_2_inv hk3 with ⟨_, _, _, _, x3, y3, rfl, hx3, hy3⟩
                        have hx3' := evalN_int_inv hx3; injection hx3' with hx3''; subst hx3''
                        rcases evalN_con_inv hy3 with ⟨_, _, k4, hk4, hr4⟩
                        rcases evalListN_2_inv hk4 with ⟨_, _, _, _, x4, y4, rfl, hx4, hy4⟩
                        have hx4' := evalN_int_inv hx4; injection hx4' with hx4''; subst hx4''
                        rcases evalN_con_inv hy4 with ⟨_, _, k5, hk5, hr5⟩
                        rcases evalListN_2_inv hk5 with ⟨_, _, _, _, x5, y5, rfl, hx5, hy5⟩
                        have hx5' := evalN_int_inv hx5; injection hx5' with hx5''; subst hx5''
                        rcases evalN_con_inv hy5 with ⟨_, _, k6, hk6, hr6⟩
                        rcases evalListN_2_inv hk6 with ⟨_, _, _, _, x6, y6, rfl, hx6, hy6⟩
                        have hx6' := evalN_int_inv hx6; injection hx6' with hx6''; subst hx6''
                        rcases evalN_con_inv hy6 with ⟨_, _, k7, hk7, hr7⟩
                        rw [evalListN_nil_inv hk7] at hr7; injection hr7 with hr7'; subst hr7'
                        injection hr6 with hr6'; subst hr6'; injection hr5 with hr5'; subst hr5'
                        injection hr4 with hr4'; subst hr4'; injection hr3 with hr3'; subst hr3'
                        injection hr2 with hr2'; subst hr2'; injection hr1 with hr1'; subst hr1'
                        injection hstrr with hstrr'; subst hstrr'
                        injection hc1r with hc1r'; subst hc1r'
                        exact hp.strShapeSound hsslook hsslen (evalN_to_eval hssbody)
                      | conMiss _ _ _ _ _ _ _ _ _ hmss2 =>
                        cases hmss2 with
                        | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
                        | conMiss _ _ _ _ _ _ _ _ _ hmss3 => exact absurd hmss3 matchClauseN_nil_false
                    | conMiss _ _ _ _ _ _ _ _ _ hme11 =>
                      cases hme11 with
                      | conHit _ _ _ _ _ _ _ bavargs _ baeq balen hba => -- ByteArrayLit bs (T-BYTEARRAYLIT)
                        rcases vargs_1 balen with ⟨bs, rfl⟩; subst baeq
                        rcases evalN_matchE_inv hba with ⟨_, _, vbs, hvbs, hmbs⟩
                        rcases evalN_global_inv hvbs with ⟨_, _, bsvs, bsd, hbsvs, hbslook, hbslen, hbsbody⟩
                        rcases evalListN_1_inv hbsvs with ⟨_, _, bs1, rfl, hbs1⟩
                        rcases evalN_global_inv hbs1 with ⟨_, _, evs, ed, hevs, helook, _, hebody⟩
                        rw [hp.l_scope_env] at helook; injection helook with hed'; subst hed'
                        rcases evalListN_1_inv hevs with ⟨_, _, e1, rfl, he1⟩; cases evalN_var_eq he1 rfl
                        cases evalN_scope_env_inv hebody
                        cases hmbs with
                        | conHit _ _ _ _ _ _ _ bvargs _ beq blen hbt =>
                          rw [vargs_0 blen] at beq; subst beq
                          rcases evalN_global_inv hbt with ⟨_, _, btvs, btd, hbtvs, hbtlook, hbtlen, hbtbody⟩
                          rw [evalListN_nil_inv hbtvs] at hbtlen hbtbody
                          exact hp.byteArrayShapeSound hbslook hbslen (evalN_to_eval hbsbody) hbtlook hbtlen
                            (by simpa using evalN_to_eval hbtbody)
                        | conMiss _ _ _ _ _ _ _ _ _ hmbs2 =>
                          cases hmbs2 with
                          | conHit _ _ _ _ _ _ _ _ _ _ _ hab => exact absurd hab evalN_abort_val_false
                          | conMiss _ _ _ _ _ _ _ _ _ hmbs3 => exact absurd hmbs3 matchClauseN_nil_false
                      | conMiss _ _ _ _ _ _ _ _ _ hme12 =>
                        cases hme12 with
                        | conHit m2 _ _ _ _ _ _ pvargs _ peq plen hproj => -- Proj sn i x (T-PROJ)
                          rcases vargs_3 plen with ⟨sn, i, x, rfl⟩; subst peq
                          rcases evalN_global_inv hproj with ⟨m3, hm3, pvs, pd, hpvs, hplook, _, hpbody⟩
                          rw [hp.l_infer_proj] at hplook; injection hplook with hpd'; subst hpd'
                          rcases evalListN_4_inv hpvs with ⟨_, _, _, _, _, _, _, _, p1, p2, p3, p4, rfl, hp1, hp2, hp3, hp4⟩
                          cases evalN_var_eq hp1 rfl; cases evalN_var_eq hp2 rfl
                          cases evalN_var_eq hp3 rfl; cases evalN_var_eq hp4 rfl
                          have hm3le : m3 ≤ n :=
                            Nat.le_of_lt (Nat.lt_trans hm3 (Nat.lt_trans (Nat.lt_succ_self _)
                              (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                                  (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                                    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                                      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans (Nat.lt_succ_self _)
                                        (Nat.lt_trans (Nat.lt_succ_self _) hm1lt)))))))))))))
                          exact evalN_infer_proj_sound hp ih hm3le hws (wf_mem0 hp hwe) (wf_mem2 hp hwe) hpbody
                        | conMiss _ _ _ _ _ _ _ _ _ hme13 => exact absurd hme13 matchClauseN_nil_false

/-! ### 7. Simultaneous induction and top-level theorems (O-RED-1, O-CONV-1, O-INF-1) -/

/-- Main simultaneous soundness theorem across all KC derivation heights `n`. -/
theorem coreSound_all {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal) :
    ∀ n : Nat, CoreSound TT WFVal n
  | 0 =>
      { whnfCore := fun h => absurd h (Nat.not_lt_zero _)
      , whnf     := fun h => absurd h (Nat.not_lt_zero _)
      , defeq    := fun h => absurd h (Nat.not_lt_zero _)
      , infer    := fun h => absurd h (Nat.not_lt_zero _) }
  | n + 1 =>
      let ih := coreSound_all hp n
      { whnfCore := fun hm E Δ Γ e e' hws hwe h => by
          unfold fn_whnf_core at h; dsimp only at h
          rcases evalN_global_inv h with ⟨m1, hm1, gvs, gd, hgvs, hglook, _, hgbody⟩
          rw [hp.l_whnf_core_in] at hglook; injection hglook with hgd'; subst hgd'
          rcases evalListN_2_inv hgvs with ⟨_, _, _, _, st, e1, rfl, hst, he1⟩
          cases evalN_var_eq he1 rfl
          rcases evalN_global_inv hst with ⟨_, _, tvs, td, htvs, htlook, _, htbody⟩
          rw [hp.l_scope_truncate] at htlook; injection htlook with htd'; subst htd'
          rcases evalListN_2_inv htvs with ⟨_, _, _, _, ts, tk, rfl, hts, htk⟩
          cases evalN_var_eq hts rfl
          rcases evalN_global_inv htk with ⟨_, _, fvs, fd, hfvs, hflook, _, hfbody⟩
          rw [hp.l_fvar_bound] at hflook; injection hflook with hfd'; subst hfd'
          rcases evalListN_1_inv hfvs with ⟨_, _, fe, rfl, hfe⟩; cases evalN_var_eq hfe rfl
          rcases evalN_fvar_bound_inv hp hfbody with ⟨b, rfl, _⟩
          rcases evalN_scope_truncate_inv hp htbody with ⟨Γ', rfl, hpre, _⟩
          have hst_wf : WFVal (mkScope E Δ Γ') := hp.wf_eval hp.l_scope_truncate (by simp) (wf_args2 hws (hp.wf_int b)) htbody
          exact TT.weaken_defeq hpre (evalN_whnf_core_in_sound hp ih (Nat.le_of_lt (Nat.lt_of_lt_of_le hm1 (Nat.le_of_lt_succ hm))) hst_wf hwe hgbody)
      , whnf := fun hm E Δ Γ e e' hws hwe h => by
          unfold fn_whnf at h; dsimp only at h
          rcases evalN_global_inv h with ⟨m1, hm1, gvs, gd, hgvs, hglook, _, hgbody⟩
          rw [hp.l_whnf_in] at hglook; injection hglook with hgd'; subst hgd'
          rcases evalListN_2_inv hgvs with ⟨_, _, _, _, st, e1, rfl, hst, he1⟩
          cases evalN_var_eq he1 rfl
          rcases evalN_global_inv hst with ⟨_, _, tvs, td, htvs, htlook, _, htbody⟩
          rw [hp.l_scope_truncate] at htlook; injection htlook with htd'; subst htd'
          rcases evalListN_2_inv htvs with ⟨_, _, _, _, ts, tk, rfl, hts, htk⟩
          cases evalN_var_eq hts rfl
          rcases evalN_global_inv htk with ⟨_, _, fvs, fd, hfvs, hflook, _, hfbody⟩
          rw [hp.l_fvar_bound] at hflook; injection hflook with hfd'; subst hfd'
          rcases evalListN_1_inv hfvs with ⟨_, _, fe, rfl, hfe⟩; cases evalN_var_eq hfe rfl
          rcases evalN_fvar_bound_inv hp hfbody with ⟨b, rfl, _⟩
          rcases evalN_scope_truncate_inv hp htbody with ⟨Γ', rfl, hpre, _⟩
          have hst_wf : WFVal (mkScope E Δ Γ') := hp.wf_eval hp.l_scope_truncate (by simp) (wf_args2 hws (hp.wf_int b)) htbody
          exact TT.weaken_defeq hpre (evalN_whnf_in_sound hp ih (Nat.le_of_lt (Nat.lt_of_lt_of_le hm1 (Nat.le_of_lt_succ hm))) hst_wf hwe hgbody)
      , defeq := fun hm E Δ Γ a b hws hwa hwb h => by
          unfold fn_defeq at h; dsimp only at h
          rcases evalN_global_inv h with ⟨m1, hm1, gvs, gd, hgvs, hglook, _, hgbody⟩
          rw [hp.l_defeq_in] at hglook; injection hglook with hgd'; subst hgd'
          rcases evalListN_3_inv hgvs with ⟨_, _, _, _, _, _, st, a1, b1, rfl, hst, ha1, hb1⟩
          cases evalN_var_eq ha1 rfl; cases evalN_var_eq hb1 rfl
          rcases evalN_global_inv hst with ⟨_, _, tvs, td, htvs, htlook, _, htbody⟩
          rw [hp.l_scope_truncate] at htlook; injection htlook with htd'; subst htd'
          rcases evalListN_2_inv htvs with ⟨_, _, _, _, ts, tk, rfl, hts, htk⟩
          cases evalN_var_eq hts rfl
          rcases evalN_global_inv htk with ⟨_, _, mvs, md, hmvs, hmlook, _, hmbody⟩
          rw [hp.l_int_max] at hmlook; injection hmlook with hmd'; subst hmd'
          rcases evalListN_2_inv hmvs with ⟨_, _, _, _, ma, mb, rfl, hma, hmb⟩
          rcases evalN_global_inv hma with ⟨_, _, f1vs, f1d, hf1vs, hf1look, _, hf1body⟩
          rw [hp.l_fvar_bound] at hf1look; injection hf1look with hf1d'; subst hf1d'
          rcases evalListN_1_inv hf1vs with ⟨_, _, fa, rfl, hfa⟩; cases evalN_var_eq hfa rfl
          rcases evalN_fvar_bound_inv hp hf1body with ⟨ba, rfl, _⟩
          rcases evalN_global_inv hmb with ⟨_, _, f2vs, f2d, hf2vs, hf2look, _, hf2body⟩
          rw [hp.l_fvar_bound] at hf2look; injection hf2look with hf2d'; subst hf2d'
          rcases evalListN_1_inv hf2vs with ⟨_, _, fb, rfl, hfb⟩; cases evalN_var_eq hfb rfl
          rcases evalN_fvar_bound_inv hp hf2body with ⟨bb, rfl, _⟩
          have hmax := evalN_int_max_inv hmbody; subst hmax
          rcases evalN_scope_truncate_inv hp htbody with ⟨Γ', rfl, hpre, _⟩
          have hst_wf : WFVal (mkScope E Δ Γ') := hp.wf_eval hp.l_scope_truncate (by simp) (wf_args2 hws (hp.wf_int _)) htbody
          exact TT.weaken_defeq hpre (evalN_defeq_in_sound hp ih (Nat.le_of_lt (Nat.lt_of_lt_of_le hm1 (Nat.le_of_lt_succ hm))) hst_wf hwa hwb hgbody)
      , infer := fun hm E Δ Γ e T hws hwe h => by
          unfold fn_infer at h; dsimp only at h
          rcases evalN_global_inv h with ⟨m1, hm1, gvs, gd, hgvs, hglook, _, hgbody⟩
          rw [hp.l_infer_in] at hglook; injection hglook with hgd'; subst hgd'
          rcases evalListN_2_inv hgvs with ⟨_, _, _, _, st, e1, rfl, hst, he1⟩
          cases evalN_var_eq he1 rfl
          rcases evalN_global_inv hst with ⟨_, _, tvs, td, htvs, htlook, _, htbody⟩
          rw [hp.l_scope_truncate] at htlook; injection htlook with htd'; subst htd'
          rcases evalListN_2_inv htvs with ⟨_, _, _, _, ts, tk, rfl, hts, htk⟩
          cases evalN_var_eq hts rfl
          rcases evalN_global_inv htk with ⟨_, _, fvs, fd, hfvs, hflook, _, hfbody⟩
          rw [hp.l_fvar_bound] at hflook; injection hflook with hfd'; subst hfd'
          rcases evalListN_1_inv hfvs with ⟨_, _, fe, rfl, hfe⟩; cases evalN_var_eq hfe rfl
          rcases evalN_fvar_bound_inv hp hfbody with ⟨b, rfl, _⟩
          rcases evalN_scope_truncate_inv hp htbody with ⟨Γ', rfl, hpre, _⟩
          have hst_wf : WFVal (mkScope E Δ Γ') := hp.wf_eval hp.l_scope_truncate (by simp) (wf_args2 hws (hp.wf_int b)) htbody
          exact TT.weaken_hastype hpre (evalN_infer_in_sound hp ih (Nat.le_of_lt (Nat.lt_of_lt_of_le hm1 (Nat.le_of_lt_succ hm))) hst_wf hwe hgbody) }

/-- **O-RED-1 (`head-step`, `kernel/reduce.kc`, WFVal-parameterized):** -/
theorem O_RED_1_head_step_sound_wf {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwe : WFVal e)
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e)] fn_head_step.body (Result.val (Val.con "Some" [e']))) :
    TT.DefEq E Δ Γ e e' := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact evalN_head_step_sound hp (coreSound_all hp n) (Nat.le_refl n) hws hwe hn

/-- **O-RED-1 (`head-step`, `kernel/reduce.kc`):**
    If `head-step s e ⇓ (Some e')`, then `E; Δ; Γ ⊢ e ≡ e'`. -/
theorem O_RED_1_head_step_sound {p : Prog} {TT : TypeTheory p} (hp : CoreProg p TT (fun _ => True))
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e)] fn_head_step.body (Result.val (Val.con "Some" [e']))) :
    TT.DefEq E Δ Γ e e' :=
  O_RED_1_head_step_sound_wf hp trivial trivial h

/-- **O-RED-1 (`whnf-core`, `kernel/reduce.kc`, WFVal-parameterized):** -/
theorem O_RED_1_whnf_core_sound_wf {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwe : WFVal e)
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e)] fn_whnf_core.body (Result.val e')) :
    TT.DefEq E Δ Γ e e' := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact (coreSound_all hp (n + 1)).whnfCore (Nat.lt_succ_self n) hws hwe hn

/-- **O-RED-1 (`whnf-core`, `kernel/reduce.kc`):**
    If `whnf-core s e ⇓ e'`, then `E; Δ; Γ ⊢ e ≡ e'`. -/
theorem O_RED_1_whnf_core_sound {p : Prog} {TT : TypeTheory p} (hp : CoreProg p TT (fun _ => True))
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e)] fn_whnf_core.body (Result.val e')) :
    TT.DefEq E Δ Γ e e' :=
  O_RED_1_whnf_core_sound_wf hp trivial trivial h

/-- **O-RED-1 (`reduce-core`, `kernel/reduce.kc`, WFVal-parameterized):** -/
theorem O_RED_1_reduce_core_sound_wf {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwe : WFVal e)
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e)] fn_reduce_core.body (Result.val (Val.con "Some" [e']))) :
    TT.DefEq E Δ Γ e e' := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact evalN_reduce_core_sound hp (coreSound_all hp n) (Nat.le_refl n) hws hwe hn

/-- **O-RED-1 (`reduce-core`, `kernel/reduce.kc`):**
    If `reduce-core s e ⇓ (Some e')`, then `E; Δ; Γ ⊢ e ≡ e'`. -/
theorem O_RED_1_reduce_core_sound {p : Prog} {TT : TypeTheory p} (hp : CoreProg p TT (fun _ => True))
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e)] fn_reduce_core.body (Result.val (Val.con "Some" [e']))) :
    TT.DefEq E Δ Γ e e' :=
  O_RED_1_reduce_core_sound_wf hp trivial trivial h

/-- **O-RED-1 (`whnf`, `kernel/reduce.kc`, WFVal-parameterized):** -/
theorem O_RED_1_whnf_sound_wf {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwe : WFVal e)
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e)] fn_whnf.body (Result.val e')) :
    TT.DefEq E Δ Γ e e' := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact (coreSound_all hp (n + 1)).whnf (Nat.lt_succ_self n) hws hwe hn

/-- **O-RED-1 (`whnf`, `kernel/reduce.kc`):**
    If `whnf s e ⇓ e'`, then `E; Δ; Γ ⊢ e ≡ e'`. -/
theorem O_RED_1_whnf_sound {p : Prog} {TT : TypeTheory p} (hp : CoreProg p TT (fun _ => True))
    {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e)] fn_whnf.body (Result.val e')) :
    TT.DefEq E Δ Γ e e' :=
  O_RED_1_whnf_sound_wf hp trivial trivial h

/-- **O-CONV-1 (`defeq`, `kernel/defeq.kc`, WFVal-parameterized):** -/
theorem O_CONV_1_defeq_sound_wf {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwa : WFVal a) (hwb : WFVal b)
    (h : Eval p [("s", mkScope E Δ Γ), ("a", a), ("b", b)] fn_defeq.body
      (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact (coreSound_all hp (n + 1)).defeq (Nat.lt_succ_self n) hws hwa hwb hn

/-- **O-CONV-1 (`defeq`, `kernel/defeq.kc`):**
    If `defeq s a b ⇓ (True)`, then `E; Δ; Γ ⊢ a ≡ b`. -/
theorem O_CONV_1_defeq_sound {p : Prog} {TT : TypeTheory p} (hp : CoreProg p TT (fun _ => True))
    {E Δ : Val} {Γ : CtxData} {a b : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("a", a), ("b", b)] fn_defeq.body
      (Result.val (Val.con "True" []))) :
    TT.DefEq E Δ Γ a b :=
  O_CONV_1_defeq_sound_wf hp trivial trivial trivial h

/-- **O-CONV-1 (`ensure-sort`, `kernel/infer.kc`, WFVal-parameterized):** -/
theorem O_CONV_1_ensure_sort_sound_wf {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {ty u : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwty : WFVal ty)
    (h : Eval p [("s", mkScope E Δ Γ), ("ty", ty)] fn_ensure_sort.body (Result.val u)) :
    TT.DefEq E Δ Γ ty (Val.con "Sort" [u]) := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact evalN_ensure_sort_sound hp (coreSound_all hp n) (Nat.le_refl n) hws hwty hn

/-- **O-CONV-1 (`ensure-sort`, `kernel/infer.kc`):**
    If `ensure-sort s ty ⇓ u`, then `E; Δ; Γ ⊢ ty ≡ Sort u`. -/
theorem O_CONV_1_ensure_sort_sound {p : Prog} {TT : TypeTheory p} (hp : CoreProg p TT (fun _ => True))
    {E Δ : Val} {Γ : CtxData} {ty u : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("ty", ty)] fn_ensure_sort.body (Result.val u)) :
    TT.DefEq E Δ Γ ty (Val.con "Sort" [u]) :=
  O_CONV_1_ensure_sort_sound_wf hp trivial trivial h

/-- **O-CONV-1 (`ensure-pi`, `kernel/infer.kc`, WFVal-parameterized):** -/
theorem O_CONV_1_ensure_pi_sound_wf {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {ty r : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwty : WFVal ty)
    (h : Eval p [("s", mkScope E Δ Γ), ("ty", ty)] fn_ensure_pi.body (Result.val r)) :
    ∃ d b, r = Val.con "Pi" [d, b] ∧ TT.DefEq E Δ Γ ty (Val.con "Pi" [d, b]) := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact evalN_ensure_pi_sound hp (coreSound_all hp n) (Nat.le_refl n) hws hwty hn

/-- **O-CONV-1 (`ensure-pi`, `kernel/infer.kc`):**
    If `ensure-pi s ty ⇓ r`, then `∃ d b, r = Pi d b ∧ E; Δ; Γ ⊢ ty ≡ Pi d b`. -/
theorem O_CONV_1_ensure_pi_sound {p : Prog} {TT : TypeTheory p} (hp : CoreProg p TT (fun _ => True))
    {E Δ : Val} {Γ : CtxData} {ty r : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("ty", ty)] fn_ensure_pi.body (Result.val r)) :
    ∃ d b, r = Val.con "Pi" [d, b] ∧ TT.DefEq E Δ Γ ty (Val.con "Pi" [d, b]) :=
  O_CONV_1_ensure_pi_sound_wf hp trivial trivial h

/-- **O-CONV-1 (`ensure-defeq`, `kernel/infer.kc`, WFVal-parameterized):** -/
theorem O_CONV_1_ensure_defeq_sound_wf {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {expected actual r : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwe : WFVal expected) (hwa : WFVal actual)
    (h : Eval p [("s", mkScope E Δ Γ), ("expected", expected), ("actual", actual)]
      fn_ensure_defeq.body (Result.val r)) :
    TT.DefEq E Δ Γ expected actual := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact evalN_ensure_defeq_sound hp (coreSound_all hp n) (Nat.le_refl n) hws hwe hwa hn

/-- **O-CONV-1 (`ensure-defeq`, `kernel/infer.kc`):**
    If `ensure-defeq s expected actual ⇓ r`, then `E; Δ; Γ ⊢ expected ≡ actual`. -/
theorem O_CONV_1_ensure_defeq_sound {p : Prog} {TT : TypeTheory p} (hp : CoreProg p TT (fun _ => True))
    {E Δ : Val} {Γ : CtxData} {expected actual r : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("expected", expected), ("actual", actual)]
      fn_ensure_defeq.body (Result.val r)) :
    TT.DefEq E Δ Γ expected actual :=
  O_CONV_1_ensure_defeq_sound_wf hp trivial trivial trivial h

/-- **O-INF-1 (`infer`, `kernel/infer.kc`, WFVal-parameterized):** -/
theorem O_INF_1_infer_sound_wf {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {e T : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwe : WFVal e)
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e)] fn_infer.body (Result.val T)) :
    TT.HasType E Δ Γ e T := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact (coreSound_all hp (n + 1)).infer (Nat.lt_succ_self n) hws hwe hn

/-- **O-INF-1 (`infer`, `kernel/infer.kc`):**
    If `infer s e ⇓ T`, then `E; Δ; Γ ⊢ e : T`. -/
theorem O_INF_1_infer_sound {p : Prog} {TT : TypeTheory p} (hp : CoreProg p TT (fun _ => True))
    {E Δ : Val} {Γ : CtxData} {e T : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e)] fn_infer.body (Result.val T)) :
    TT.HasType E Δ Γ e T :=
  O_INF_1_infer_sound_wf hp trivial trivial h

/-- **O-INF-1 (`check-expr`, `kernel/infer.kc`, WFVal-parameterized):** -/
theorem O_INF_1_check_expr_sound_wf {p : Prog} {TT : TypeTheory p} {WFVal : Val → Prop} (hp : CoreProg p TT WFVal)
    {E Δ : Val} {Γ : CtxData} {e T r : Val}
    (hws : WFVal (mkScope E Δ Γ)) (hwe : WFVal e) (hwT : WFVal T)
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e), ("expected", T)]
      fn_check_expr.body (Result.val r)) :
    (∃ T', TT.HasType E Δ Γ e T' ∧ TT.DefEq E Δ Γ T' T) ∧ TT.HasType E Δ Γ e T := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  unfold fn_check_expr at hn; dsimp only at hn
  rcases evalN_global_inv hn with ⟨m1, hm1, gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hp.l_ensure_defeq] at hglook; injection hglook with hgd'; subst hgd'
  rcases evalListN_3_inv hgvs with ⟨_, _, m2, _, _, hm2, g1, g2, T', rfl, hg1, hg2, hT'⟩
  cases evalN_var_eq hg1 rfl; cases evalN_var_eq hg2 rfl
  rcases evalN_global_inv hT' with ⟨m3, hm3, ivs, id0, hivs, hilook, _, hibody⟩
  rw [hp.l_infer] at hilook; injection hilook with hid0'; subst hid0'
  rcases evalListN_2_inv hivs with ⟨_, _, _, _, i1, i2, rfl, hi1, hi2⟩
  cases evalN_var_eq hi1 rfl; cases evalN_var_eq hi2 rfl
  have hty : TT.HasType E Δ Γ e T' := (coreSound_all hp (m3 + 1)).infer (Nat.lt_succ_self m3) hws hwe hibody
  have hT'_wf : WFVal T' := hp.wf_eval hp.l_infer (by simp) (wf_args2 hws hwe) hibody
  have hde : TT.DefEq E Δ Γ T T' := evalN_ensure_defeq_sound hp (coreSound_all hp m1) (Nat.le_refl m1) hws hwT hT'_wf hgbody
  have hde' : TT.DefEq E Δ Γ T' T := TT.defeq_symm hde
  exact ⟨⟨T', hty, hde'⟩, TT.t_conv hty hde'⟩

/-- **O-INF-1 (`check-expr`, `kernel/infer.kc`):**
    If `check-expr s e T ⇓ r`, then `∃ T', E; Δ; Γ ⊢ e : T' ∧ E; Δ; Γ ⊢ T' ≡ T`
    (and hence `E; Δ; Γ ⊢ e : T` by `TT.t_conv`). -/
theorem O_INF_1_check_expr_sound {p : Prog} {TT : TypeTheory p} (hp : CoreProg p TT (fun _ => True))
    {E Δ : Val} {Γ : CtxData} {e T r : Val}
    (h : Eval p [("s", mkScope E Δ Γ), ("e", e), ("expected", T)]
      fn_check_expr.body (Result.val r)) :
    (∃ T', TT.HasType E Δ Γ e T' ∧ TT.DefEq E Δ Γ T' T) ∧ TT.HasType E Δ Γ e T :=
  O_INF_1_check_expr_sound_wf hp trivial trivial trivial h

end Lean4Lisp.Proofs.O_CORE
