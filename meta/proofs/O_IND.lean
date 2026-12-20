-- meta/proofs/O_IND.lean -- Mechanised Lean 4 proofs of obligations
-- O-IND-1, O-IND-2, O-IND-3, O-IND-4, O-IND-5, and O-IND-6 directly over the
-- auto-exported KC AST of kernel/inductive.kc, kernel/context.kc, and
-- kernel/env.kc (KCIndSlice).
--
-- Proves (sorry-free, checked against Lean4Lisp.Kernel.prog and any kernel
-- program `p : Prog` extending KCIndSlice via `IndProg p S`):
--   0. indProg_KCIndSlice:
--        Lean4Lisp.Kernel.prog satisfies `IndProg prog S` for every `S : IndSem prog`.
--   O-IND-1 (telescopes, type checks, strict positivity):
--     1. O_IND_1_open_close_sound (`push-locals`, `open-pis`, `close-binders`/`close-pis`/`close-lams`)
--     2. O_IND_1_check_types_sound (`open-params`, `open-indices`, `check-type`, `check-more-types`, `check-types`)
--     3. O_IND_1_positivity_sound (`block-occurrence`, `nested?`, `positivity`)
--   O-IND-2 (constructor checks & universe level bounds):
--     4. O_IND_2_ctor_fields_sound (`ctor-fields`: I-UNIV + I-POS)
--     5. O_IND_2_check_ctors_sound (`ctor-params`, `check-result`, `check-ctor`, `check-ctors`)
--   O-IND-3 (derived inductive flags):
--     6. O_IND_3_block_flags_sound (`block-rec?`, `block-reflexive?`)
--     7. O_IND_3_large_elim_sound (`fields-elim-ok?`, `large-elim?`: I-ELIM)
--     8. O_IND_3_k_like_sound (`k-like?`: I-K)
--   O-IND-4 (recursor generation & self-check):
--     9. O_IND_4_elim_name_sound (`claimed-elim-name`, `fresh-uparam`, `elim-name`)
--    10. O_IND_4_generate_recursors_sound (`generate-recursors`, `gen-rec`, `self-check`, `rules-typed?`: I-REC)
--   O-IND-6 (projection, structure-like, and inductive-prop invariants):
--    11. O_IND_6_projectable_sound (`projectable?`: T-PROJ)
--    12. O_IND_6_structure_like_sound (`structure-like?`: R-PROJ-1)
--    13. O_IND_6_inductive_prop_sound (`inductive-prop?`: R-PROP-1)
--    14. O_IND_6_ctor_num_fields_sound (`ctor-num-fields`)
--   O-IND-5 (staging, I-EXPORT claims, and top-level `check-inductive`):
--    15. O_IND_5_stage_sound (`stage-types`, `stage-ctors`, `stage-recs`: ENC-5)
--    16. O_IND_5_compare_claims_sound (`claimed-expr=`, `compare-types`, `compare-ctors`, `compare-recs`, `compare-claims`)
--    17. O_IND_5_check_inductive_sound (`check-block-fresh`, `check-num-params`, `check-block-closed`, `check-block`, `check-inductive`)

import KCIndSlice

namespace Lean4Lisp.Proofs.O_IND

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.IndSlice

/-! ### 1. Program lookup lemmas (by reflection on `Lean4Lisp.Kernel.prog`) -/

section Lookups
set_option maxRecDepth 4096

theorem lookup_not                   : lookupProg prog "not" = some fn_not := rfl
theorem lookup_length                : lookupProg prog "length" = some fn_length := rfl
theorem lookup_list_p                : lookupProg prog "list?" = some fn_list_p := rfl
theorem lookup_member_p              : lookupProg prog "member?" = some fn_member_p := rfl
theorem lookup_distinct_p            : lookupProg prog "distinct?" = some fn_distinct_p := rfl
theorem lookup_all_p                 : lookupProg prog "all?" = some fn_all_p := rfl
theorem lookup_nth                   : lookupProg prog "nth" = some fn_nth := rfl
theorem lookup_take                  : lookupProg prog "take" = some fn_take := rfl
theorem lookup_drop                  : lookupProg prog "drop" = some fn_drop := rfl
theorem lookup_append                : lookupProg prog "append" = some fn_append := rfl
theorem lookup_reverse               : lookupProg prog "reverse" = some fn_reverse := rfl
theorem lookup_reverse_onto          : lookupProg prog "reverse-onto" = some fn_reverse_onto := rfl
theorem lookup_position              : lookupProg prog "position" = some fn_position := rfl
theorem lookup_position_from         : lookupProg prog "position-from" = some fn_position_from := rfl
theorem lookup_zip_pairs             : lookupProg prog "zip-pairs" = some fn_zip_pairs := rfl
theorem lookup_name_p                : lookupProg prog "name?" = some fn_name_p := rfl
theorem lookup_level_equiv           : lookupProg prog "level-equiv" = some fn_level_equiv := rfl
theorem lookup_level_lt_eq           : lookupProg prog "level<=" = some fn_level_lt_eq := rfl
theorem lookup_level_instantiate     : lookupProg prog "level-instantiate" = some fn_level_instantiate := rfl
theorem lookup_app_head              : lookupProg prog "app-head" = some fn_app_head := rfl
theorem lookup_app_args              : lookupProg prog "app-args" = some fn_app_args := rfl
theorem lookup_apply_args            : lookupProg prog "apply-args" = some fn_apply_args := rfl
theorem lookup_fvar_range            : lookupProg prog "fvar-range" = some fn_fvar_range := rfl
theorem lookup_mentions_p            : lookupProg prog "mentions?" = some fn_mentions_p := rfl
theorem lookup_open_body             : lookupProg prog "open-body" = some fn_open_body := rfl
theorem lookup_abstract              : lookupProg prog "abstract" = some fn_abstract := rfl
theorem lookup_empty_context         : lookupProg prog "empty-context" = some fn_empty_context := rfl
theorem lookup_scope_env             : lookupProg prog "scope-env" = some fn_scope_env := rfl
theorem lookup_scope_ctx             : lookupProg prog "scope-ctx" = some fn_scope_ctx := rfl
theorem lookup_scope_depth           : lookupProg prog "scope-depth" = some fn_scope_depth := rfl
theorem lookup_scope_push            : lookupProg prog "scope-push" = some fn_scope_push := rfl
theorem lookup_scope_local           : lookupProg prog "scope-local" = some fn_scope_local := rfl
theorem lookup_local_type            : lookupProg prog "local-type" = some fn_local_type := rfl
theorem lookup_push_locals           : lookupProg prog "push-locals" = some fn_push_locals := rfl
theorem lookup_open_pis              : lookupProg prog "open-pis" = some fn_open_pis := rfl
theorem lookup_close_pis             : lookupProg prog "close-pis" = some fn_close_pis := rfl
theorem lookup_close_lams            : lookupProg prog "close-lams" = some fn_close_lams := rfl
theorem lookup_close_binders         : lookupProg prog "close-binders" = some fn_close_binders := rfl
theorem lookup_env_lookup            : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
theorem lookup_env_insert            : lookupProg prog "env-insert" = some fn_env_insert := rfl
theorem lookup_lookup_kind           : lookupProg prog "lookup-kind" = some fn_lookup_kind := rfl
theorem lookup_constant_name         : lookupProg prog "constant-name" = some fn_constant_name := rfl
theorem lookup_constant_kind         : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
theorem lookup_constant_uparams      : lookupProg prog "constant-uparams" = some fn_constant_uparams := rfl
theorem lookup_constant_type         : lookupProg prog "constant-type" = some fn_constant_type := rfl
theorem lookup_projectable_p         : lookupProg prog "projectable?" = some fn_projectable_p := rfl
theorem lookup_structure_like_p      : lookupProg prog "structure-like?" = some fn_structure_like_p := rfl
theorem lookup_ctor_num_fields       : lookupProg prog "ctor-num-fields" = some fn_ctor_num_fields := rfl
theorem lookup_inductive_prop_p      : lookupProg prog "inductive-prop?" = some fn_inductive_prop_p := rfl
theorem lookup_check_inductive       : lookupProg prog "check-inductive" = some fn_check_inductive := rfl
theorem lookup_check_block           : lookupProg prog "check-block" = some fn_check_block := rfl
theorem lookup_rec_name              : lookupProg prog "rec-name" = some fn_rec_name := rfl
theorem lookup_map_rec_names         : lookupProg prog "map-rec-names" = some fn_map_rec_names := rfl
theorem lookup_type_names            : lookupProg prog "type-names" = some fn_type_names := rfl
theorem lookup_ctor_names            : lookupProg prog "ctor-names" = some fn_ctor_names := rfl
theorem lookup_ctor_names_of_types   : lookupProg prog "ctor-names-of-types" = some fn_ctor_names_of_types := rfl
theorem lookup_check_block_fresh     : lookupProg prog "check-block-fresh" = some fn_check_block_fresh := rfl
theorem lookup_check_num_params      : lookupProg prog "check-num-params" = some fn_check_num_params := rfl
theorem lookup_check_block_closed    : lookupProg prog "check-block-closed" = some fn_check_block_closed := rfl
theorem lookup_check_ctors_closed    : lookupProg prog "check-ctors-closed" = some fn_check_ctors_closed := rfl
theorem lookup_check_types           : lookupProg prog "check-types" = some fn_check_types := rfl
theorem lookup_check_more_types      : lookupProg prog "check-more-types" = some fn_check_more_types := rfl
theorem lookup_check_type            : lookupProg prog "check-type" = some fn_check_type := rfl
theorem lookup_open_params           : lookupProg prog "open-params" = some fn_open_params := rfl
theorem lookup_open_indices          : lookupProg prog "open-indices" = some fn_open_indices := rfl
theorem lookup_stage_types           : lookupProg prog "stage-types" = some fn_stage_types := rfl
theorem lookup_stage_type_list       : lookupProg prog "stage-type-list" = some fn_stage_type_list := rfl
theorem lookup_stage_ctors           : lookupProg prog "stage-ctors" = some fn_stage_ctors := rfl
theorem lookup_stage_ctor_list       : lookupProg prog "stage-ctor-list" = some fn_stage_ctor_list := rfl
theorem lookup_stage_recs            : lookupProg prog "stage-recs" = some fn_stage_recs := rfl
theorem lookup_with_ctors            : lookupProg prog "with-ctors" = some fn_with_ctors := rfl
theorem lookup_block_axioms          : lookupProg prog "block-axioms" = some fn_block_axioms := rfl
theorem lookup_check_ctors           : lookupProg prog "check-ctors" = some fn_check_ctors := rfl
theorem lookup_check_type_ctors      : lookupProg prog "check-type-ctors" = some fn_check_type_ctors := rfl
theorem lookup_check_ctor_list       : lookupProg prog "check-ctor-list" = some fn_check_ctor_list := rfl
theorem lookup_check_ctor            : lookupProg prog "check-ctor" = some fn_check_ctor := rfl
theorem lookup_ctor_params           : lookupProg prog "ctor-params" = some fn_ctor_params := rfl
theorem lookup_ctor_fields           : lookupProg prog "ctor-fields" = some fn_ctor_fields := rfl
theorem lookup_positivity            : lookupProg prog "positivity" = some fn_positivity := rfl
theorem lookup_nested_p              : lookupProg prog "nested?" = some fn_nested_p := rfl
theorem lookup_block_occurrence      : lookupProg prog "block-occurrence" = some fn_block_occurrence := rfl
theorem lookup_type_nindices         : lookupProg prog "type-nindices" = some fn_type_nindices := rfl
theorem lookup_params_as_levels      : lookupProg prog "params-as-levels" = some fn_params_as_levels := rfl
theorem lookup_check_result          : lookupProg prog "check-result" = some fn_check_result := rfl
theorem lookup_block_rec_p           : lookupProg prog "block-rec?" = some fn_block_rec_p := rfl
theorem lookup_block_reflexive_p     : lookupProg prog "block-reflexive?" = some fn_block_reflexive_p := rfl
theorem lookup_large_elim_p          : lookupProg prog "large-elim?" = some fn_large_elim_p := rfl
theorem lookup_fields_elim_ok_p      : lookupProg prog "fields-elim-ok?" = some fn_fields_elim_ok_p := rfl
theorem lookup_fields_elim_ok_from_p : lookupProg prog "fields-elim-ok-from?" = some fn_fields_elim_ok_from_p := rfl
theorem lookup_k_like_p              : lookupProg prog "k-like?" = some fn_k_like_p := rfl
theorem lookup_elim_name             : lookupProg prog "elim-name" = some fn_elim_name := rfl
theorem lookup_claimed_elim_name     : lookupProg prog "claimed-elim-name" = some fn_claimed_elim_name := rfl
theorem lookup_fresh_uparam          : lookupProg prog "fresh-uparam" = some fn_fresh_uparam := rfl
theorem lookup_fresh_uparam_from     : lookupProg prog "fresh-uparam-from" = some fn_fresh_uparam_from := rfl
theorem lookup_generate_recursors    : lookupProg prog "generate-recursors" = some fn_generate_recursors := rfl
theorem lookup_gen_recs              : lookupProg prog "gen-recs" = some fn_gen_recs := rfl
theorem lookup_gen_rec               : lookupProg prog "gen-rec" = some fn_gen_rec := rfl
theorem lookup_self_check            : lookupProg prog "self-check" = some fn_self_check := rfl
theorem lookup_rules_typed_p         : lookupProg prog "rules-typed?" = some fn_rules_typed_p := rfl
theorem lookup_compare_claims        : lookupProg prog "compare-claims" = some fn_compare_claims := rfl
theorem lookup_claim_eq              : lookupProg prog "claim=" = some fn_claim_eq := rfl
theorem lookup_compare_types         : lookupProg prog "compare-types" = some fn_compare_types := rfl
theorem lookup_compare_type_list     : lookupProg prog "compare-type-list" = some fn_compare_type_list := rfl
theorem lookup_checks                : lookupProg prog "checks" = some fn_checks := rfl
theorem lookup_compare_ctors         : lookupProg prog "compare-ctors" = some fn_compare_ctors := rfl
theorem lookup_ctor_claim_names      : lookupProg prog "ctor-claim-names" = some fn_ctor_claim_names := rfl
theorem lookup_find_ctor_info        : lookupProg prog "find-ctor-info" = some fn_find_ctor_info := rfl
theorem lookup_compare_ctor_list     : lookupProg prog "compare-ctor-list" = some fn_compare_ctor_list := rfl
theorem lookup_compare_recs          : lookupProg prog "compare-recs" = some fn_compare_recs := rfl
theorem lookup_compare_gens          : lookupProg prog "compare-gens" = some fn_compare_gens := rfl
theorem lookup_rec_claims_named      : lookupProg prog "rec-claims-named" = some fn_rec_claims_named := rfl
theorem lookup_compare_rec           : lookupProg prog "compare-rec" = some fn_compare_rec := rfl
theorem lookup_compare_rules         : lookupProg prog "compare-rules" = some fn_compare_rules := rfl
theorem lookup_claimed_expr_eq       : lookupProg prog "claimed-expr=" = some fn_claimed_expr_eq := rfl
theorem lookup_ctor_fields_for       : lookupProg prog "ctor-fields-for" = some fn_ctor_fields_for := rfl
theorem lookup_check_ctor_for        : lookupProg prog "check-ctor-for" = some fn_check_ctor_for := rfl
theorem lookup_check_ctor_list_for   : lookupProg prog "check-ctor-list-for" = some fn_check_ctor_list_for := rfl
theorem lookup_check_type_ctors_for  : lookupProg prog "check-type-ctors-for" = some fn_check_type_ctors_for := rfl
theorem lookup_check_ctors_for       : lookupProg prog "check-ctors-for" = some fn_check_ctors_for := rfl
theorem lookup_generate_recursors_for : lookupProg prog "generate-recursors-for" = some fn_generate_recursors_for := rfl
theorem lookup_gen_recs_for          : lookupProg prog "gen-recs-for" = some fn_gen_recs_for := rfl
theorem lookup_gen_rec_for           : lookupProg prog "gen-rec-for" = some fn_gen_rec_for := rfl
theorem lookup_block_level           : lookupProg prog "block-level" = some fn_block_level := rfl
theorem lookup_block_impredicative32_p : lookupProg prog "block-impredicative32?" = some fn_block_impredicative32_p := rfl
theorem lookup_block_large32_p       : lookupProg prog "block-large32?" = some fn_block_large32_p := rfl
theorem lookup_block_k32_p           : lookupProg prog "block-k32?" = some fn_block_k32_p := rfl
theorem lookup_validate_flags32      : lookupProg prog "validate-flags32" = some fn_validate_flags32 := rfl
theorem lookup_ctors_of              : lookupProg prog "ctors-of" = some fn_ctors_of := rfl

-- External functions absent from KCIndSlice
theorem lookup_seq_none                 : lookupProg prog "seq" = none := rfl
theorem lookup_whnf_none                : lookupProg prog "whnf" = none := rfl
theorem lookup_defeq_none               : lookupProg prog "defeq" = none := rfl
theorem lookup_infer_none               : lookupProg prog "infer" = none := rfl
theorem lookup_ensure_sort_none         : lookupProg prog "ensure-sort" = none := rfl
theorem lookup_check_uparams_none       : lookupProg prog "check-uparams" = none := rfl
theorem lookup_check_closed_none        : lookupProg prog "check-closed" = none := rfl
theorem lookup_expr_dependencies_none   : lookupProg prog "expr-dependencies" = none := rfl
theorem lookup_axioms_of_names_none     : lookupProg prog "axioms-of-names" = none := rfl
theorem lookup_allowed_assumptions_none : lookupProg prog "allowed-assumptions" = none := rfl
theorem lookup_nested_translate_none    : lookupProg prog "nested-translate" = none := rfl
theorem lookup_check_nested_fresh_none  : lookupProg prog "check-nested-fresh" = none := rfl
theorem lookup_finish_nested_none       : lookupProg prog "finish-nested" = none := rfl

end Lookups

/-! ### 2. Height-indexed `EvalN` semantics and inversion helpers -/

mutual
  /-- Derivation-height-bounded big-step semantics, sound with respect to `KC.Eval`.
      Enables clean induction on derivation height for non-structurally-recursive
      kernel functions (`open-params`, `open-indices`, `positivity`, `close-binders`,
      `fresh-uparam-from`). -/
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

private theorem evalN_mono {p : Prog} {n m : Nat} {env : Env} {e : Expr} {r : Result}
    (h : EvalN p n env e r) (hle : n ≤ m) : EvalN p m env e r :=
  @EvalN.rec p
    (fun n env e r _ => ∀ m, n ≤ m → EvalN p m env e r)
    (fun n env es vs _ => ∀ m, n ≤ m → EvalListN p m env es vs)
    (fun n env v cs r _ => ∀ m, n ≤ m → MatchClauseN p m env v cs r)
    (fun _ env k m _ => EvalN.int m env k)
    (fun _ env x v hv m _ => EvalN.var m env x v hv)
    (fun _ env tag args vs _ ih m hle => by
      cases m with | zero => cases hle | succ m => exact EvalN.con m env tag args vs (ih m (Nat.le_of_succ_le_succ hle)))
    (fun _ env ps b m _ => EvalN.lam m env ps b)
    (fun _ env op args vs r _ hp ih m hle => by
      cases m with | zero => cases hle | succ m => exact EvalN.prim m env op args vs r (ih m (Nat.le_of_succ_le_succ hle)) hp)
    (fun _ env g args vs d r _ hl hlen _ ih1 ih2 m hle => by
      cases m with | zero => cases hle | succ m =>
        exact EvalN.global m env g args vs d r (ih1 m (Nat.le_of_succ_le_succ hle)) hl hlen (ih2 m (Nat.le_of_succ_le_succ hle)))
    (fun _ env fn args ps b ce vs r _ _ hlen _ ih1 ih2 ih3 m hle => by
      cases m with | zero => cases hle | succ m =>
        exact EvalN.call m env fn args ps b ce vs r (ih1 m (Nat.le_of_succ_le_succ hle)) (ih2 m (Nat.le_of_succ_le_succ hle)) hlen (ih3 m (Nat.le_of_succ_le_succ hle)))
    (fun _ env x e1 e2 v r _ _ ih1 ih2 m hle => by
      cases m with | zero => cases hle | succ m =>
        exact EvalN.letE m env x e1 e2 v r (ih1 m (Nat.le_of_succ_le_succ hle)) (ih2 m (Nat.le_of_succ_le_succ hle)))
    (fun _ env te pe tv pv _ _ ih1 ih2 m hle => by
      cases m with | zero => cases hle | succ m =>
        exact EvalN.abort m env te pe tv pv (ih1 m (Nat.le_of_succ_le_succ hle)) (ih2 m (Nat.le_of_succ_le_succ hle)))
    (fun _ env sc cs v r _ _ ih1 ih2 m hle => by
      cases m with | zero => cases hle | succ m =>
        exact EvalN.matchE m env sc cs v r (ih1 m (Nat.le_of_succ_le_succ hle)) (ih2 m (Nat.le_of_succ_le_succ hle)))
    (fun _ env m _ => EvalListN.nil m env)
    (fun _ env e es v vs _ _ ih1 ih2 m hle => by
      cases m with | zero => cases hle | succ m =>
        exact EvalListN.cons m env e es v vs (ih1 m (Nat.le_of_succ_le_succ hle)) (ih2 m (Nat.le_of_succ_le_succ hle)))
    (fun _ env v b rest r _ ih m hle => by
      cases m with | zero => cases hle | succ m =>
        exact MatchClauseN.default m env v b rest r (ih m (Nat.le_of_succ_le_succ hle)))
    (fun _ env v tag vs b rest vargs r hv hlen _ ih m hle => by
      cases m with | zero => cases hle | succ m =>
        exact MatchClauseN.conHit m env v tag vs b rest vargs r hv hlen (ih m (Nat.le_of_succ_le_succ hle)))
    (fun _ env v tag vs b rest r hne _ ih m hle => by
      cases m with | zero => cases hle | succ m =>
        exact MatchClauseN.conMiss m env v tag vs b rest r hne (ih m (Nat.le_of_succ_le_succ hle)))
    n env e r h m hle

private theorem evalListN_mono {p : Prog} {n m : Nat} {env : Env} {es : List Expr} {vs : List Val}
    (h : EvalListN p n env es vs) (hle : n ≤ m) : EvalListN p m env es vs := by
  induction es generalizing n m vs with
  | nil => cases h; exact EvalListN.nil m env
  | cons e es ih =>
    cases h with
    | cons n' _ _ _ v vs' h1 h2 =>
      cases m with
      | zero => cases hle
      | succ m =>
        exact EvalListN.cons m env e es v vs' (evalN_mono h1 (Nat.le_of_succ_le_succ hle))
          (ih h2 (Nat.le_of_succ_le_succ hle))

private theorem matchClauseN_mono {p : Prog} {n m : Nat} {env : Env} {v : Val} {cs : List Clause} {r : Result}
    (h : MatchClauseN p n env v cs r) (hle : n ≤ m) : MatchClauseN p m env v cs r := by
  induction cs generalizing n m with
  | nil => cases h
  | cons c cs ih =>
    cases h with
    | default n' _ _ b _ _ hb =>
      cases m with | zero => cases hle | succ m =>
        exact MatchClauseN.default m env v b cs r (evalN_mono hb (Nat.le_of_succ_le_succ hle))
    | conHit n' _ _ tag vars b _ vargs _ hv hlen hb =>
      cases m with | zero => cases hle | succ m =>
        exact MatchClauseN.conHit m env v tag vars b cs vargs r hv hlen (evalN_mono hb (Nat.le_of_succ_le_succ hle))
    | conMiss n' _ _ tag vars b _ _ hne hr =>
      cases m with | zero => cases hle | succ m =>
        exact MatchClauseN.conMiss m env v tag vars b cs r hne (ih hr (Nat.le_of_succ_le_succ hle))

private theorem eval_to_evalN {p : Prog} {env : Env} {e : Expr} {r : Result}
    (h : Eval p env e r) : ∃ n, EvalN p n env e r :=
  @Eval.rec p
    (fun env e r _ => ∃ n, EvalN p n env e r)
    (fun env es vs _ => ∃ n, EvalListN p n env es vs)
    (fun env v cs r _ => ∃ n, MatchClauseN p n env v cs r)
    (fun env k => ⟨0, EvalN.int 0 env k⟩)
    (fun env x v hv => ⟨0, EvalN.var 0 env x v hv⟩)
    (fun env tag args vs _ ⟨n, h⟩ => ⟨n + 1, EvalN.con n env tag args vs h⟩)
    (fun env ps b => ⟨0, EvalN.lam 0 env ps b⟩)
    (fun env op args vs r _ hp ⟨n, h⟩ => ⟨n + 1, EvalN.prim n env op args vs r h hp⟩)
    (fun env g args vs d r _ hl hlen _ ⟨n1, h1⟩ ⟨n2, h2⟩ =>
      ⟨max n1 n2 + 1, EvalN.global _ env g args vs d r
        (evalListN_mono h1 (Nat.le_max_left n1 n2)) hl hlen
        (evalN_mono h2 (Nat.le_max_right n1 n2))⟩)
    (fun env fn args ps b ce vs r _ _ hlen _ ⟨n1, h1⟩ ⟨n2, h2⟩ ⟨n3, h3⟩ =>
      let m := max n1 (max n2 n3)
      ⟨m + 1, EvalN.call m env fn args ps b ce vs r
        (evalN_mono h1 (Nat.le_max_left _ _))
        (evalListN_mono h2 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) hlen
        (evalN_mono h3 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))⟩)
    (fun env x e1 e2 v r _ _ ⟨n1, h1⟩ ⟨n2, h2⟩ =>
      ⟨max n1 n2 + 1, EvalN.letE _ env x e1 e2 v r
        (evalN_mono h1 (Nat.le_max_left n1 n2)) (evalN_mono h2 (Nat.le_max_right n1 n2))⟩)
    (fun env te pe tv pv _ _ ⟨n1, h1⟩ ⟨n2, h2⟩ =>
      ⟨max n1 n2 + 1, EvalN.abort _ env te pe tv pv
        (evalN_mono h1 (Nat.le_max_left n1 n2)) (evalN_mono h2 (Nat.le_max_right n1 n2))⟩)
    (fun env sc cs v r _ _ ⟨n1, h1⟩ ⟨n2, h2⟩ =>
      ⟨max n1 n2 + 1, EvalN.matchE _ env sc cs v r
        (evalN_mono h1 (Nat.le_max_left n1 n2)) (matchClauseN_mono h2 (Nat.le_max_right n1 n2))⟩)
    (fun env => ⟨0, EvalListN.nil 0 env⟩)
    (fun env e es v vs _ _ ⟨n1, h1⟩ ⟨n2, h2⟩ =>
      ⟨max n1 n2 + 1, EvalListN.cons _ env e es v vs
        (evalN_mono h1 (Nat.le_max_left n1 n2)) (evalListN_mono h2 (Nat.le_max_right n1 n2))⟩)
    (fun env v b rest r _ ⟨n, h⟩ => ⟨n + 1, MatchClauseN.default n env v b rest r h⟩)
    (fun env v tag vs b rest vargs r hv hlen _ ⟨n, h⟩ =>
      ⟨n + 1, MatchClauseN.conHit n env v tag vs b rest vargs r hv hlen h⟩)
    (fun env v tag vs b rest r hne _ ⟨n, h⟩ =>
      ⟨n + 1, MatchClauseN.conMiss n env v tag vs b rest r hne h⟩)
    env e r h

private theorem evalN_to_eval {n : Nat} {env : Env} {e : Expr} {r : Result}
    (h : EvalN p n env e r) : Eval p env e r :=
  @EvalN.rec p
    (fun _ env e r _ => Eval p env e r)
    (fun _ env es vs _ => EvalList p env es vs)
    (fun _ env v cs r _ => MatchClause p env v cs r)
    (fun _ env k => Eval.int env k)
    (fun _ env x v hv => Eval.var env x v hv)
    (fun _ env tag args vs _ ih => Eval.con env tag args vs ih)
    (fun _ env ps b => Eval.lam env ps b)
    (fun _ env op args vs r _ hp ih => Eval.prim env op args vs r ih hp)
    (fun _ env g args vs d r _ hl hlen _ ih1 ih2 => Eval.global env g args vs d r ih1 hl hlen ih2)
    (fun _ env fn args ps b ce vs r _ _ hlen _ ih1 ih2 ih3 => Eval.call env fn args ps b ce vs r ih1 ih2 hlen ih3)
    (fun _ env x e1 e2 v r _ _ ih1 ih2 => Eval.letE env x e1 e2 v r ih1 ih2)
    (fun _ env te pe tv pv _ _ ih1 ih2 => Eval.abort env te pe tv pv ih1 ih2)
    (fun _ env sc cs v r _ _ ih1 ih2 => Eval.matchE env sc cs v r ih1 ih2)
    (fun _ env => EvalList.nil env)
    (fun _ env e es v vs _ _ ih1 ih2 => EvalList.cons env e es v vs ih1 ih2)
    (fun _ env v b rest r _ ih => MatchClause.default env v b rest r ih)
    (fun _ env v tag vs b rest vargs r hv hlen _ ih => MatchClause.conHit env v tag vs b rest vargs r hv hlen ih)
    (fun _ env v tag vs b rest r hne _ ih => MatchClause.conMiss env v tag vs b rest r hne ih)
    n env e r h

-- `EvalN` inversion helpers (preserving strict height decrease)
private theorem evalN_var_eq {p : Prog} {n : Nat} {env : Env} {x : String} {v w : Val}
    (h : EvalN p n env (Expr.var x) (Result.val w)) (hl : lookupEnv env x = some v) : v = w := by
  cases h with | var _ _ _ v' hv => rw [hl] at hv; injection hv

private theorem evalN_int_inv {p : Prog} {n : Nat} {env : Env} {k : Int} {v : Val}
    (h : EvalN p n env (Expr.int k) (Result.val v)) : v = Val.int k := by
  cases h; rfl

private theorem evalN_con_inv {p : Prog} {n : Nat} {env : Env} {tag : String} {args : List Expr} {v : Val}
    (h : EvalN p n env (Expr.con tag args) (Result.val v)) :
    ∃ m vs, n = m + 1 ∧ EvalListN p m env args vs ∧ v = Val.con tag vs := by
  cases h with | con m _ _ _ vs hvs => exact ⟨m, vs, rfl, hvs, rfl⟩

private theorem evalN_prim_inv {p : Prog} {n : Nat} {env : Env} {op : String} {args : List Expr} {r : Result}
    (h : EvalN p n env (Expr.prim op args) r) :
    ∃ m vs, n = m + 1 ∧ EvalListN p m env args vs ∧ evalPrim op vs = r := by
  cases h with | prim m _ _ _ vs _ hvs hp => exact ⟨m, vs, rfl, hvs, hp⟩

private theorem evalN_global_inv {p : Prog} {n : Nat} {env : Env} {g : String} {args : List Expr} {r : Result}
    (h : EvalN p n env (Expr.global g args) r) :
    ∃ m vs d, n = m + 1 ∧ EvalListN p m env args vs ∧ lookupProg p g = some d ∧
      d.params.length = vs.length ∧ EvalN p m (List.zip d.params vs) d.body r := by
  cases h with | global m _ _ _ vs d _ hvs hl hlen hb => exact ⟨m, vs, d, rfl, hvs, hl, hlen, hb⟩

private theorem evalN_call_inv {p : Prog} {n : Nat} {env : Env} {fn : Expr} {args : List Expr} {r : Result}
    (h : EvalN p n env (Expr.call fn args) r) :
    ∃ m ps body cenv vs, n = m + 1 ∧ EvalN p m env fn (Result.val (Val.closure ps body cenv)) ∧
      EvalListN p m env args vs ∧ ps.length = vs.length ∧ EvalN p m (List.zip ps vs ++ cenv) body r := by
  cases h with | call m _ _ _ ps b ce vs _ hf hvs hl hb => exact ⟨m, ps, b, ce, vs, rfl, hf, hvs, hl, hb⟩

private theorem evalN_letE_inv {p : Prog} {n : Nat} {env : Env} {x : String} {e1 e2 : Expr} {r : Result}
    (h : EvalN p n env (Expr.letE x e1 e2) r) :
    ∃ m v, n = m + 1 ∧ EvalN p m env e1 (Result.val v) ∧ EvalN p m ((x, v) :: env) e2 r := by
  cases h with | letE m _ _ _ _ v _ h1 h2 => exact ⟨m, v, rfl, h1, h2⟩

private theorem evalN_matchE_inv {p : Prog} {n : Nat} {env : Env} {scrut : Expr} {cs : List Clause} {r : Result}
    (h : EvalN p n env (Expr.matchE scrut cs) r) :
    ∃ m v, n = m + 1 ∧ EvalN p m env scrut (Result.val v) ∧ MatchClauseN p m env v cs r := by
  cases h with | matchE m _ _ _ v _ hs hm => exact ⟨m, v, rfl, hs, hm⟩

private theorem evalN_abort_val_false {p : Prog} {n : Nat} {env : Env} {te pe : Expr} {v : Val}
    (h : EvalN p n env (Expr.abort te pe) (Result.val v)) : False := by cases h

private theorem evalListN_0 {p : Prog} {n : Nat} {env : Env} {vs : List Val}
    (h : EvalListN p n env [] vs) : vs = [] := by cases h; rfl

private theorem evalListN_1 {p : Prog} {n : Nat} {env : Env} {e1 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1] vs) :
    ∃ m v1, m < n ∧ vs = [v1] ∧ EvalN p m env e1 (Result.val v1) := by
  cases h with | cons m _ _ _ v1 rest h1 hr =>
    rw [evalListN_0 hr]; exact ⟨m, v1, Nat.lt_succ_self m, rfl, h1⟩

private theorem evalListN_2 {p : Prog} {n : Nat} {env : Env} {e1 e2 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2] vs) :
    ∃ m1 m2 v1 v2, m1 < n ∧ m2 < n ∧ vs = [v1, v2] ∧
      EvalN p m1 env e1 (Result.val v1) ∧ EvalN p m2 env e2 (Result.val v2) := by
  cases h with | cons m _ _ _ v1 rest h1 hr =>
    rcases evalListN_1 hr with ⟨m2, v2, hm2, rfl, h2⟩
    exact ⟨m, m2, v1, v2, Nat.lt_succ_self m, Nat.lt_trans hm2 (Nat.lt_succ_self m), rfl, h1, h2⟩

private theorem evalListN_3 {p : Prog} {n : Nat} {env : Env} {e1 e2 e3 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2, e3] vs) :
    ∃ m1 m2 m3 v1 v2 v3, m1 < n ∧ m2 < n ∧ m3 < n ∧ vs = [v1, v2, v3] ∧
      EvalN p m1 env e1 (Result.val v1) ∧ EvalN p m2 env e2 (Result.val v2) ∧
      EvalN p m3 env e3 (Result.val v3) := by
  cases h with | cons m _ _ _ v1 rest h1 hr =>
    rcases evalListN_2 hr with ⟨m2, m3, v2, v3, hm2, hm3, rfl, h2, h3⟩
    exact ⟨m, m2, m3, v1, v2, v3, Nat.lt_succ_self m,
      Nat.lt_trans hm2 (Nat.lt_succ_self m), Nat.lt_trans hm3 (Nat.lt_succ_self m), rfl, h1, h2, h3⟩

private theorem evalListN_4 {p : Prog} {n : Nat} {env : Env} {e1 e2 e3 e4 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2, e3, e4] vs) :
    ∃ m1 m2 m3 m4 v1 v2 v3 v4, m1 < n ∧ m2 < n ∧ m3 < n ∧ m4 < n ∧ vs = [v1, v2, v3, v4] ∧
      EvalN p m1 env e1 (Result.val v1) ∧ EvalN p m2 env e2 (Result.val v2) ∧
      EvalN p m3 env e3 (Result.val v3) ∧ EvalN p m4 env e4 (Result.val v4) := by
  cases h with | cons m _ _ _ v1 rest h1 hr =>
    rcases evalListN_3 hr with ⟨m2, m3, m4, v2, v3, v4, hm2, hm3, hm4, rfl, h2, h3, h4⟩
    exact ⟨m, m2, m3, m4, v1, v2, v3, v4, Nat.lt_succ_self m,
      Nat.lt_trans hm2 (Nat.lt_succ_self m), Nat.lt_trans hm3 (Nat.lt_succ_self m),
      Nat.lt_trans hm4 (Nat.lt_succ_self m), rfl, h1, h2, h3, h4⟩

private theorem evalListN_5 {p : Prog} {n : Nat} {env : Env} {e1 e2 e3 e4 e5 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2, e3, e4, e5] vs) :
    ∃ m1 m2 m3 m4 m5 v1 v2 v3 v4 v5, m1 < n ∧ m2 < n ∧ m3 < n ∧ m4 < n ∧ m5 < n ∧
      vs = [v1, v2, v3, v4, v5] ∧
      EvalN p m1 env e1 (Result.val v1) ∧ EvalN p m2 env e2 (Result.val v2) ∧
      EvalN p m3 env e3 (Result.val v3) ∧ EvalN p m4 env e4 (Result.val v4) ∧
      EvalN p m5 env e5 (Result.val v5) := by
  cases h with | cons m _ _ _ v1 rest h1 hr =>
    rcases evalListN_4 hr with ⟨m2, m3, m4, m5, v2, v3, v4, v5, hm2, hm3, hm4, hm5, rfl, h2, h3, h4, h5⟩
    exact ⟨m, m2, m3, m4, m5, v1, v2, v3, v4, v5, Nat.lt_succ_self m,
      Nat.lt_trans hm2 (Nat.lt_succ_self m), Nat.lt_trans hm3 (Nat.lt_succ_self m),
      Nat.lt_trans hm4 (Nat.lt_succ_self m), Nat.lt_trans hm5 (Nat.lt_succ_self m), rfl, h1, h2, h3, h4, h5⟩

private theorem evalListN_6 {p : Prog} {n : Nat} {env : Env} {e1 e2 e3 e4 e5 e6 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2, e3, e4, e5, e6] vs) :
    ∃ m1 m2 m3 m4 m5 m6 v1 v2 v3 v4 v5 v6,
      m1 < n ∧ m2 < n ∧ m3 < n ∧ m4 < n ∧ m5 < n ∧ m6 < n ∧
      vs = [v1, v2, v3, v4, v5, v6] ∧
      EvalN p m1 env e1 (Result.val v1) ∧ EvalN p m2 env e2 (Result.val v2) ∧
      EvalN p m3 env e3 (Result.val v3) ∧ EvalN p m4 env e4 (Result.val v4) ∧
      EvalN p m5 env e5 (Result.val v5) ∧ EvalN p m6 env e6 (Result.val v6) := by
  cases h with | cons m _ _ _ v1 rest h1 hr =>
    rcases evalListN_5 hr with ⟨m2, m3, m4, m5, m6, v2, v3, v4, v5, v6, hm2, hm3, hm4, hm5, hm6, rfl, h2, h3, h4, h5, h6⟩
    exact ⟨m, m2, m3, m4, m5, m6, v1, v2, v3, v4, v5, v6, Nat.lt_succ_self m,
      Nat.lt_trans hm2 (Nat.lt_succ_self m), Nat.lt_trans hm3 (Nat.lt_succ_self m),
      Nat.lt_trans hm4 (Nat.lt_succ_self m), Nat.lt_trans hm5 (Nat.lt_succ_self m),
      Nat.lt_trans hm6 (Nat.lt_succ_self m), rfl, h1, h2, h3, h4, h5, h6⟩

private theorem evalListN_7 {p : Prog} {n : Nat} {env : Env} {e1 e2 e3 e4 e5 e6 e7 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2, e3, e4, e5, e6, e7] vs) :
    ∃ m1 m2 m3 m4 m5 m6 m7 v1 v2 v3 v4 v5 v6 v7,
      m1 < n ∧ m2 < n ∧ m3 < n ∧ m4 < n ∧ m5 < n ∧ m6 < n ∧ m7 < n ∧
      vs = [v1, v2, v3, v4, v5, v6, v7] ∧
      EvalN p m1 env e1 (Result.val v1) ∧ EvalN p m2 env e2 (Result.val v2) ∧
      EvalN p m3 env e3 (Result.val v3) ∧ EvalN p m4 env e4 (Result.val v4) ∧
      EvalN p m5 env e5 (Result.val v5) ∧ EvalN p m6 env e6 (Result.val v6) ∧
      EvalN p m7 env e7 (Result.val v7) := by
  cases h with | cons m _ _ _ v1 rest h1 hr =>
    rcases evalListN_6 hr with ⟨m2, m3, m4, m5, m6, m7, v2, v3, v4, v5, v6, v7, hm2, hm3, hm4, hm5, hm6, hm7, rfl, h2, h3, h4, h5, h6, h7⟩
    exact ⟨m, m2, m3, m4, m5, m6, m7, v1, v2, v3, v4, v5, v6, v7, Nat.lt_succ_self m,
      Nat.lt_trans hm2 (Nat.lt_succ_self m), Nat.lt_trans hm3 (Nat.lt_succ_self m),
      Nat.lt_trans hm4 (Nat.lt_succ_self m), Nat.lt_trans hm5 (Nat.lt_succ_self m),
      Nat.lt_trans hm6 (Nat.lt_succ_self m), Nat.lt_trans hm7 (Nat.lt_succ_self m),
      rfl, h1, h2, h3, h4, h5, h6, h7⟩

private theorem evalListN_8 {p : Prog} {n : Nat} {env : Env}
    {e1 e2 e3 e4 e5 e6 e7 e8 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2, e3, e4, e5, e6, e7, e8] vs) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8 v1 v2 v3 v4 v5 v6 v7 v8,
      m1 < n ∧ m2 < n ∧ m3 < n ∧ m4 < n ∧ m5 < n ∧ m6 < n ∧ m7 < n ∧ m8 < n ∧
      vs = [v1, v2, v3, v4, v5, v6, v7, v8] ∧
      EvalN p m1 env e1 (Result.val v1) ∧ EvalN p m2 env e2 (Result.val v2) ∧
      EvalN p m3 env e3 (Result.val v3) ∧ EvalN p m4 env e4 (Result.val v4) ∧
      EvalN p m5 env e5 (Result.val v5) ∧ EvalN p m6 env e6 (Result.val v6) ∧
      EvalN p m7 env e7 (Result.val v7) ∧ EvalN p m8 env e8 (Result.val v8) := by
  cases h with | cons m _ _ _ v1 rest h1 hr =>
    rcases evalListN_7 hr with ⟨m2, m3, m4, m5, m6, m7, m8, v2, v3, v4, v5, v6, v7, v8,
      hm2, hm3, hm4, hm5, hm6, hm7, hm8, rfl, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨m, m2, m3, m4, m5, m6, m7, m8, v1, v2, v3, v4, v5, v6, v7, v8, Nat.lt_succ_self m,
      Nat.lt_trans hm2 (Nat.lt_succ_self m), Nat.lt_trans hm3 (Nat.lt_succ_self m),
      Nat.lt_trans hm4 (Nat.lt_succ_self m), Nat.lt_trans hm5 (Nat.lt_succ_self m),
      Nat.lt_trans hm6 (Nat.lt_succ_self m), Nat.lt_trans hm7 (Nat.lt_succ_self m),
      Nat.lt_trans hm8 (Nat.lt_succ_self m),
      rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem evalListN_9 {p : Prog} {n : Nat} {env : Env}
    {e1 e2 e3 e4 e5 e6 e7 e8 e9 : Expr} {vs : List Val}
    (h : EvalListN p n env [e1, e2, e3, e4, e5, e6, e7, e8, e9] vs) :
    ∃ m1 v1 v2 v3 v4 v5 v6 v7 v8 v9,
      m1 < n ∧ vs = [v1, v2, v3, v4, v5, v6, v7, v8, v9] ∧
      EvalN p m1 env e1 (Result.val v1) := by
  cases h with | cons m _ _ _ v1 r1 h1 hr1 =>
    cases hr1 with | cons m' _ _ _ v2 r2 _ hr2 =>
      rcases evalListN_7 hr2 with ⟨_, _, _, _, _, _, _, v3, v4, v5, v6, v7, v8, v9, _, _, _, _, _, _, _, rfl, _, _, _, _, _, _, _⟩
      exact ⟨m' + 1, v1, v2, v3, v4, v5, v6, v7, v8, v9, Nat.lt_succ_self _, rfl, h1⟩

private theorem matchN_default_inv {p : Prog} {n : Nat} {env : Env} {v : Val}
    {body : Expr} {rest : List Clause} {r : Result}
    (h : MatchClauseN p n env v (Clause.default body :: rest) r) :
    ∃ m, n = m + 1 ∧ EvalN p m env body r := by
  cases h with | default m _ _ _ _ _ hb => exact ⟨m, rfl, hb⟩

private theorem matchN_con_inv {p : Prog} {n : Nat} {env : Env} {v : Val}
    {tag : String} {vars : List String} {body : Expr} {rest : List Clause} {r : Result}
    (h : MatchClauseN p n env v (Clause.con tag vars body :: rest) r) :
    (∃ m vargs, n = m + 1 ∧ v = Val.con tag vargs ∧ vars.length = vargs.length ∧
      EvalN p m (List.zip vars vargs ++ env) body r) ∨
    (∃ m, n = m + 1 ∧ (∀ vargs, v = Val.con tag vargs → vars.length ≠ vargs.length) ∧
      MatchClauseN p m env v rest r) := by
  cases h with
  | conHit m _ _ _ _ _ _ vargs _ hv hlen hb => exact Or.inl ⟨m, vargs, rfl, hv, hlen, hb⟩
  | conMiss m _ _ _ _ _ _ _ hne hrest => exact Or.inr ⟨m, rfl, hne, hrest⟩

private theorem matchN_bool_inv {p : Prog} {n : Nat} {env : Env} {v : Val} {bt bf : Expr} {r : Result}
    (h : MatchClauseN p n env v [Clause.con "True" [] bt, Clause.con "False" [] bf] r) :
    ∃ m, m < n ∧
      ((v = Val.con "True" [] ∧ EvalN p m env bt r) ∨
       (v = Val.con "False" [] ∧ EvalN p m env bf r)) := by
  rcases matchN_con_inv h with ⟨m, vs, rfl, hv, hlen, hb⟩ | ⟨m, rfl, _, hrest⟩
  · cases vs with | nil => exact ⟨m, Nat.lt_succ_self m, Or.inl ⟨hv, hb⟩⟩ | cons _ _ => cases hlen
  · rcases matchN_con_inv hrest with ⟨m', vs, rfl, hv, hlen, hb⟩ | ⟨_, rfl, _, hnil⟩
    · cases vs with
      | nil => exact ⟨m', Nat.lt_trans (Nat.lt_succ_self m') (Nat.lt_succ_self _), Or.inr ⟨hv, hb⟩⟩
      | cons _ _ => cases hlen
    · cases hnil

private theorem eval_var_eq {p : Prog} {env : Env} {x : String} {v w : Val}
    (h : Eval p env (Expr.var x) (Result.val w)) (hl : lookupEnv env x = some v) : v = w := by
  cases h with | var _ _ v' hv => rw [hl] at hv; injection hv

private theorem eval_int_inv {p : Prog} {env : Env} {n : Int} {v : Val}
    (h : Eval p env (Expr.int n) (Result.val v)) : v = Val.int n := by
  cases h; rfl

private theorem eval_lam_inv {p : Prog} {env : Env} {ps : List String} {b : Expr} {v : Val}
    (h : Eval p env (Expr.lam ps b) (Result.val v)) : v = Val.closure ps b env := by
  cases h; rfl

private theorem eval_con_inv {p : Prog} {env : Env} {tag : String} {args : List Expr} {v : Val}
    (h : Eval p env (Expr.con tag args) (Result.val v)) :
    ∃ vs, EvalList p env args vs ∧ v = Val.con tag vs := by
  cases h with | con _ _ _ vs hvs => exact ⟨vs, hvs, rfl⟩

private theorem eval_prim_inv {p : Prog} {env : Env} {op : String} {args : List Expr} {r : Result}
    (h : Eval p env (Expr.prim op args) r) :
    ∃ vs, EvalList p env args vs ∧ evalPrim op vs = r := by
  cases h with | prim _ _ _ vs _ hvs hp => exact ⟨vs, hvs, hp⟩

private theorem eval_global_inv {p : Prog} {env : Env} {g : String} {args : List Expr} {r : Result}
    (h : Eval p env (Expr.global g args) r) :
    ∃ vs d, EvalList p env args vs ∧ lookupProg p g = some d ∧
      d.params.length = vs.length ∧ Eval p (List.zip d.params vs) d.body r := by
  cases h with | global _ _ _ vs d _ hvs hl hlen hb => exact ⟨vs, d, hvs, hl, hlen, hb⟩

private theorem eval_call_inv {p : Prog} {env : Env} {fn : Expr} {args : List Expr} {r : Result}
    (h : Eval p env (Expr.call fn args) r) :
    ∃ ps body cenv vs, Eval p env fn (Result.val (Val.closure ps body cenv)) ∧
      EvalList p env args vs ∧ ps.length = vs.length ∧ Eval p (List.zip ps vs ++ cenv) body r := by
  cases h with | call _ _ _ ps b ce vs _ hf hvs hl hb => exact ⟨ps, b, ce, vs, hf, hvs, hl, hb⟩

private theorem eval_letE_inv {p : Prog} {env : Env} {x : String} {e1 e2 : Expr} {r : Result}
    (h : Eval p env (Expr.letE x e1 e2) r) :
    ∃ v, Eval p env e1 (Result.val v) ∧ Eval p ((x, v) :: env) e2 r := by
  cases h with | letE _ _ _ _ v _ h1 h2 => exact ⟨v, h1, h2⟩

private theorem eval_matchE_inv {p : Prog} {env : Env} {scrut : Expr} {cs : List Clause} {r : Result}
    (h : Eval p env (Expr.matchE scrut cs) r) :
    ∃ v, Eval p env scrut (Result.val v) ∧ MatchClause p env v cs r := by
  cases h with | matchE _ _ _ v _ hs hm => exact ⟨v, hs, hm⟩

private theorem eval_abort_val_false {p : Prog} {env : Env} {te pe : Expr} {v : Val}
    (h : Eval p env (Expr.abort te pe) (Result.val v)) : False := by cases h

private theorem evalList_0 {p : Prog} {env : Env} {vs : List Val}
    (h : EvalList p env [] vs) : vs = [] := by cases h; rfl

private theorem evalList_1 {p : Prog} {env : Env} {e1 : Expr} {vs : List Val}
    (h : EvalList p env [e1] vs) : ∃ v1, vs = [v1] ∧ Eval p env e1 (Result.val v1) := by
  cases h with | cons _ _ _ v1 rest h1 hr => rw [evalList_0 hr]; exact ⟨v1, rfl, h1⟩

private theorem evalList_2 {p : Prog} {env : Env} {e1 e2 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2] vs) :
    ∃ v1 v2, vs = [v1, v2] ∧ Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) := by
  cases h with | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_1 hr with ⟨v2, rfl, h2⟩; exact ⟨v1, v2, rfl, h1, h2⟩

private theorem evalList_3 {p : Prog} {env : Env} {e1 e2 e3 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3] vs) :
    ∃ v1 v2 v3, vs = [v1, v2, v3] ∧ Eval p env e1 (Result.val v1) ∧
      Eval p env e2 (Result.val v2) ∧ Eval p env e3 (Result.val v3) := by
  cases h with | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_2 hr with ⟨v2, v3, rfl, h2, h3⟩; exact ⟨v1, v2, v3, rfl, h1, h2, h3⟩

private theorem evalList_4 {p : Prog} {env : Env} {e1 e2 e3 e4 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4] vs) :
    ∃ v1 v2 v3 v4, vs = [v1, v2, v3, v4] ∧ Eval p env e1 (Result.val v1) ∧
      Eval p env e2 (Result.val v2) ∧ Eval p env e3 (Result.val v3) ∧
      Eval p env e4 (Result.val v4) := by
  cases h with | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_3 hr with ⟨v2, v3, v4, rfl, h2, h3, h4⟩; exact ⟨v1, v2, v3, v4, rfl, h1, h2, h3, h4⟩

private theorem evalList_5 {p : Prog} {env : Env} {e1 e2 e3 e4 e5 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4, e5] vs) :
    ∃ v1 v2 v3 v4 v5, vs = [v1, v2, v3, v4, v5] ∧ Eval p env e1 (Result.val v1) ∧
      Eval p env e2 (Result.val v2) ∧ Eval p env e3 (Result.val v3) ∧
      Eval p env e4 (Result.val v4) ∧ Eval p env e5 (Result.val v5) := by
  cases h with | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_4 hr with ⟨v2, v3, v4, v5, rfl, h2, h3, h4, h5⟩
    exact ⟨v1, v2, v3, v4, v5, rfl, h1, h2, h3, h4, h5⟩

private theorem evalList_6 {p : Prog} {env : Env} {e1 e2 e3 e4 e5 e6 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4, e5, e6] vs) :
    ∃ v1 v2 v3 v4 v5 v6, vs = [v1, v2, v3, v4, v5, v6] ∧ Eval p env e1 (Result.val v1) ∧
      Eval p env e2 (Result.val v2) ∧ Eval p env e3 (Result.val v3) ∧
      Eval p env e4 (Result.val v4) ∧ Eval p env e5 (Result.val v5) ∧
      Eval p env e6 (Result.val v6) := by
  cases h with | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_5 hr with ⟨v2, v3, v4, v5, v6, rfl, h2, h3, h4, h5, h6⟩
    exact ⟨v1, v2, v3, v4, v5, v6, rfl, h1, h2, h3, h4, h5, h6⟩

private theorem evalList_7 {p : Prog} {env : Env} {e1 e2 e3 e4 e5 e6 e7 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4, e5, e6, e7] vs) :
    ∃ v1 v2 v3 v4 v5 v6 v7, vs = [v1, v2, v3, v4, v5, v6, v7] ∧ Eval p env e1 (Result.val v1) ∧
      Eval p env e2 (Result.val v2) ∧ Eval p env e3 (Result.val v3) ∧
      Eval p env e4 (Result.val v4) ∧ Eval p env e5 (Result.val v5) ∧
      Eval p env e6 (Result.val v6) ∧ Eval p env e7 (Result.val v7) := by
  cases h with | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_6 hr with ⟨v2, v3, v4, v5, v6, v7, rfl, h2, h3, h4, h5, h6, h7⟩
    exact ⟨v1, v2, v3, v4, v5, v6, v7, rfl, h1, h2, h3, h4, h5, h6, h7⟩

private theorem evalList_8 {p : Prog} {env : Env} {e1 e2 e3 e4 e5 e6 e7 e8 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4, e5, e6, e7, e8] vs) :
    ∃ v1 v2 v3 v4 v5 v6 v7 v8, vs = [v1, v2, v3, v4, v5, v6, v7, v8] ∧ Eval p env e1 (Result.val v1) ∧
      Eval p env e2 (Result.val v2) ∧ Eval p env e3 (Result.val v3) ∧
      Eval p env e4 (Result.val v4) ∧ Eval p env e5 (Result.val v5) ∧
      Eval p env e6 (Result.val v6) ∧ Eval p env e7 (Result.val v7) ∧
      Eval p env e8 (Result.val v8) := by
  cases h with | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_7 hr with ⟨v2, v3, v4, v5, v6, v7, v8, rfl, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem evalList_9 {p : Prog} {env : Env} {e1 e2 e3 e4 e5 e6 e7 e8 e9 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4, e5, e6, e7, e8, e9] vs) :
    ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, vs = [v1, v2, v3, v4, v5, v6, v7, v8, v9] ∧ Eval p env e1 (Result.val v1) ∧
      Eval p env e2 (Result.val v2) ∧ Eval p env e3 (Result.val v3) ∧
      Eval p env e4 (Result.val v4) ∧ Eval p env e5 (Result.val v5) ∧
      Eval p env e6 (Result.val v6) ∧ Eval p env e7 (Result.val v7) ∧
      Eval p env e8 (Result.val v8) ∧ Eval p env e9 (Result.val v9) := by
  cases h with | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_8 hr with ⟨v2, v3, v4, v5, v6, v7, v8, v9, rfl, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem match_con_inv {p : Prog} {env : Env} {v : Val}
    {tag : String} {vars : List String} {body : Expr} {rest : List Clause} {r : Result}
    (h : MatchClause p env v (Clause.con tag vars body :: rest) r) :
    (∃ vargs, v = Val.con tag vargs ∧ vars.length = vargs.length ∧
      Eval p (List.zip vars vargs ++ env) body r) ∨
    ((∀ vargs, v = Val.con tag vargs → vars.length ≠ vargs.length) ∧
      MatchClause p env v rest r) := by
  cases h with
  | conHit _ _ _ _ _ _ vargs _ hv hlen hb => exact Or.inl ⟨vargs, hv, hlen, hb⟩
  | conMiss _ _ _ _ _ _ _ hne hrest => exact Or.inr ⟨hne, hrest⟩

private theorem match_bool_inv {p : Prog} {env : Env} {v : Val} {bt bf : Expr} {r : Result}
    (h : MatchClause p env v [Clause.con "True" [] bt, Clause.con "False" [] bf] r) :
    (v = Val.con "True" [] ∧ Eval p env bt r) ∨
    (v = Val.con "False" [] ∧ Eval p env bf r) := by
  rcases match_con_inv h with ⟨vs, hv, hlen, hb⟩ | ⟨_, hrest⟩
  · cases vs with | nil => exact Or.inl ⟨hv, hb⟩ | cons _ _ => cases hlen
  · rcases match_con_inv hrest with ⟨vs, hv, hlen, hb⟩ | ⟨_, hnil⟩
    · cases vs with | nil => exact Or.inr ⟨hv, hb⟩ | cons _ _ => cases hlen
    · cases hnil

mutual
  private theorem valEq_true_eq : ∀ a b : Val, valEq a b = some true → a = b
    | Val.int x, Val.int y, h => by simp [valEq] at h; rw [h]
    | Val.con t1 a1, Val.con t2 a2, h => by
      simp only [valEq] at h
      split at h
      · cases h
      · rename_i hnot
        have ht : t1 = t2 := by
          cases h1 : (t1 == t2) with
          | true => exact eq_of_beq h1
          | false => simp [bne, h1] at hnot
        rw [ht, valListEq_true_eq a1 a2 h]
    | Val.int _, Val.con _ _, h => by simp [valEq] at h
    | Val.int _, Val.closure _ _ _, h => by simp [valEq] at h
    | Val.con _ _, Val.int _, h => by simp [valEq] at h
    | Val.con _ _, Val.closure _ _ _, h => by simp [valEq] at h
    | Val.closure _ _ _, _, h => by simp [valEq] at h

  private theorem valListEq_true_eq : ∀ xs ys : List Val, valListEq xs ys = some true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [valListEq] at h
      cases hxy : valEq x y with
      | none => rw [hxy] at h; cases h
      | some b =>
        cases b with
        | false => rw [hxy] at h; cases h
        | true => rw [hxy] at h; rw [valEq_true_eq x y hxy, valListEq_true_eq xs ys h]
    | [], _ :: _, h => by simp [valListEq] at h
    | _ :: _, [], h => by simp [valListEq] at h
end

mutual
  private theorem valEq_false_ne : ∀ a b : Val, valEq a b = some false → a ≠ b
    | Val.int x, Val.int y, h => by simp [valEq] at h; intro he; injection he with hxy; exact h hxy
    | Val.con t1 a1, Val.con t2 a2, h => by
      intro he; injection he with ht ha; subst ht; subst ha
      simp [valEq] at h
      exact valListEq_false_ne a1 a1 h rfl
    | Val.int _, Val.con _ _, _ => fun h => by cases h
    | Val.int _, Val.closure _ _ _, _ => fun h => by cases h
    | Val.con _ _, Val.int _, _ => fun h => by cases h
    | Val.con _ _, Val.closure _ _ _, _ => fun h => by cases h
    | Val.closure _ _ _, _, h => by simp [valEq] at h

  private theorem valListEq_false_ne : ∀ xs ys : List Val, valListEq xs ys = some false → xs ≠ ys
    | [], [], h => by simp [valListEq] at h
    | x :: xs, y :: ys, h => by
      intro he; injection he with hxy htl; subst hxy; subst htl
      simp only [valListEq] at h
      cases hxx : valEq x x with
      | none => rw [hxx] at h; cases h
      | some b =>
        cases b with
        | false => exact valEq_false_ne x x hxx rfl
        | true => rw [hxx] at h; exact valListEq_false_ne xs xs h rfl
    | [], _ :: _, _ => fun h => by cases h
    | _ :: _, [], _ => fun h => by cases h
end

private theorem eval_prim_eq_true {a b : Val}
    (h : evalPrim "equal" [a, b] = Result.val (Val.con "True" [])) : a = b := by
  simp only [evalPrim] at h
  cases hv : valEq a b with
  | none => rw [hv] at h; simp [typeError] at h
  | some b' =>
    cases b' with
    | false => rw [hv] at h; simp [boolVal] at h
    | true => exact valEq_true_eq a b hv

private theorem eval_prim_equal_inv {a b r : Val}
    (h : evalPrim "equal" [a, b] = Result.val r) :
    (r = Val.con "True" [] ∧ a = b) ∨ (r = Val.con "False" [] ∧ a ≠ b) := by
  simp only [evalPrim] at h
  cases hv : valEq a b with
  | none => rw [hv] at h; simp [typeError] at h
  | some b' =>
    cases b' with
    | false => rw [hv] at h; simp [boolVal] at h; exact Or.inr ⟨h.symm, valEq_false_ne a b hv⟩
    | true => rw [hv] at h; simp [boolVal] at h; exact Or.inl ⟨h.symm, valEq_true_eq a b hv⟩

private theorem eval_prim_intEq_inv {a b r : Val}
    (h : evalPrim "=" [a, b] = Result.val r) :
    ∃ x y : Int, a = Val.int x ∧ b = Val.int y ∧
      ((r = Val.con "True" [] ∧ x = y) ∨ (r = Val.con "False" [] ∧ x ≠ y)) := by
  cases a with
  | int x =>
    cases b with
    | int y =>
      simp only [evalPrim, boolVal] at h
      by_cases hxy : x = y
      · simp [hxy] at h; exact ⟨x, y, rfl, rfl, Or.inl ⟨h.symm, hxy⟩⟩
      · have hb : (x == y) = false := beq_false_of_ne hxy
        rw [hb] at h; simp at h; exact ⟨x, y, rfl, rfl, Or.inr ⟨h.symm, hxy⟩⟩
    | con _ _ => simp [evalPrim, typeError] at h
    | closure _ _ _ => simp [evalPrim, typeError] at h
  | con _ _ => simp [evalPrim, typeError] at h
  | closure _ _ _ => simp [evalPrim, typeError] at h

private theorem eval_prim_intLt_inv {a b r : Val}
    (h : evalPrim "<" [a, b] = Result.val r) :
    ∃ x y : Int, a = Val.int x ∧ b = Val.int y ∧
      ((r = Val.con "True" [] ∧ x < y) ∨ (r = Val.con "False" [] ∧ ¬ (x < y))) := by
  cases a with
  | int x =>
    cases b with
    | int y =>
      simp only [evalPrim, boolVal] at h
      by_cases hxy : x < y
      · simp [hxy] at h; exact ⟨x, y, rfl, rfl, Or.inl ⟨h.symm, hxy⟩⟩
      · simp [hxy] at h; exact ⟨x, y, rfl, rfl, Or.inr ⟨h.symm, hxy⟩⟩
    | con _ _ => simp [evalPrim, typeError] at h
    | closure _ _ _ => simp [evalPrim, typeError] at h
  | con _ _ => simp [evalPrim, typeError] at h
  | closure _ _ _ => simp [evalPrim, typeError] at h

private theorem eval_prim_add_inv {a b r : Val}
    (h : evalPrim "+" [a, b] = Result.val r) :
    ∃ x y : Int, a = Val.int x ∧ b = Val.int y ∧ r = Val.int (x + y) := by
  cases a with
  | int x =>
    cases b with
    | int y => simp [evalPrim] at h; exact ⟨x, y, rfl, rfl, h.symm⟩
    | con _ _ => simp [evalPrim, typeError] at h
    | closure _ _ _ => simp [evalPrim, typeError] at h
  | con _ _ => simp [evalPrim, typeError] at h
  | closure _ _ _ => simp [evalPrim, typeError] at h

private theorem eval_prim_sub_inv {a b r : Val}
    (h : evalPrim "-" [a, b] = Result.val r) :
    ∃ x y : Int, a = Val.int x ∧ b = Val.int y ∧ r = Val.int (x - y) := by
  cases a with
  | int x =>
    cases b with
    | int y => simp [evalPrim] at h; exact ⟨x, y, rfl, rfl, h.symm⟩
    | con _ _ => simp [evalPrim, typeError] at h
    | closure _ _ _ => simp [evalPrim, typeError] at h
  | con _ _ => simp [evalPrim, typeError] at h
  | closure _ _ _ => simp [evalPrim, typeError] at h

private theorem eval_prim_intp_inv {a r : Val}
    (h : evalPrim "int?" [a] = Result.val r) :
    (r = Val.con "True" [] ∧ ∃ k : Int, a = Val.int k) ∨
    (r = Val.con "False" [] ∧ ∀ k : Int, a ≠ Val.int k) := by
  cases a with
  | int k => simp [evalPrim] at h; exact Or.inl ⟨h.symm, k, rfl⟩
  | con _ _ => simp [evalPrim] at h; exact Or.inr ⟨h.symm, fun _ he => by cases he⟩
  | closure _ _ _ => simp [evalPrim] at h; exact Or.inr ⟨h.symm, fun _ he => by cases he⟩

/-! ### 3. KC List encoding, `IndSem`, and `IndProg` -/

/-- Encode a Lean list of KC values as a KC `Nil`/`Cons` list. -/
def encodeList : List Val → Val
  | [] => Val.con "Nil" []
  | x :: xs => Val.con "Cons" [x, encodeList xs]

private theorem encodeList_inj : ∀ {xs ys : List Val}, encodeList xs = encodeList ys → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp [encodeList] at h; rcases h with ⟨rfl, ht⟩; rw [encodeList_inj ht]
  | [], _ :: _, h => by simp [encodeList] at h
  | _ :: _, [], h => by simp [encodeList] at h

/-- Semantic interface for the separately proved kernel layers used by
    `kernel/inductive.kc` (`O-CORE`, `O-LVL-1/2`, `O-ENV-1`, `O-DECL-1`,
    `O-LIT-1`, `O-NEST-1`). -/
structure IndSem (p : Prog) where
  /-- Typing judgment `E; Δ; Γ ⊢ e : T` (`O-INF-1`). -/
  HasType : Val → Val → Val → Val → Val → Prop
  /-- Definitional equality `E; Δ; Γ ⊢ a ≡ b` (`O-CONV-1` / `O-RED-1`). -/
  DefEq : Val → Val → Val → Val → Val → Prop
  /-- Universe level equivalence `l1 == l2` (`O-LVL-1`). -/
  LevelEquiv : Val → Val → Prop
  /-- Universe level inequality `l1 ≤ l2` (`O-LVL-1`). -/
  LevelLeq : Val → Val → Prop
  /-- Universe level instantiation (`O-LVL-2`). -/
  LevelInst : Val → Val → Val → Prop
  /-- Valid Lean structured name (`O-ENV-1`, `MName`). -/
  IsName : Val → Prop
  /-- Well-formed environment invariant ENC-5/ENC-6 (`O-ENV-1`). -/
  EnvOk : Val → Prop
  /-- Environment lookup (`O-ENV-1`). -/
  EnvLookup : Val → Val → Option Val → Prop
  /-- Environment insertion preserving ENC-5 (`O-ENV-1`). -/
  EnvInsert : Val → Val → Val → Val → Prop
  /-- Valid universe parameter list (`O-DECL-1`, D-UPARAMS). -/
  UparamsOk : Val → Prop
  /-- Closed expression (`O-DECL-1`, D-CLOSED). -/
  Closed : Val → Prop
  /-- Transitive strictly-sorted axiom set (`O-DECL-1`, ENC-7). -/
  AxiomsOf : Val → Val → Val → Prop
  /-- Nested inductive translation (`O-NEST-1`). -/
  NestedTranslate : Val → Val → Val → Val → Option Val → Prop
  /-- Freshness of nested auxiliary recursor names (`O-NEST-1`). -/
  NestedFresh : Val → Val → Val → Int → Prop
  /-- Post-translation finalization of nested blocks (`O-NEST-1`). -/
  FinishNested : Val → Val → Val → Val → Val → Val → Val → Val → Val → Prop
  -- Connection of `KCIndSlice` level/env functions to `IndSem`
  levelEquivSound : ∀ {a b},
      Eval p [("a", a), ("b", b)] fn_level_equiv.body (Result.val (Val.con "True" [])) →
      LevelEquiv a b
  levelLeqSound : ∀ {a b},
      Eval p [("a", a), ("b", b)] fn_level_lt_eq.body (Result.val (Val.con "True" [])) →
      LevelLeq a b
  levelInstSound : ∀ {l sub r},
      Eval p [("l", l), ("subst", sub)] fn_level_instantiate.body (Result.val r) →
      LevelInst l sub r
  envLookupNone : ∀ {E n},
      Eval p [("env", E), ("name", n)] fn_env_lookup.body (Result.val (Val.con "None" [])) →
      EnvLookup E n none
  envLookupSome : ∀ {E n c},
      Eval p [("env", E), ("name", n)] fn_env_lookup.body (Result.val (Val.con "Some" [c])) →
      EnvLookup E n (some c)
  envInsertSound : ∀ {E n c E'},
      EnvOk E → IsName n →
      Eval p [("env", E), ("name", n), ("c", c)] fn_env_insert.body (Result.val E') →
      EnvOk E' ∧ EnvInsert E n c E'
  recNameIsName : ∀ {n}, IsName n →
      IsName (Val.con "Str" [n, Val.con "Cons" [Val.int 114, Val.con "Cons" [Val.int 101, Val.con "Cons" [Val.int 99, Val.con "Nil" []]]]])
  nestedTranslateNames : ∀ {E us np tsL sp origs auxes ttypes bodies tsL'},
      (∀ t ∈ tsL, ∀ tn tty cs, t = Val.con "IndType" [tn, tty, cs] →
        IsName tn ∧ ∀ csL, cs = encodeList csL → ∀ c ∈ csL, ∀ cn cty, c = Val.con "IndCtor" [cn, cty] → IsName cn) →
      NestedTranslate E us np (encodeList tsL) (some (Val.con "Translation" [sp, origs, auxes, ttypes, bodies])) →
      ttypes = encodeList tsL' →
      (∀ t ∈ tsL', ∀ tn tty cs, t = Val.con "IndType" [tn, tty, cs] →
        IsName tn ∧ ∀ csL, cs = encodeList csL → ∀ c ∈ csL, ∀ cn cty, c = Val.con "IndCtor" [cn, cty] → IsName cn)

/-- All type and constructor names in an inductive declaration block satisfy `S.IsName`. -/
def BlockNamesOk {p : Prog} (S : IndSem p) (tsL : List Val) : Prop :=
  ∀ t ∈ tsL, ∀ tn tty cs, t = Val.con "IndType" [tn, tty, cs] →
    S.IsName tn ∧ ∀ csL, cs = encodeList csL → ∀ c ∈ csL, ∀ cn cty, c = Val.con "IndCtor" [cn, cty] → S.IsName cn

/-- Every `TypeInfo` in `ts` has a name satisfying `S.IsName`. -/
def TypeInfosNamesOk {p : Prog} (S : IndSem p) (ts : Val) : Prop :=
  ∃ tsL, ts = encodeList tsL ∧
    ∀ t ∈ tsL, ∀ tn ty tele nidx cs, t = Val.con "TypeInfo" [tn, ty, tele, nidx, cs] → S.IsName tn

/-- Every `CtorInfo` in `cs` has a name satisfying `S.IsName`. -/
def CtorInfosNamesOk {p : Prog} (S : IndSem p) (cs : Val) : Prop :=
  ∃ csL, cs = encodeList csL ∧
    ∀ c ∈ csL, ∀ cn ty o ci ct nf lv po idx,
      c = Val.con "CtorInfo" [cn, ty, o, ci, ct, nf, lv, po, idx] → S.IsName cn

/-- Every generated recursor `GenRec` in `gens` has a constant name satisfying `S.IsName`. -/
def GensNamesOk {p : Prog} (S : IndSem p) (gens : Val) : Prop :=
  ∃ gensL, gens = encodeList gensL ∧
    ∀ g ∈ gensL, ∀ c rts rn k us ty v ht hint ax ok,
      g = Val.con "GenRec" [c, rts] →
      c = Val.con "Constant" [rn, k, us, ty, v, ht, hint, ax, ok] → S.IsName rn

/-- Modular program interface for any KC program `p` extending `KCIndSlice`
    with the separately discharged external modules (`O-CORE`, `O-DECL-1`,
    `O-LIT-1`, `O-NEST-1`). -/
structure IndProg (p : Prog) (S : IndSem p) : Prop where
  l_not                   : lookupProg p "not" = some fn_not
  l_length                : lookupProg p "length" = some fn_length
  l_list_p                : lookupProg p "list?" = some fn_list_p
  l_member_p              : lookupProg p "member?" = some fn_member_p
  l_distinct_p            : lookupProg p "distinct?" = some fn_distinct_p
  l_all_p                 : lookupProg p "all?" = some fn_all_p
  l_nth                   : lookupProg p "nth" = some fn_nth
  l_take                  : lookupProg p "take" = some fn_take
  l_drop                  : lookupProg p "drop" = some fn_drop
  l_append                : lookupProg p "append" = some fn_append
  l_reverse               : lookupProg p "reverse" = some fn_reverse
  l_reverse_onto          : lookupProg p "reverse-onto" = some fn_reverse_onto
  l_position              : lookupProg p "position" = some fn_position
  l_position_from         : lookupProg p "position-from" = some fn_position_from
  l_zip_pairs             : lookupProg p "zip-pairs" = some fn_zip_pairs
  l_name_p                : lookupProg p "name?" = some fn_name_p
  l_level_equiv           : lookupProg p "level-equiv" = some fn_level_equiv
  l_level_lt_eq           : lookupProg p "level<=" = some fn_level_lt_eq
  l_level_instantiate     : lookupProg p "level-instantiate" = some fn_level_instantiate
  l_app_head              : lookupProg p "app-head" = some fn_app_head
  l_app_args              : lookupProg p "app-args" = some fn_app_args
  l_apply_args            : lookupProg p "apply-args" = some fn_apply_args
  l_fvar_range            : lookupProg p "fvar-range" = some fn_fvar_range
  l_mentions_p            : lookupProg p "mentions?" = some fn_mentions_p
  l_open_body             : lookupProg p "open-body" = some fn_open_body
  l_abstract              : lookupProg p "abstract" = some fn_abstract
  l_empty_context         : lookupProg p "empty-context" = some fn_empty_context
  l_scope_env             : lookupProg p "scope-env" = some fn_scope_env
  l_scope_ctx             : lookupProg p "scope-ctx" = some fn_scope_ctx
  l_scope_depth           : lookupProg p "scope-depth" = some fn_scope_depth
  l_scope_push            : lookupProg p "scope-push" = some fn_scope_push
  l_scope_local           : lookupProg p "scope-local" = some fn_scope_local
  l_local_type            : lookupProg p "local-type" = some fn_local_type
  l_push_locals           : lookupProg p "push-locals" = some fn_push_locals
  l_open_pis              : lookupProg p "open-pis" = some fn_open_pis
  l_close_pis             : lookupProg p "close-pis" = some fn_close_pis
  l_close_lams            : lookupProg p "close-lams" = some fn_close_lams
  l_close_binders         : lookupProg p "close-binders" = some fn_close_binders
  l_env_lookup            : lookupProg p "env-lookup" = some fn_env_lookup
  l_env_insert            : lookupProg p "env-insert" = some fn_env_insert
  l_lookup_kind           : lookupProg p "lookup-kind" = some fn_lookup_kind
  l_constant_name         : lookupProg p "constant-name" = some fn_constant_name
  l_constant_kind         : lookupProg p "constant-kind" = some fn_constant_kind
  l_constant_uparams      : lookupProg p "constant-uparams" = some fn_constant_uparams
  l_constant_type         : lookupProg p "constant-type" = some fn_constant_type
  l_projectable_p         : lookupProg p "projectable?" = some fn_projectable_p
  l_structure_like_p      : lookupProg p "structure-like?" = some fn_structure_like_p
  l_ctor_num_fields       : lookupProg p "ctor-num-fields" = some fn_ctor_num_fields
  l_inductive_prop_p      : lookupProg p "inductive-prop?" = some fn_inductive_prop_p
  l_check_inductive       : lookupProg p "check-inductive" = some fn_check_inductive
  l_check_block           : lookupProg p "check-block" = some fn_check_block
  l_rec_name              : lookupProg p "rec-name" = some fn_rec_name
  l_map_rec_names         : lookupProg p "map-rec-names" = some fn_map_rec_names
  l_type_names            : lookupProg p "type-names" = some fn_type_names
  l_ctor_names            : lookupProg p "ctor-names" = some fn_ctor_names
  l_ctor_names_of_types   : lookupProg p "ctor-names-of-types" = some fn_ctor_names_of_types
  l_check_block_fresh     : lookupProg p "check-block-fresh" = some fn_check_block_fresh
  l_check_num_params      : lookupProg p "check-num-params" = some fn_check_num_params
  l_check_block_closed    : lookupProg p "check-block-closed" = some fn_check_block_closed
  l_check_ctors_closed    : lookupProg p "check-ctors-closed" = some fn_check_ctors_closed
  l_check_types           : lookupProg p "check-types" = some fn_check_types
  l_check_more_types      : lookupProg p "check-more-types" = some fn_check_more_types
  l_check_type            : lookupProg p "check-type" = some fn_check_type
  l_open_params           : lookupProg p "open-params" = some fn_open_params
  l_open_indices          : lookupProg p "open-indices" = some fn_open_indices
  l_stage_types           : lookupProg p "stage-types" = some fn_stage_types
  l_stage_type_list       : lookupProg p "stage-type-list" = some fn_stage_type_list
  l_stage_ctors           : lookupProg p "stage-ctors" = some fn_stage_ctors
  l_stage_ctor_list       : lookupProg p "stage-ctor-list" = some fn_stage_ctor_list
  l_stage_recs            : lookupProg p "stage-recs" = some fn_stage_recs
  l_with_ctors            : lookupProg p "with-ctors" = some fn_with_ctors
  l_block_axioms          : lookupProg p "block-axioms" = some fn_block_axioms
  l_check_ctors           : lookupProg p "check-ctors" = some fn_check_ctors
  l_check_type_ctors      : lookupProg p "check-type-ctors" = some fn_check_type_ctors
  l_check_ctor_list       : lookupProg p "check-ctor-list" = some fn_check_ctor_list
  l_check_ctor            : lookupProg p "check-ctor" = some fn_check_ctor
  l_ctor_params           : lookupProg p "ctor-params" = some fn_ctor_params
  l_ctor_fields           : lookupProg p "ctor-fields" = some fn_ctor_fields
  l_positivity            : lookupProg p "positivity" = some fn_positivity
  l_nested_p              : lookupProg p "nested?" = some fn_nested_p
  l_block_occurrence      : lookupProg p "block-occurrence" = some fn_block_occurrence
  l_type_nindices         : lookupProg p "type-nindices" = some fn_type_nindices
  l_params_as_levels      : lookupProg p "params-as-levels" = some fn_params_as_levels
  l_check_result          : lookupProg p "check-result" = some fn_check_result
  l_block_rec_p           : lookupProg p "block-rec?" = some fn_block_rec_p
  l_block_reflexive_p     : lookupProg p "block-reflexive?" = some fn_block_reflexive_p
  l_large_elim_p          : lookupProg p "large-elim?" = some fn_large_elim_p
  l_fields_elim_ok_p      : lookupProg p "fields-elim-ok?" = some fn_fields_elim_ok_p
  l_fields_elim_ok_from_p : lookupProg p "fields-elim-ok-from?" = some fn_fields_elim_ok_from_p
  l_k_like_p              : lookupProg p "k-like?" = some fn_k_like_p
  l_elim_name             : lookupProg p "elim-name" = some fn_elim_name
  l_claimed_elim_name     : lookupProg p "claimed-elim-name" = some fn_claimed_elim_name
  l_fresh_uparam          : lookupProg p "fresh-uparam" = some fn_fresh_uparam
  l_fresh_uparam_from     : lookupProg p "fresh-uparam-from" = some fn_fresh_uparam_from
  l_generate_recursors    : lookupProg p "generate-recursors" = some fn_generate_recursors
  l_gen_recs              : lookupProg p "gen-recs" = some fn_gen_recs
  l_gen_rec               : lookupProg p "gen-rec" = some fn_gen_rec
  l_self_check            : lookupProg p "self-check" = some fn_self_check
  l_rules_typed_p         : lookupProg p "rules-typed?" = some fn_rules_typed_p
  l_compare_claims        : lookupProg p "compare-claims" = some fn_compare_claims
  l_claim_eq              : lookupProg p "claim=" = some fn_claim_eq
  l_compare_types         : lookupProg p "compare-types" = some fn_compare_types
  l_compare_type_list     : lookupProg p "compare-type-list" = some fn_compare_type_list
  l_checks                : lookupProg p "checks" = some fn_checks
  l_compare_ctors         : lookupProg p "compare-ctors" = some fn_compare_ctors
  l_ctor_claim_names      : lookupProg p "ctor-claim-names" = some fn_ctor_claim_names
  l_find_ctor_info        : lookupProg p "find-ctor-info" = some fn_find_ctor_info
  l_compare_ctor_list     : lookupProg p "compare-ctor-list" = some fn_compare_ctor_list
  l_compare_recs          : lookupProg p "compare-recs" = some fn_compare_recs
  l_compare_gens          : lookupProg p "compare-gens" = some fn_compare_gens
  l_rec_claims_named      : lookupProg p "rec-claims-named" = some fn_rec_claims_named
  l_compare_rec           : lookupProg p "compare-rec" = some fn_compare_rec
  l_compare_rules         : lookupProg p "compare-rules" = some fn_compare_rules
  l_claimed_expr_eq       : lookupProg p "claimed-expr=" = some fn_claimed_expr_eq
  l_ctor_fields_for       : lookupProg p "ctor-fields-for" = some fn_ctor_fields_for
  l_check_ctor_for        : lookupProg p "check-ctor-for" = some fn_check_ctor_for
  l_check_ctor_list_for   : lookupProg p "check-ctor-list-for" = some fn_check_ctor_list_for
  l_check_type_ctors_for  : lookupProg p "check-type-ctors-for" = some fn_check_type_ctors_for
  l_check_ctors_for       : lookupProg p "check-ctors-for" = some fn_check_ctors_for
  l_generate_recursors_for : lookupProg p "generate-recursors-for" = some fn_generate_recursors_for
  l_gen_recs_for          : lookupProg p "gen-recs-for" = some fn_gen_recs_for
  l_gen_rec_for           : lookupProg p "gen-rec-for" = some fn_gen_rec_for
  l_block_level           : lookupProg p "block-level" = some fn_block_level
  l_block_impredicative32_p : lookupProg p "block-impredicative32?" = some fn_block_impredicative32_p
  l_block_large32_p       : lookupProg p "block-large32?" = some fn_block_large32_p
  l_block_k32_p           : lookupProg p "block-k32?" = some fn_block_k32_p
  l_validate_flags32      : lookupProg p "validate-flags32" = some fn_validate_flags32
  l_ctors_of              : lookupProg p "ctors-of" = some fn_ctors_of
  -- Modular contracts for external modules (O-CORE, O-DECL-1, O-LIT-1, O-NEST-1)
  seqSound : ∀ {a b r d},
      lookupProg p "seq" = some d → d.params.length = 2 →
      Eval p (List.zip d.params [a, b]) d.body (Result.val r) → r = b
  whnfSound : ∀ {E Δ Γ e w d},
      lookupProg p "whnf" = some d → d.params.length = 2 →
      Eval p (List.zip d.params [Val.con "Scope" [E, Δ, Γ], e]) d.body (Result.val w) →
      S.DefEq E Δ Γ e w
  defeqSound : ∀ {E Δ Γ a b d},
      lookupProg p "defeq" = some d → d.params.length = 3 →
      Eval p (List.zip d.params [Val.con "Scope" [E, Δ, Γ], a, b]) d.body (Result.val (Val.con "True" [])) →
      S.DefEq E Δ Γ a b
  inferSound : ∀ {E Δ Γ e T d},
      lookupProg p "infer" = some d → d.params.length = 2 →
      Eval p (List.zip d.params [Val.con "Scope" [E, Δ, Γ], e]) d.body (Result.val T) →
      S.HasType E Δ Γ e T
  ensureSortSound : ∀ {E Δ Γ ty u d},
      lookupProg p "ensure-sort" = some d → d.params.length = 2 →
      Eval p (List.zip d.params [Val.con "Scope" [E, Δ, Γ], ty]) d.body (Result.val u) →
      S.DefEq E Δ Γ ty (Val.con "Sort" [u])
  checkUparamsSound : ∀ {us r d},
      lookupProg p "check-uparams" = some d → d.params.length = 1 →
      Eval p (List.zip d.params [us]) d.body (Result.val r) →
      S.UparamsOk us
  checkClosedSound : ∀ {e r d},
      lookupProg p "check-closed" = some d → d.params.length = 1 →
      Eval p (List.zip d.params [e]) d.body (Result.val r) →
      S.Closed e
  allowedAssumptionsSound : ∀ {E axs r d},
      lookupProg p "allowed-assumptions" = some d → d.params.length = 2 →
      Eval p (List.zip d.params [E, axs]) d.body (Result.val r) →
      S.AxiomsOf E axs r
  nestedTranslateNone : ∀ {E us np types d},
      lookupProg p "nested-translate" = some d → d.params.length = 4 →
      Eval p (List.zip d.params [E, us, np, types]) d.body (Result.val (Val.con "None" [])) →
      S.NestedTranslate E us np types none
  nestedTranslateSome : ∀ {E us np types tr d},
      lookupProg p "nested-translate" = some d → d.params.length = 4 →
      Eval p (List.zip d.params [E, us, np, types]) d.body (Result.val (Val.con "Some" [tr])) →
      S.NestedTranslate E us np types (some tr)
  checkNestedFreshSound : ∀ {E tr allNames k r d},
      lookupProg p "check-nested-fresh" = some d → d.params.length = 4 →
      Eval p (List.zip d.params [E, tr, allNames, Val.int k]) d.body (Result.val r) →
      S.NestedFresh E tr allNames k
  finishNestedSound : ∀ {E tr blk gens isRec isRefl k claims res d},
      lookupProg p "finish-nested" = some d → d.params.length = 8 →
      Eval p (List.zip d.params [E, tr, blk, gens, isRec, isRefl, k, claims]) d.body (Result.val res) →
      S.FinishNested E tr blk gens isRec isRefl k claims res

/-- `Lean4Lisp.Kernel.prog` (KCIndSlice) satisfies `IndProg` for every `S : IndSem prog`. -/
theorem indProg_KCIndSlice (S : IndSem prog) : IndProg prog S where
  l_not                   := lookup_not
  l_length                := lookup_length
  l_list_p                := lookup_list_p
  l_member_p              := lookup_member_p
  l_distinct_p            := lookup_distinct_p
  l_all_p                 := lookup_all_p
  l_nth                   := lookup_nth
  l_take                  := lookup_take
  l_drop                  := lookup_drop
  l_append                := lookup_append
  l_reverse               := lookup_reverse
  l_reverse_onto          := lookup_reverse_onto
  l_position              := lookup_position
  l_position_from         := lookup_position_from
  l_zip_pairs             := lookup_zip_pairs
  l_name_p                := lookup_name_p
  l_level_equiv           := lookup_level_equiv
  l_level_lt_eq           := lookup_level_lt_eq
  l_level_instantiate     := lookup_level_instantiate
  l_app_head              := lookup_app_head
  l_app_args              := lookup_app_args
  l_apply_args            := lookup_apply_args
  l_fvar_range            := lookup_fvar_range
  l_mentions_p            := lookup_mentions_p
  l_open_body             := lookup_open_body
  l_abstract              := lookup_abstract
  l_empty_context         := lookup_empty_context
  l_scope_env             := lookup_scope_env
  l_scope_ctx             := lookup_scope_ctx
  l_scope_depth           := lookup_scope_depth
  l_scope_push            := lookup_scope_push
  l_scope_local           := lookup_scope_local
  l_local_type            := lookup_local_type
  l_push_locals           := lookup_push_locals
  l_open_pis              := lookup_open_pis
  l_close_pis             := lookup_close_pis
  l_close_lams            := lookup_close_lams
  l_close_binders         := lookup_close_binders
  l_env_lookup            := lookup_env_lookup
  l_env_insert            := lookup_env_insert
  l_lookup_kind           := lookup_lookup_kind
  l_constant_name         := lookup_constant_name
  l_constant_kind         := lookup_constant_kind
  l_constant_uparams      := lookup_constant_uparams
  l_constant_type         := lookup_constant_type
  l_projectable_p         := lookup_projectable_p
  l_structure_like_p      := lookup_structure_like_p
  l_ctor_num_fields       := lookup_ctor_num_fields
  l_inductive_prop_p      := lookup_inductive_prop_p
  l_check_inductive       := lookup_check_inductive
  l_check_block           := lookup_check_block
  l_rec_name              := lookup_rec_name
  l_map_rec_names         := lookup_map_rec_names
  l_type_names            := lookup_type_names
  l_ctor_names            := lookup_ctor_names
  l_ctor_names_of_types   := lookup_ctor_names_of_types
  l_check_block_fresh     := lookup_check_block_fresh
  l_check_num_params      := lookup_check_num_params
  l_check_block_closed    := lookup_check_block_closed
  l_check_ctors_closed    := lookup_check_ctors_closed
  l_check_types           := lookup_check_types
  l_check_more_types      := lookup_check_more_types
  l_check_type            := lookup_check_type
  l_open_params           := lookup_open_params
  l_open_indices          := lookup_open_indices
  l_stage_types           := lookup_stage_types
  l_stage_type_list       := lookup_stage_type_list
  l_stage_ctors           := lookup_stage_ctors
  l_stage_ctor_list       := lookup_stage_ctor_list
  l_stage_recs            := lookup_stage_recs
  l_with_ctors            := lookup_with_ctors
  l_block_axioms          := lookup_block_axioms
  l_check_ctors           := lookup_check_ctors
  l_check_type_ctors      := lookup_check_type_ctors
  l_check_ctor_list       := lookup_check_ctor_list
  l_check_ctor            := lookup_check_ctor
  l_ctor_params           := lookup_ctor_params
  l_ctor_fields           := lookup_ctor_fields
  l_positivity            := lookup_positivity
  l_nested_p              := lookup_nested_p
  l_block_occurrence      := lookup_block_occurrence
  l_type_nindices         := lookup_type_nindices
  l_params_as_levels      := lookup_params_as_levels
  l_check_result          := lookup_check_result
  l_block_rec_p           := lookup_block_rec_p
  l_block_reflexive_p     := lookup_block_reflexive_p
  l_large_elim_p          := lookup_large_elim_p
  l_fields_elim_ok_p      := lookup_fields_elim_ok_p
  l_fields_elim_ok_from_p := lookup_fields_elim_ok_from_p
  l_k_like_p              := lookup_k_like_p
  l_elim_name             := lookup_elim_name
  l_claimed_elim_name     := lookup_claimed_elim_name
  l_fresh_uparam          := lookup_fresh_uparam
  l_fresh_uparam_from     := lookup_fresh_uparam_from
  l_generate_recursors    := lookup_generate_recursors
  l_gen_recs              := lookup_gen_recs
  l_gen_rec               := lookup_gen_rec
  l_self_check            := lookup_self_check
  l_rules_typed_p         := lookup_rules_typed_p
  l_compare_claims        := lookup_compare_claims
  l_claim_eq              := lookup_claim_eq
  l_compare_types         := lookup_compare_types
  l_compare_type_list     := lookup_compare_type_list
  l_checks                := lookup_checks
  l_compare_ctors         := lookup_compare_ctors
  l_ctor_claim_names      := lookup_ctor_claim_names
  l_find_ctor_info        := lookup_find_ctor_info
  l_compare_ctor_list     := lookup_compare_ctor_list
  l_compare_recs          := lookup_compare_recs
  l_compare_gens          := lookup_compare_gens
  l_rec_claims_named      := lookup_rec_claims_named
  l_compare_rec           := lookup_compare_rec
  l_compare_rules         := lookup_compare_rules
  l_claimed_expr_eq       := lookup_claimed_expr_eq
  l_ctor_fields_for       := lookup_ctor_fields_for
  l_check_ctor_for        := lookup_check_ctor_for
  l_check_ctor_list_for   := lookup_check_ctor_list_for
  l_check_type_ctors_for  := lookup_check_type_ctors_for
  l_check_ctors_for       := lookup_check_ctors_for
  l_generate_recursors_for := lookup_generate_recursors_for
  l_gen_recs_for          := lookup_gen_recs_for
  l_gen_rec_for           := lookup_gen_rec_for
  l_block_level           := lookup_block_level
  l_block_impredicative32_p := lookup_block_impredicative32_p
  l_block_large32_p       := lookup_block_large32_p
  l_block_k32_p           := lookup_block_k32_p
  l_validate_flags32      := lookup_validate_flags32
  l_ctors_of              := lookup_ctors_of
  seqSound                := fun hl => by rw [lookup_seq_none] at hl; cases hl
  whnfSound               := fun hl => by rw [lookup_whnf_none] at hl; cases hl
  defeqSound              := fun hl => by rw [lookup_defeq_none] at hl; cases hl
  inferSound              := fun hl => by rw [lookup_infer_none] at hl; cases hl
  ensureSortSound         := fun hl => by rw [lookup_ensure_sort_none] at hl; cases hl
  checkUparamsSound       := fun hl => by rw [lookup_check_uparams_none] at hl; cases hl
  checkClosedSound        := fun hl => by rw [lookup_check_closed_none] at hl; cases hl
  allowedAssumptionsSound := fun hl => by rw [lookup_allowed_assumptions_none] at hl; cases hl
  nestedTranslateNone     := fun hl => by rw [lookup_nested_translate_none] at hl; cases hl
  nestedTranslateSome     := fun hl => by rw [lookup_nested_translate_none] at hl; cases hl
  checkNestedFreshSound   := fun hl => by rw [lookup_check_nested_fresh_none] at hl; cases hl
  finishNestedSound       := fun hl => by rw [lookup_finish_nested_none] at hl; cases hl

/-! ### 4. Helper inversion lemmas for KC list/scope/constant primitives -/

private theorem eval_not_inv {p : Prog} {b r : Val}
    (h : Eval p [("b", b)] fn_not.body (Result.val r)) :
    (b = Val.con "True" [] ∧ r = Val.con "False" []) ∨
    (b = Val.con "False" [] ∧ r = Val.con "True" []) := by
  rcases eval_matchE_inv h with ⟨v, hv, hm⟩
  have hvb := eval_var_eq hv rfl; subst hvb
  rcases match_bool_inv hm with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · rcases eval_con_inv hb with ⟨vs, hvs, rfl⟩; rw [evalList_0 hvs]; exact Or.inl ⟨rfl, rfl⟩
  · rcases eval_con_inv hb with ⟨vs, hvs, rfl⟩; rw [evalList_0 hvs]; exact Or.inr ⟨rfl, rfl⟩

private theorem evalN_not_inv {p : Prog} {n : Nat} {b r : Val}
    (h : EvalN p n [("b", b)] fn_not.body (Result.val r)) :
    (b = Val.con "True" [] ∧ r = Val.con "False" []) ∨
    (b = Val.con "False" [] ∧ r = Val.con "True" []) := by
  exact eval_not_inv (evalN_to_eval h)

private theorem evalN_list_p_true {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {v : Val}, EvalN p n [("v", v)] fn_list_p.body (Result.val (Val.con "True" [])) →
    ∃ xs, v = encodeList xs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v h
    rcases evalN_matchE_inv h with ⟨m, vm, rfl, hvm, hm⟩
    obtain rfl := evalN_var_eq hvm rfl
    rcases matchN_con_inv hm with ⟨m', vs, rfl, hv, hlen, _⟩ | ⟨m', rfl, _, hm2⟩
    · cases vs with | nil => exact ⟨[], hv⟩ | cons _ _ => cases hlen
    · rcases matchN_con_inv hm2 with ⟨m'', vs, rfl, hv, hlen, hb⟩ | ⟨m'', rfl, _, hm3⟩
      · cases vs with
        | nil => cases hlen
        | cons x rest =>
          cases rest with
          | nil => cases hlen
          | cons t rest2 =>
            cases rest2 with
            | nil =>
              rcases evalN_global_inv hb with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
              rw [hp.l_list_p] at hlg; injection hlg with hdg; subst hdg
              rcases evalListN_1 hvsg with ⟨ma, va, _, rfl, hva⟩
              obtain rfl := evalN_var_eq hva rfl
              rcases ih mg (by omega) hbg with ⟨xs, rfl⟩
              exact ⟨x :: xs, hv⟩
            | cons _ _ => cases hlen
      · rcases matchN_default_inv hm3 with ⟨_, rfl, hb⟩
        rcases evalN_con_inv hb with ⟨_, _, _, _, hfalse⟩
        simp at hfalse

private theorem eval_list_p_true {p : Prog} {S : IndSem p} (hp : IndProg p S) {v : Val}
    (h : Eval p [("v", v)] fn_list_p.body (Result.val (Val.con "True" []))) :
    ∃ xs, v = encodeList xs := by
  rcases eval_to_evalN h with ⟨n, hn⟩
  exact evalN_list_p_true hp n hn

private theorem evalN_length_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {xs r : Val}, EvalN p n [("xs", xs)] fn_length.body (Result.val r) →
    ∃ vs, xs = encodeList vs ∧ r = Val.int vs.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs r h
    rcases evalN_matchE_inv h with ⟨m, vm, rfl, hvm, hm⟩
    obtain rfl := evalN_var_eq hvm rfl
    rcases matchN_con_inv hm with ⟨m', vs, rfl, hv, hlen, hb⟩ | ⟨m', rfl, _, hm2⟩
    · cases vs with
      | nil => exact ⟨[], hv, evalN_int_inv hb⟩
      | cons _ _ => cases hlen
    · rcases matchN_con_inv hm2 with ⟨m'', vs, rfl, hv, hlen, hb⟩ | ⟨_, rfl, _, hnil⟩
      · cases vs with
        | nil => cases hlen
        | cons hd tl =>
          cases tl with
          | nil => cases hlen
          | cons t tl2 =>
            cases tl2 with
            | nil =>
              rcases evalN_prim_inv hb with ⟨mp, vsp, rfl, hvsp, hprim⟩
              rcases evalListN_2 hvsp with ⟨m1, m2, v1, v2, _, hm2', rfl, h1, h2⟩
              obtain rfl := evalN_int_inv h1
              rcases evalN_global_inv h2 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
              rw [hp.l_length] at hlg; injection hlg with hdg; subst hdg
              rcases evalListN_1 hvsg with ⟨_, va, _, rfl, hva⟩
              obtain rfl := evalN_var_eq hva rfl
              rcases ih mg (by omega) hbg with ⟨vs', rfl, rfl⟩
              rcases eval_prim_add_inv hprim with ⟨x, y, hx, hy, hr⟩
              injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
              refine ⟨hd :: vs', hv, ?_⟩
              rw [hr]; simp [List.length_cons, Int.add_comm]
            | cons _ _ => cases hlen
      · cases hnil

private theorem evalN_member_p_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {x : Val} {vs : List Val} {r : Val},
    EvalN p n [("x", x), ("xs", encodeList vs)] fn_member_p.body (Result.val r) →
    (r = Val.con "True" [] ∧ x ∈ vs) ∨ (r = Val.con "False" [] ∧ x ∉ vs) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x vs r h
    rcases evalN_matchE_inv h with ⟨m, vm, rfl, hvm, hm⟩
    obtain rfl := evalN_var_eq hvm rfl
    cases vs with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, args, rfl, _, hlen, hb⟩ | ⟨_, _, hne, _⟩
      · cases args with
        | nil =>
          rcases evalN_con_inv hb with ⟨_, vsc, _, hvsc, rfl⟩
          rw [evalListN_0 hvsc]; exact Or.inr ⟨rfl, by simp⟩
        | cons _ _ => cases hlen
      · exact absurd rfl (hne [] rfl)
    | cons hd tl =>
      rcases matchN_con_inv hm with ⟨_, args, rfl, hv, hlen, _⟩ | ⟨m', rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨m'', args, rfl, hv, hlen, hb⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          rcases evalN_matchE_inv hb with ⟨m1, v1, rfl, hv1, hm1⟩
          rcases evalN_prim_inv hv1 with ⟨mp, vsp, rfl, hvsp, hprim⟩
          rcases evalListN_2 hvsp with ⟨_, _, a1, a2, _, _, rfl, ha1, ha2⟩
          obtain rfl := evalN_var_eq ha1 rfl
          obtain rfl := evalN_var_eq ha2 rfl
          rcases matchN_bool_inv hm1 with ⟨mb, hmb, ⟨rfl, hbt⟩ | ⟨rfl, hbf⟩⟩
          · rcases eval_prim_equal_inv hprim with ⟨_, rfl⟩ | ⟨hbad, _⟩
            · rcases evalN_con_inv hbt with ⟨_, vsc, _, hvsc, rfl⟩
              rw [evalListN_0 hvsc]; exact Or.inl ⟨rfl, by simp⟩
            · simp at hbad
          · rcases eval_prim_equal_inv hprim with ⟨hbad, _⟩ | ⟨_, hneq⟩
            · simp at hbad
            · rcases evalN_global_inv hbf with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
              rw [hp.l_member_p] at hlg; injection hlg with hdg; subst hdg
              rcases evalListN_2 hvsg with ⟨_, _, b1, b2, _, _, rfl, hb1, hb2⟩
              obtain rfl := evalN_var_eq hb1 rfl
              obtain rfl := evalN_var_eq hb2 rfl
              rcases ih mg (by omega) hbg with ⟨rfl, hmem⟩ | ⟨rfl, hnot⟩
              · exact Or.inl ⟨rfl, List.mem_cons_of_mem hd hmem⟩
              · exact Or.inr ⟨rfl, by intro hm'; cases hm' with | head => exact hneq rfl | tail _ ht => exact hnot ht⟩
        · exact absurd rfl (hne [hd, encodeList tl] rfl)

private theorem evalN_distinct_p_true {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {vs : List Val},
    EvalN p n [("xs", encodeList vs)] fn_distinct_p.body (Result.val (Val.con "True" [])) →
    vs.Nodup := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro vs h
    rcases evalN_matchE_inv h with ⟨m, vm, rfl, hvm, hm⟩
    obtain rfl := evalN_var_eq hvm rfl
    cases vs with
    | nil => exact List.nodup_nil
    | cons hd tl =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨m', rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨m'', args, rfl, hv, _, hb⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          rcases evalN_matchE_inv hb with ⟨m1, v1, rfl, hv1, hm1⟩
          rcases matchN_bool_inv hm1 with ⟨mb, hmb, ⟨rfl, hbt⟩ | ⟨rfl, hbf⟩⟩
          · rcases evalN_global_inv hv1 with ⟨mn, vsn, dn, rfl, hvsn, hln, _, hbn⟩
            rw [hp.l_not] at hln; injection hln with hdn; subst hdn
            rcases evalListN_1 hvsn with ⟨ma, va, _, rfl, hva⟩
            rcases evalN_not_inv hbn with ⟨_, hbad⟩ | ⟨rfl, _⟩
            · simp at hbad
            · rcases evalN_global_inv hva with ⟨mm, vsm, dm, rfl, hvsm, hlm, _, hbm⟩
              rw [hp.l_member_p] at hlm; injection hlm with hdm; subst hdm
              rcases evalListN_2 hvsm with ⟨_, _, a1, a2, _, _, rfl, ha1, ha2⟩
              obtain rfl := evalN_var_eq ha1 rfl
              obtain rfl := evalN_var_eq ha2 rfl
              rcases evalN_member_p_inv hp mm hbm with ⟨hbad, _⟩ | ⟨_, hnotmem⟩
              · simp at hbad
              · rcases evalN_global_inv hbt with ⟨md, vsd, dd, rfl, hvsd, hld, _, hbd⟩
                rw [hp.l_distinct_p] at hld; injection hld with hdd; subst hdd
                rcases evalListN_1 hvsd with ⟨_, vd, _, rfl, hvd⟩
                obtain rfl := evalN_var_eq hvd rfl
                exact List.nodup_cons.mpr ⟨hnotmem, ih md (by omega) hbd⟩
          · rcases evalN_con_inv hbf with ⟨_, _, _, _, hbad⟩
            simp at hbad
        · exact absurd rfl (hne [hd, encodeList tl] rfl)

private theorem evalN_all_p_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {fn : Val} {vs : List Val} {r : Val},
    EvalN p n [("p", fn), ("xs", encodeList vs)] fn_all_p.body (Result.val r) →
    (r = Val.con "True" [] ∧ ∀ x ∈ vs, Eval p [("f", fn), ("x", x)] (Expr.call (Expr.var "f") [Expr.var "x"]) (Result.val (Val.con "True" []))) ∨
    (r = Val.con "False" [] ∧ ∃ x ∈ vs, Eval p [("f", fn), ("x", x)] (Expr.call (Expr.var "f") [Expr.var "x"]) (Result.val (Val.con "False" []))) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fn vs r h
    rcases evalN_matchE_inv h with ⟨m, vm, rfl, hvm, hm⟩
    obtain rfl := evalN_var_eq hvm rfl
    cases vs with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, args, rfl, _, hlen, hb⟩ | ⟨_, _, hne, _⟩
      · cases args with
        | nil =>
          rcases evalN_con_inv hb with ⟨_, vsc, _, hvsc, rfl⟩
          rw [evalListN_0 hvsc]; exact Or.inl ⟨rfl, fun _ hm' => by cases hm'⟩
        | cons _ _ => cases hlen
      · exact absurd rfl (hne [] rfl)
    | cons hd tl =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨m', rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨m'', args, rfl, hv, _, hb⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          rcases evalN_matchE_inv hb with ⟨m1, v1, rfl, hv1, hm1⟩
          rcases evalN_call_inv hv1 with ⟨mc, ps, body, cenv, vsc, rfl, hfn, hvsc, hlen, hcb⟩
          have hfn' := evalN_var_eq hfn rfl
          rcases evalListN_1 hvsc with ⟨_, va, _, rfl, hva⟩
          obtain rfl := evalN_var_eq hva rfl
          have hcall : Eval p [("f", fn), ("x", hd)] (Expr.call (Expr.var "f") [Expr.var "x"]) (Result.val v1) :=
            Eval.call [("f", fn), ("x", hd)] (Expr.var "f") [Expr.var "x"] ps body cenv [hd] (Result.val v1)
              (Eval.var _ _ _ (by rw [hfn']; rfl))
              (EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _))
              hlen (evalN_to_eval hcb)
          rcases matchN_bool_inv hm1 with ⟨mb, hmb, ⟨rfl, hbt⟩ | ⟨rfl, hbf⟩⟩
          · rcases evalN_global_inv hbt with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_all_p] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_2 hvsg with ⟨_, _, b1, b2, _, _, rfl, hb1, hb2⟩
            obtain rfl := evalN_var_eq hb1 rfl
            obtain rfl := evalN_var_eq hb2 rfl
            rcases ih mg (by omega) hbg with ⟨rfl, hall⟩ | ⟨rfl, x, hx, hfx⟩
            · refine Or.inl ⟨rfl, fun x hx => ?_⟩
              cases hx with | head => exact hcall | tail _ ht => exact hall x ht
            · exact Or.inr ⟨rfl, x, List.mem_cons_of_mem hd hx, hfx⟩
          · rcases evalN_con_inv hbf with ⟨_, vsc2, _, hvsc2, rfl⟩
            rw [evalListN_0 hvsc2]
            exact Or.inr ⟨rfl, hd, List.mem_cons_self, hcall⟩
        · exact absurd rfl (hne [hd, encodeList tl] rfl)

private theorem eval_scope_depth_inv {p : Prog} {s r : Val}
    (h : Eval p [("s", s)] fn_scope_depth.body (Result.val r)) :
    ∃ E Δ d es, s = Val.con "Scope" [E, Δ, Val.con "Ctx" [d, es]] ∧ r = d := by
  rcases eval_matchE_inv h with ⟨v, hv, hm⟩
  obtain rfl := eval_var_eq hv rfl
  rcases match_con_inv hm with ⟨vs, rfl, hlen, hb⟩ | ⟨_, hnil⟩
  · rcases vs with _ | ⟨E, _ | ⟨Δ, _ | ⟨ctx, _ | _⟩⟩⟩ <;> try (cases hlen)
    rcases eval_matchE_inv hb with ⟨vc, hvc, hmc⟩
    obtain rfl := eval_var_eq hvc rfl
    rcases match_con_inv hmc with ⟨vsc, rfl, hlenc, hbc⟩ | ⟨_, hnil2⟩
    · rcases vsc with _ | ⟨dv, _ | ⟨es, _ | _⟩⟩ <;> try (cases hlenc)
      exact ⟨E, Δ, dv, es, rfl, (eval_var_eq hbc rfl).symm⟩
    · cases hnil2
  · cases hnil

private theorem eval_scope_env_inv {p : Prog} {s r : Val}
    (h : Eval p [("s", s)] fn_scope_env.body (Result.val r)) :
    ∃ E Δ ctx, s = Val.con "Scope" [E, Δ, ctx] ∧ r = E := by
  rcases eval_matchE_inv h with ⟨v, hv, hm⟩
  obtain rfl := eval_var_eq hv rfl
  rcases match_con_inv hm with ⟨vs, rfl, hlen, hb⟩ | ⟨_, hnil⟩
  · rcases vs with _ | ⟨E, _ | ⟨Δ, _ | ⟨ctx, _ | _⟩⟩⟩ <;> try (cases hlen)
    exact ⟨E, Δ, ctx, rfl, (eval_var_eq hb rfl).symm⟩
  · cases hnil

private theorem eval_scope_ctx_inv {p : Prog} {s r : Val}
    (h : Eval p [("s", s)] fn_scope_ctx.body (Result.val r)) :
    ∃ E Δ ctx, s = Val.con "Scope" [E, Δ, ctx] ∧ r = ctx := by
  rcases eval_matchE_inv h with ⟨v, hv, hm⟩
  obtain rfl := eval_var_eq hv rfl
  rcases match_con_inv hm with ⟨vs, rfl, hlen, hb⟩ | ⟨_, hnil⟩
  · rcases vs with _ | ⟨E, _ | ⟨Δ, _ | ⟨ctx, _ | _⟩⟩⟩ <;> try (cases hlen)
    exact ⟨E, Δ, ctx, rfl, (eval_var_eq hb rfl).symm⟩
  · cases hnil

private theorem eval_scope_push_inv {p : Prog} {s entry r : Val}
    (h : Eval p [("s", s), ("entry", entry)] fn_scope_push.body (Result.val r)) :
    ∃ (E Δ : Val) (d : Int) (es : Val),
      s = Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int d, es]] ∧
      r = Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int (d + 1), Val.con "Cons" [entry, es]]] := by
  rcases eval_matchE_inv h with ⟨v, hv, hm⟩
  obtain rfl := eval_var_eq hv rfl
  rcases match_con_inv hm with ⟨vs, rfl, hlen, hb⟩ | ⟨_, hnil⟩
  · rcases vs with _ | ⟨E, _ | ⟨Δ, _ | ⟨ctx, _ | _⟩⟩⟩ <;> try (cases hlen)
    rcases eval_matchE_inv hb with ⟨vc, hvc, hmc⟩
    obtain rfl := eval_var_eq hvc rfl
    rcases match_con_inv hmc with ⟨vsc, rfl, hlenc, hbc⟩ | ⟨_, hnil2⟩
    · rcases vsc with _ | ⟨dv, _ | ⟨es, _ | _⟩⟩ <;> try (cases hlenc)
      rcases eval_con_inv hbc with ⟨vout, hvout, rfl⟩
      rcases evalList_3 hvout with ⟨vE, vΔ, vctx, rfl, hE, hΔ, hctx⟩
      obtain rfl := eval_var_eq hE rfl
      obtain rfl := eval_var_eq hΔ rfl
      rcases eval_con_inv hctx with ⟨vc2, hvc2, rfl⟩
      rcases evalList_2 hvc2 with ⟨vd2, ves2, rfl, hd2, hes2⟩
      rcases eval_prim_inv hd2 with ⟨vp, hvp, hprim⟩
      rcases evalList_2 hvp with ⟨vp1, vp2, rfl, hp1, hp2⟩
      obtain rfl := eval_var_eq hp1 rfl
      obtain rfl := eval_int_inv hp2
      rcases eval_prim_add_inv hprim with ⟨dx, dy, hdx, hdy, hdv2⟩
      injection hdy with hdy'; subst hdy'
      rcases eval_con_inv hes2 with ⟨vcons, hvcons, rfl⟩
      rcases evalList_2 hvcons with ⟨ve1, ve2, rfl, he1, he2⟩
      obtain rfl := eval_var_eq he1 rfl
      obtain rfl := eval_var_eq he2 rfl
      exact ⟨E, Δ, dx, es, by rw [hdx], by rw [hdv2]⟩
    · cases hnil2
  · cases hnil

private theorem eval_empty_context_inv {p : Prog} {r : Val}
    (h : Eval p [] fn_empty_context.body (Result.val r)) :
    r = Val.con "Ctx" [Val.int 0, Val.con "Nil" []] := by
  rcases eval_con_inv h with ⟨vs, hvs, rfl⟩
  rcases evalList_2 hvs with ⟨v1, v2, rfl, h1, h2⟩
  obtain rfl := eval_int_inv h1
  rcases eval_con_inv h2 with ⟨vs2, hvs2, rfl⟩
  rw [evalList_0 hvs2]

private theorem eval_constant_name_inv {p : Prog} {c r : Val}
    (h : Eval p [("c", c)] fn_constant_name.body (Result.val r)) :
    ∃ n k us ty v ht hint ax ok,
      c = Val.con "Constant" [n, k, us, ty, v, ht, hint, ax, ok] ∧ r = n := by
  rcases eval_matchE_inv h with ⟨v0, hv0, hm⟩
  obtain rfl := eval_var_eq hv0 rfl
  rcases match_con_inv hm with ⟨vs, rfl, hlen, hb⟩ | ⟨_, hnil⟩
  · rcases vs with _ | ⟨n, _ | ⟨k, _ | ⟨us, _ | ⟨ty, _ | ⟨v, _ | ⟨ht, _ | ⟨hint, _ | ⟨ax, _ | ⟨ok, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlen)
    exact ⟨n, k, us, ty, v, ht, hint, ax, ok, rfl, (eval_var_eq hb rfl).symm⟩
  · cases hnil

private theorem eval_constant_kind_inv {p : Prog} {c r : Val}
    (h : Eval p [("c", c)] fn_constant_kind.body (Result.val r)) :
    ∃ n k us ty v ht hint ax ok,
      c = Val.con "Constant" [n, k, us, ty, v, ht, hint, ax, ok] ∧ r = k := by
  rcases eval_matchE_inv h with ⟨v0, hv0, hm⟩
  obtain rfl := eval_var_eq hv0 rfl
  rcases match_con_inv hm with ⟨vs, rfl, hlen, hb⟩ | ⟨_, hnil⟩
  · rcases vs with _ | ⟨n, _ | ⟨k, _ | ⟨us, _ | ⟨ty, _ | ⟨v, _ | ⟨ht, _ | ⟨hint, _ | ⟨ax, _ | ⟨ok, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlen)
    exact ⟨n, k, us, ty, v, ht, hint, ax, ok, rfl, (eval_var_eq hb rfl).symm⟩
  · cases hnil

private theorem eval_constant_uparams_inv {p : Prog} {c r : Val}
    (h : Eval p [("c", c)] fn_constant_uparams.body (Result.val r)) :
    ∃ n k us ty v ht hint ax ok,
      c = Val.con "Constant" [n, k, us, ty, v, ht, hint, ax, ok] ∧ r = us := by
  rcases eval_matchE_inv h with ⟨v0, hv0, hm⟩
  obtain rfl := eval_var_eq hv0 rfl
  rcases match_con_inv hm with ⟨vs, rfl, hlen, hb⟩ | ⟨_, hnil⟩
  · rcases vs with _ | ⟨n, _ | ⟨k, _ | ⟨us, _ | ⟨ty, _ | ⟨v, _ | ⟨ht, _ | ⟨hint, _ | ⟨ax, _ | ⟨ok, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlen)
    exact ⟨n, k, us, ty, v, ht, hint, ax, ok, rfl, (eval_var_eq hb rfl).symm⟩
  · cases hnil

private theorem eval_constant_type_inv {p : Prog} {c r : Val}
    (h : Eval p [("c", c)] fn_constant_type.body (Result.val r)) :
    ∃ n k us ty v ht hint ax ok,
      c = Val.con "Constant" [n, k, us, ty, v, ht, hint, ax, ok] ∧ r = ty := by
  rcases eval_matchE_inv h with ⟨v0, hv0, hm⟩
  obtain rfl := eval_var_eq hv0 rfl
  rcases match_con_inv hm with ⟨vs, rfl, hlen, hb⟩ | ⟨_, hnil⟩
  · rcases vs with _ | ⟨n, _ | ⟨k, _ | ⟨us, _ | ⟨ty, _ | ⟨v, _ | ⟨ht, _ | ⟨hint, _ | ⟨ax, _ | ⟨ok, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlen)
    exact ⟨n, k, us, ty, v, ht, hint, ax, ok, rfl, (eval_var_eq hb rfl).symm⟩
  · cases hnil

private theorem eval_lookup_kind_some {p : Prog} {S : IndSem p} (hp : IndProg p S) {E n k : Val}
    (h : Eval p [("env", E), ("name", n)] fn_lookup_kind.body (Result.val (Val.con "Some" [k]))) :
    ∃ c cn us ty v ht hint ax ok,
      S.EnvLookup E n (some c) ∧ c = Val.con "Constant" [cn, k, us, ty, v, ht, hint, ax, ok] := by
  rcases eval_matchE_inv h with ⟨v0, hv0, hm⟩
  rcases eval_global_inv hv0 with ⟨vs0, d0, hvs0, hl0, _, hb0⟩
  rw [hp.l_env_lookup] at hl0; injection hl0 with hd0; subst hd0
  rcases evalList_2 hvs0 with ⟨a1, a2, rfl, ha1, ha2⟩
  obtain rfl := eval_var_eq ha1 rfl
  obtain rfl := eval_var_eq ha2 rfl
  rcases match_con_inv hm with ⟨vsc, rfl, hlen, hb⟩ | ⟨_, hm2⟩
  · rcases vsc with _ | ⟨c, _ | _⟩ <;> try (cases hlen)
    rcases eval_con_inv hb with ⟨vs1, hvs1, hsome⟩
    rcases evalList_1 hvs1 with ⟨vk, rfl, hvk⟩
    injection hsome with _ hks; injection hks with hkeq; subst hkeq
    rcases eval_global_inv hvk with ⟨vs2, d2, hvs2, hl2, _, hb2⟩
    rw [hp.l_constant_kind] at hl2; injection hl2 with hd2; subst hd2
    rcases evalList_1 hvs2 with ⟨vc2, rfl, hvc2⟩
    obtain rfl := eval_var_eq hvc2 rfl
    rcases eval_constant_kind_inv hb2 with ⟨cn, k', us, ty, v, ht, hint, ax, ok, rfl, rfl⟩
    exact ⟨_, cn, us, ty, v, ht, hint, ax, ok, S.envLookupSome hb0, rfl⟩
  · rcases match_con_inv hm2 with ⟨vsc, rfl, hlen, hb⟩ | ⟨_, hnil⟩
    · rcases vsc with _ | _ <;> try (cases hlen)
      rcases eval_con_inv hb with ⟨_, _, hbad⟩
      simp at hbad
    · cases hnil

private theorem eval_seq_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) {env : Env}
    {e1 e2 : Expr} {r : Val}
    (h : Eval p env (Expr.global "seq" [e1, e2]) (Result.val r)) :
    ∃ v1, Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val r) := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hl, hlen, hb⟩
  rcases evalList_2 hvs with ⟨v1, v2, rfl, h1, h2⟩
  have := hp.seqSound hl hlen hb; subst this
  exact ⟨v1, h1, h2⟩

private theorem evalN_seq_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) {n : Nat} {env : Env}
    {e1 e2 : Expr} {r : Val}
    (h : EvalN p n env (Expr.global "seq" [e1, e2]) (Result.val r)) :
    ∃ m1 m2 v1, m1 < n ∧ m2 < n ∧ EvalN p m1 env e1 (Result.val v1) ∧ EvalN p m2 env e2 (Result.val r) := by
  rcases evalN_global_inv h with ⟨m, vs, d, rfl, hvs, hl, hlen, hb⟩
  rcases evalListN_2 hvs with ⟨m1, m2, v1, v2, hm1, hm2, rfl, h1, h2⟩
  have := hp.seqSound hl hlen (evalN_to_eval hb); subst this
  exact ⟨m1, m2, v1, Nat.lt_trans hm1 (Nat.lt_succ_self m), Nat.lt_trans hm2 (Nat.lt_succ_self m), h1, h2⟩

/-! ### 5. Obligation O-IND-1: Telescopes, Type Checks, and Strict Positivity -/

/-- `O-IND-1` Lemma 1.1: Telescope opening and closing (`kernel/context.kc`).
    1. `push-locals` extends the scope depth by `|tys|`.
    2. `open-pis` strips manifest `Pi` binders into the context, returning a non-`Pi` body.
    3. `close-binders` (`close-pis` / `close-lams`) folds `LocalDecl` entries from `k` down to `lo`. -/
private theorem evalN_push_locals_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E Δ : Val} {d : Int} {es : Val} {ts : List Val} {r : Val},
    EvalN p n [("s", Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int d, es]]), ("tys", encodeList ts)]
      fn_push_locals.body (Result.val r) →
    ∃ es', r = Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int (d + ts.length), es']] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E Δ d es ts r h
    rcases evalN_matchE_inv h with ⟨m, vm, rfl, hvm, hm⟩
    obtain rfl := evalN_var_eq hvm rfl
    cases ts with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, args, rfl, _, hlen, hb⟩ | ⟨_, _, hne, _⟩
      · cases args with
        | nil =>
          obtain rfl := evalN_var_eq hb rfl
          exact ⟨es, by simp⟩
        | cons _ _ => cases hlen
      · exact absurd rfl (hne [] rfl)
    | cons t rest =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨m', rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨m'', args, rfl, hv, _, hb⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          rcases evalN_global_inv hb with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
          rw [hp.l_push_locals] at hlg; injection hlg with hdg; subst hdg
          rcases evalListN_2 hvsg with ⟨_, _, s1, r1, _, _, rfl, hs1, hr1⟩
          obtain rfl := evalN_var_eq hr1 rfl
          rcases evalN_global_inv hs1 with ⟨mp, vsp, dp, _, hvsp, hlp, _, hbp⟩
          rw [hp.l_scope_push] at hlp; injection hlp with hdp; subst hdp
          rcases evalListN_2 hvsp with ⟨_, _, ps1, ps2, _, _, rfl, hps1, hps2⟩
          obtain rfl := evalN_var_eq hps1 rfl
          rcases eval_scope_push_inv (evalN_to_eval hbp) with ⟨E', Δ', d', es', hseq, rfl⟩
          injection hseq with _ hargs2; injection hargs2 with hE hargs3
          injection hargs3 with hΔ hargs4; injection hargs4 with hctx _
          injection hctx with _ hcargs; injection hcargs with hd' hcargs2
          injection hd' with hd''; injection hcargs2 with hes' _
          subst hE; subst hΔ; subst hd''; subst hes'
          rcases ih mg (by omega) hbg with ⟨es'', rfl⟩
          refine ⟨es'', ?_⟩
          have hadd : d + 1 + (rest.length : Int) = d + ((t :: rest).length : Int) := by
            simp [List.length_cons]; omega
          rw [hadd]
        · exact absurd rfl (hne [t, encodeList rest] rfl)

private theorem evalN_open_pis_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E Δ : Val} {d : Int} {es e s' body : Val},
    EvalN p n [("s", Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int d, es]]), ("e", e)]
      fn_open_pis.body (Result.val (Val.con "MkPair" [s', body])) →
    ∃ (k : Nat) (es' : Val),
      s' = Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int (d + k), es']] ∧
      (∀ d0 b0, body ≠ Val.con "Pi" [d0, b0]) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E Δ d es e s' body h
    rcases evalN_matchE_inv h with ⟨m, vm, rfl, hvm, hm⟩
    obtain rfl := evalN_var_eq hvm rfl
    rcases matchN_con_inv hm with ⟨m', args, rfl, hv, hlen, hb⟩ | ⟨m', rfl, hne, hm2⟩
    · rcases args with _ | ⟨dom, _ | ⟨bod, _ | _⟩⟩ <;> try (cases hlen)
      rcases evalN_global_inv hb with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
      rw [hp.l_open_pis] at hlg; injection hlg with hdg; subst hdg
      rcases evalListN_2 hvsg with ⟨_, _, s1, e1, _, _, rfl, hs1, _⟩
      rcases evalN_global_inv hs1 with ⟨mp, vsp, dp, _, hvsp, hlp, _, hbp⟩
      rw [hp.l_scope_push] at hlp; injection hlp with hdp; subst hdp
      rcases evalListN_2 hvsp with ⟨_, _, ps1, ps2, _, _, rfl, hps1, _⟩
      obtain rfl := evalN_var_eq hps1 rfl
      rcases eval_scope_push_inv (evalN_to_eval hbp) with ⟨E', Δ', d', es', hseq, rfl⟩
      injection hseq with _ hargs2; injection hargs2 with hE hargs3
      injection hargs3 with hΔ hargs4; injection hargs4 with hctx _
      injection hctx with _ hcargs; injection hcargs with hd' hcargs2
      injection hd' with hd''; injection hcargs2 with hes' _
      subst hE; subst hΔ; subst hd''; subst hes'
      rcases ih mg (by omega) hbg with ⟨k, es'', rfl, hnotpi⟩
      refine ⟨k + 1, es'', ?_, hnotpi⟩
      have hadd : d + 1 + (k : Int) = d + ((k + 1 : Nat) : Int) := by omega
      rw [hadd]
    · rcases matchN_default_inv hm2 with ⟨_, rfl, hb⟩
      rcases evalN_con_inv hb with ⟨_, vsc, _, hvsc, hpair⟩
      rcases evalListN_2 hvsc with ⟨_, _, vs1, ve1, _, _, rfl, hvs1, hve1⟩
      obtain rfl := evalN_var_eq hvs1 rfl
      obtain rfl := evalN_var_eq hve1 rfl
      injection hpair with _ hpargs; injection hpargs with hs' hpargs2; injection hpargs2 with hbod _
      subst hs'; subst hbod
      exact ⟨0, es, by simp, fun d0 b0 heq => absurd rfl (hne [d0, b0] heq)⟩

/-- Inductive characterization of `close-binders`: folds `LocalDecl` entries from `k` down to `lo`. -/
inductive CloseBindersRel (p : Prog) (s : Val) : Int → Int → Val → Val → Val → Prop where
  | base (lo k : Int) (body pi : Val) : k < lo → CloseBindersRel p s lo k body pi body
  | stepPi (lo k : Int) (ty body body' res : Val) :
      ¬ (k < lo) →
      Eval p [("s", s), ("k", Val.int k)] fn_scope_local.body (Result.val (Val.con "LocalDecl" [ty])) →
      Eval p [("e", body), ("k", Val.int k)] fn_abstract.body (Result.val body') →
      CloseBindersRel p s lo (k - 1) (Val.con "Pi" [ty, body']) (Val.con "True" []) res →
      CloseBindersRel p s lo k body (Val.con "True" []) res
  | stepLam (lo k : Int) (ty body body' res : Val) :
      ¬ (k < lo) →
      Eval p [("s", s), ("k", Val.int k)] fn_scope_local.body (Result.val (Val.con "LocalDecl" [ty])) →
      Eval p [("e", body), ("k", Val.int k)] fn_abstract.body (Result.val body') →
      CloseBindersRel p s lo (k - 1) (Val.con "Lam" [ty, body']) (Val.con "False" []) res →
      CloseBindersRel p s lo k body (Val.con "False" []) res

private theorem evalN_close_binders_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {s : Val} {lo k : Int} {body pi res : Val},
    EvalN p n [("s", s), ("lo", Val.int lo), ("k", Val.int k), ("body", body), ("pi", pi)]
      fn_close_binders.body (Result.val res) →
    CloseBindersRel p s lo k body pi res := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s lo k body pi res h
    rcases evalN_matchE_inv h with ⟨m, vm, rfl, hvm, hm⟩
    rcases evalN_prim_inv hvm with ⟨mp, vsp, _, hvsp, hprim⟩
    rcases evalListN_2 hvsp with ⟨_, _, a1, a2, _, _, rfl, ha1, ha2⟩
    obtain rfl := evalN_var_eq ha1 rfl
    obtain rfl := evalN_var_eq ha2 rfl
    rcases eval_prim_intLt_inv hprim with ⟨kx, loy, hkx, hloy, hlt⟩
    injection hkx with hkx'; injection hloy with hloy'; subst hkx'; subst hloy'
    rcases matchN_bool_inv hm with ⟨mb, hmb, ⟨rfl, hbt⟩ | ⟨rfl, hbf⟩⟩
    · rcases hlt with ⟨_, hklt⟩ | ⟨hbad, _⟩
      · obtain rfl := evalN_var_eq hbt rfl
        exact CloseBindersRel.base lo k body pi hklt
      · simp at hbad
    · rcases hlt with ⟨hbad, _⟩ | ⟨_, hnotlt⟩
      · simp at hbad
      · rcases evalN_matchE_inv hbf with ⟨m1, v1, rfl, hv1, hm1⟩
        rcases evalN_global_inv hv1 with ⟨ml, vsl, dl, _, hvsl, hll, _, hbl⟩
        rw [hp.l_scope_local] at hll; injection hll with hdl; subst hdl
        rcases evalListN_2 hvsl with ⟨_, _, ls1, lk1, _, _, rfl, hls1, hlk1⟩
        obtain rfl := evalN_var_eq hls1 rfl
        obtain rfl := evalN_var_eq hlk1 rfl
        rcases matchN_con_inv hm1 with ⟨m2, args, rfl, rfl, hlen, hb2⟩ | ⟨_, _, _, hnil⟩
        · rcases args with _ | ⟨ty, _ | _⟩ <;> try (cases hlen)
          rcases evalN_global_inv hb2 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
          rw [hp.l_close_binders] at hlg; injection hlg with hdg; subst hdg
          rcases evalListN_5 hvsg with ⟨_, _, _, _, _, g1, g2, g3, g4, g5, _, _, _, _, _, rfl, hg1, hg2, hg3, hg4, hg5⟩
          obtain rfl := evalN_var_eq hg1 rfl
          obtain rfl := evalN_var_eq hg2 rfl
          obtain rfl := evalN_var_eq hg5 rfl
          rcases evalN_prim_inv hg3 with ⟨_, vsub, _, hvsub, hpsub⟩
          rcases evalListN_2 hvsub with ⟨_, _, s1, s2, _, _, rfl, hs1, hs2⟩
          obtain rfl := evalN_var_eq hs1 rfl
          obtain rfl := evalN_int_inv hs2
          rcases eval_prim_sub_inv hpsub with ⟨x, y, hx, hy, rfl⟩
          injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
          rcases evalN_matchE_inv hg4 with ⟨_, vpi, _, hvpi, hmpi⟩
          obtain rfl := evalN_var_eq hvpi rfl
          rcases matchN_bool_inv hmpi with ⟨_, _, ⟨rfl, hpiT⟩ | ⟨rfl, hpiF⟩⟩
          · rcases evalN_con_inv hpiT with ⟨_, vsc, _, hvsc, rfl⟩
            rcases evalListN_2 hvsc with ⟨_, _, c1, c2, _, _, rfl, hc1, hc2⟩
            obtain rfl := evalN_var_eq hc1 rfl
            rcases evalN_global_inv hc2 with ⟨_, vsa, da, _, hvsa, hla, _, hba⟩
            rw [hp.l_abstract] at hla; injection hla with hda; subst hda
            rcases evalListN_2 hvsa with ⟨_, _, ab1, ab2, _, _, rfl, hab1, hab2⟩
            obtain rfl := evalN_var_eq hab1 rfl
            obtain rfl := evalN_var_eq hab2 rfl
            exact CloseBindersRel.stepPi lo k ty body c2 res hnotlt
              (evalN_to_eval hbl) (evalN_to_eval hba) (ih mg (by omega) hbg)
          · rcases evalN_con_inv hpiF with ⟨_, vsc, _, hvsc, rfl⟩
            rcases evalListN_2 hvsc with ⟨_, _, c1, c2, _, _, rfl, hc1, hc2⟩
            obtain rfl := evalN_var_eq hc1 rfl
            rcases evalN_global_inv hc2 with ⟨_, vsa, da, _, hvsa, hla, _, hba⟩
            rw [hp.l_abstract] at hla; injection hla with hda; subst hda
            rcases evalListN_2 hvsa with ⟨_, _, ab1, ab2, _, _, rfl, hab1, hab2⟩
            obtain rfl := evalN_var_eq hab1 rfl
            obtain rfl := evalN_var_eq hab2 rfl
            exact CloseBindersRel.stepLam lo k ty body c2 res hnotlt
              (evalN_to_eval hbl) (evalN_to_eval hba) (ih mg (by omega) hbg)
        · cases hnil

/-- **O-IND-1 (Lemma 1.1):** Soundness of `push-locals`, `open-pis`, and `close-binders`. -/
theorem O_IND_1_open_close_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    (∀ {E Δ : Val} {d : Int} {es : Val} {ts : List Val} {r : Val},
      Eval p [("s", Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int d, es]]), ("tys", encodeList ts)]
        fn_push_locals.body (Result.val r) →
      ∃ es', r = Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int (d + ts.length), es']]) ∧
    (∀ {E Δ : Val} {d : Int} {es e s' body : Val},
      Eval p [("s", Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int d, es]]), ("e", e)]
        fn_open_pis.body (Result.val (Val.con "MkPair" [s', body])) →
      ∃ (k : Nat) (es' : Val),
        s' = Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int (d + k), es']] ∧
        (∀ d0 b0, body ≠ Val.con "Pi" [d0, b0])) ∧
    (∀ {s : Val} {lo k : Int} {body pi res : Val},
      Eval p [("s", s), ("lo", Val.int lo), ("k", Val.int k), ("body", body), ("pi", pi)]
        fn_close_binders.body (Result.val res) →
      CloseBindersRel p s lo k body pi res) :=
  ⟨fun h => let ⟨n, hn⟩ := eval_to_evalN h; evalN_push_locals_inv hp n hn,
   fun h => let ⟨n, hn⟩ := eval_to_evalN h; evalN_open_pis_inv hp n hn,
   fun h => let ⟨n, hn⟩ := eval_to_evalN h; evalN_close_binders_inv hp n hn⟩

/-- Inductive characterization of `open-params` (I-TYPE, I-MUTUAL):
    unfolds `np - i` parameter `Pi` binders via `whnf`, checking `DefEq` against `ref`
    for later types in a mutual block. -/
inductive OpenParamsOk (p : Prog) (S : IndSem p) :
    Val → Val → Int → Int → Val → Val → Val → Prop where
  | done (s ty : Val) (np : Int) (ref : Val) :
      OpenParamsOk p S s ty np np ref s ty
  | stepFirst (E Δ Γ ty d b b' s' sp body : Val) (i np : Int) :
      i ≠ np →
      S.DefEq E Δ Γ ty (Val.con "Pi" [d, b]) →
      Eval p [("s", Val.con "Scope" [E, Δ, Γ]), ("entry", Val.con "LocalDecl" [d])]
        fn_scope_push.body (Result.val s') →
      Eval p [("body", b), ("k", Val.int i)] fn_open_body.body (Result.val b') →
      OpenParamsOk p S s' b' (i + 1) np (Val.con "None" []) sp body →
      OpenParamsOk p S (Val.con "Scope" [E, Δ, Γ]) ty i np (Val.con "None" []) sp body
  | stepMore (E Δ Γ ty d b b' s' sp0 r s'' sp body : Val) (i np : Int) :
      i ≠ np →
      S.DefEq E Δ Γ ty (Val.con "Pi" [d, b]) →
      S.DefEq E Δ Γ d r →
      Eval p [("s", Val.con "Scope" [E, Δ, Γ]), ("entry", Val.con "LocalDecl" [r])]
        fn_scope_push.body (Result.val s') →
      Eval p [("body", b), ("k", Val.int i)] fn_open_body.body (Result.val b') →
      OpenParamsOk p S s' b' (i + 1) np (Val.con "Some" [sp0]) sp body →
      OpenParamsOk p S (Val.con "Scope" [E, Δ, Γ]) ty i np (Val.con "Some" [sp0]) sp body

/-- Inductive characterization of `open-indices` (I-TYPE):
    unfolds index `Pi` binders via `whnf` until reaching `Sort lvl`. -/
inductive OpenIndicesOk (p : Prog) (S : IndSem p) : Val → Val → Val → Val → Prop where
  | sort (E Δ Γ ty lvl : Val) :
      S.DefEq E Δ Γ ty (Val.con "Sort" [lvl]) →
      OpenIndicesOk p S (Val.con "Scope" [E, Δ, Γ]) ty (Val.con "Scope" [E, Δ, Γ]) lvl
  | pi (E Δ Γ ty d b b' s' si lvl : Val) (k : Val) :
      S.DefEq E Δ Γ ty (Val.con "Pi" [d, b]) →
      Eval p [("s", Val.con "Scope" [E, Δ, Γ]), ("entry", Val.con "LocalDecl" [d])]
        fn_scope_push.body (Result.val s') →
      Eval p [("s", Val.con "Scope" [E, Δ, Γ])] fn_scope_depth.body (Result.val k) →
      Eval p [("body", b), ("k", k)] fn_open_body.body (Result.val b') →
      OpenIndicesOk p S s' b' si lvl →
      OpenIndicesOk p S (Val.con "Scope" [E, Δ, Γ]) ty si lvl

private theorem evalN_open_params_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E Δ Γ ty : Val} {i np : Int} {ref sp body : Val},
    EvalN p n [("s", Val.con "Scope" [E, Δ, Γ]), ("ty", ty), ("i", Val.int i), ("p", Val.int np), ("ref", ref)]
      fn_open_params.body (Result.val (Val.con "MkPair" [sp, body])) →
    OpenParamsOk p S (Val.con "Scope" [E, Δ, Γ]) ty i np ref sp body := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E Δ Γ ty i np ref sp body h
    rcases evalN_matchE_inv h with ⟨m, vm, rfl, hvm, hm⟩
    rcases evalN_prim_inv hvm with ⟨_, vsp, _, hvsp, hprim⟩
    rcases evalListN_2 hvsp with ⟨_, _, a1, a2, _, _, rfl, ha1, ha2⟩
    obtain rfl := evalN_var_eq ha1 rfl
    obtain rfl := evalN_var_eq ha2 rfl
    rcases eval_prim_intEq_inv hprim with ⟨ix, npy, hix, hnpy, heq⟩
    injection hix with hix'; injection hnpy with hnpy'; subst hix'; subst hnpy'
    rcases matchN_bool_inv hm with ⟨mb, hmb, ⟨rfl, hbt⟩ | ⟨rfl, hbf⟩⟩
    · rcases heq with ⟨_, rfl⟩ | ⟨hbad, _⟩
      · rcases evalN_con_inv hbt with ⟨_, vsc, _, hvsc, hpair⟩
        rcases evalListN_2 hvsc with ⟨_, _, c1, c2, _, _, rfl, hc1, hc2⟩
        obtain rfl := evalN_var_eq hc1 rfl
        obtain rfl := evalN_var_eq hc2 rfl
        injection hpair with _ hpargs; injection hpargs with hsp hpargs2; injection hpargs2 with hbod _
        subst hsp; subst hbod
        exact OpenParamsOk.done _ body i ref
      · simp at hbad
    · rcases heq with ⟨hbad, _⟩ | ⟨_, hne⟩
      · simp at hbad
      · rcases evalN_matchE_inv hbf with ⟨m1, w, rfl, hw, hmw⟩
        rcases evalN_global_inv hw with ⟨_, vsw, dw, _, hvsw, hlw, hlenw, hbw⟩
        rcases evalListN_2 hvsw with ⟨_, _, ws1, wt1, _, _, rfl, hws1, hwt1⟩
        obtain rfl := evalN_var_eq hws1 rfl
        obtain rfl := evalN_var_eq hwt1 rfl
        have hdefw := hp.whnfSound hlw hlenw (evalN_to_eval hbw)
        rcases matchN_con_inv hmw with ⟨m2, args, rfl, rfl, hlen, hb2⟩ | ⟨_, rfl, _, hmdef⟩
        · rcases args with _ | ⟨d, _ | ⟨b, _ | _⟩⟩ <;> try (cases hlen)
          rcases evalN_letE_inv hb2 with ⟨m3, pt, rfl, hpt, hb3⟩
          rcases evalN_global_inv hb3 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
          rw [hp.l_open_params] at hlg; injection hlg with hdg; subst hdg
          rcases evalListN_5 hvsg with ⟨_, _, _, _, _, g1, g2, g3, g4, g5, _, _, _, _, _, rfl, hg1, hg2, hg3, hg4, hg5⟩
          obtain rfl := evalN_var_eq hg4 rfl
          obtain rfl := evalN_var_eq hg5 rfl
          rcases evalN_prim_inv hg3 with ⟨_, vsa, _, hvsa, hpa⟩
          rcases evalListN_2 hvsa with ⟨_, _, p1, p2, _, _, rfl, hp1, hp2⟩
          obtain rfl := evalN_var_eq hp1 rfl
          obtain rfl := evalN_int_inv hp2
          rcases eval_prim_add_inv hpa with ⟨x, y, hx, hy, rfl⟩
          injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
          rcases evalN_global_inv hg1 with ⟨_, vsp1, dp1, _, hvsp1, hlp1, _, hbp1⟩
          rw [hp.l_scope_push] at hlp1; injection hlp1 with hdp1; subst hdp1
          rcases evalListN_2 hvsp1 with ⟨_, _, sp1, sp2, _, _, rfl, hsp1, hsp2⟩
          obtain rfl := evalN_var_eq hsp1 rfl
          rcases evalN_con_inv hsp2 with ⟨_, vld, _, hvld, rfl⟩
          rcases evalListN_1 hvld with ⟨_, vpt, _, rfl, hvpt⟩
          obtain rfl := evalN_var_eq hvpt rfl
          rcases evalN_global_inv hg2 with ⟨_, vso, do1, _, hvso, hlo, _, hbo⟩
          rw [hp.l_open_body] at hlo; injection hlo with hdo1; subst hdo1
          rcases evalListN_2 hvso with ⟨_, _, ob1, ob2, _, _, rfl, hob1, hob2⟩
          obtain rfl := evalN_var_eq hob1 rfl
          obtain rfl := evalN_var_eq hob2 rfl
          rcases eval_scope_push_inv (evalN_to_eval hbp1) with ⟨E', Δ', dx, es', hseq, hreq⟩
          injection hseq with _ hargs2; injection hargs2 with hE hargs3
          injection hargs3 with hΔ hargs4; injection hargs4 with hctx _
          subst hE; subst hΔ
          have hbg' : EvalN p mg
              [("s", Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int (dx + 1), Val.con "Cons" [Val.con "LocalDecl" [pt], es']]]),
               ("ty", g2), ("i", Val.int (i + 1)), ("p", Val.int np), ("ref", ref)]
              fn_open_params.body (Result.val (Val.con "MkPair" [sp, body])) := by
            rw [← hreq]; exact hbg
          have hih := ih mg (by omega) hbg'
          rw [← hreq] at hih
          -- Inspect `ref` match inside `hpt`
          rcases evalN_matchE_inv hpt with ⟨_, vref, _, hvref, hmref⟩
          obtain rfl := evalN_var_eq hvref rfl
          rcases matchN_con_inv hmref with ⟨_, rargs, _, rfl, hrlen, hbn⟩ | ⟨_, _, _, hmref2⟩
          · rcases rargs with _ | _ <;> try (cases hrlen)
            obtain rfl := evalN_var_eq hbn rfl
            exact OpenParamsOk.stepFirst E Δ Γ ty d b g2 g1 sp body i np hne hdefw
              (evalN_to_eval hbp1) (evalN_to_eval hbo) hih
          · rcases matchN_con_inv hmref2 with ⟨_, rargs, _, rfl, hrlen, hbs⟩ | ⟨_, _, _, hnil⟩
            · rcases rargs with _ | ⟨sp0, _ | _⟩ <;> try (cases hrlen)
              rcases evalN_letE_inv hbs with ⟨_, rv, _, _, hbd⟩
              rcases evalN_matchE_inv hbd with ⟨_, vdeq, _, hvdeq, hmdeq⟩
              rcases matchN_bool_inv hmdeq with ⟨_, _, ⟨rfl, hdeqT⟩ | ⟨rfl, hdeqF⟩⟩
              · obtain rfl := evalN_var_eq hdeqT rfl
                rcases evalN_global_inv hvdeq with ⟨_, vsd, dd, _, hvsd, hld, hlend, hbd2⟩
                rcases evalListN_3 hvsd with ⟨_, _, _, ds1, ds2, ds3, _, _, _, rfl, hds1, hds2, hds3⟩
                obtain rfl := evalN_var_eq hds1 rfl
                obtain rfl := evalN_var_eq hds2 rfl
                obtain rfl := evalN_var_eq hds3 rfl
                have hdefdr := hp.defeqSound hld hlend (evalN_to_eval hbd2)
                exact OpenParamsOk.stepMore E Δ Γ ty d b g2 g1 sp0 rv g1 sp body i np hne hdefw hdefdr
                  (evalN_to_eval hbp1) (evalN_to_eval hbo) hih
              · exact False.elim (evalN_abort_val_false hdeqF)
            · cases hnil
        · rcases matchN_default_inv hmdef with ⟨_, _, hab⟩
          exact False.elim (evalN_abort_val_false hab)

private theorem evalN_open_indices_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E Δ Γ ty si lvl : Val},
    EvalN p n [("s", Val.con "Scope" [E, Δ, Γ]), ("ty", ty)]
      fn_open_indices.body (Result.val (Val.con "MkPair" [si, lvl])) →
    OpenIndicesOk p S (Val.con "Scope" [E, Δ, Γ]) ty si lvl := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E Δ Γ ty si lvl h
    rcases evalN_matchE_inv h with ⟨m, w, rfl, hw, hmw⟩
    rcases evalN_global_inv hw with ⟨_, vsw, dw, _, hvsw, hlw, hlenw, hbw⟩
    rcases evalListN_2 hvsw with ⟨_, _, ws1, wt1, _, _, rfl, hws1, hwt1⟩
    obtain rfl := evalN_var_eq hws1 rfl
    obtain rfl := evalN_var_eq hwt1 rfl
    have hdefw := hp.whnfSound hlw hlenw (evalN_to_eval hbw)
    rcases matchN_con_inv hmw with ⟨m1, args, rfl, rfl, hlen, hb1⟩ | ⟨m1, rfl, _, hmw2⟩
    · rcases args with _ | ⟨d, _ | ⟨b, _ | _⟩⟩ <;> try (cases hlen)
      rcases evalN_global_inv hb1 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
      rw [hp.l_open_indices] at hlg; injection hlg with hdg; subst hdg
      rcases evalListN_2 hvsg with ⟨_, _, g1, g2, _, _, rfl, hg1, hg2⟩
      rcases evalN_global_inv hg1 with ⟨_, vsp1, dp1, _, hvsp1, hlp1, _, hbp1⟩
      rw [hp.l_scope_push] at hlp1; injection hlp1 with hdp1; subst hdp1
      rcases evalListN_2 hvsp1 with ⟨_, _, sp1, sp2, _, _, rfl, hsp1, hsp2⟩
      obtain rfl := evalN_var_eq hsp1 rfl
      rcases evalN_con_inv hsp2 with ⟨_, vld, _, hvld, rfl⟩
      rcases evalListN_1 hvld with ⟨_, vd1, _, rfl, hvd1⟩
      obtain rfl := evalN_var_eq hvd1 rfl
      rcases evalN_global_inv hg2 with ⟨_, vso, do1, _, hvso, hlo, _, hbo⟩
      rw [hp.l_open_body] at hlo; injection hlo with hdo1; subst hdo1
      rcases evalListN_2 hvso with ⟨_, _, ob1, ob2, _, _, rfl, hob1, hob2⟩
      obtain rfl := evalN_var_eq hob1 rfl
      rcases evalN_global_inv hob2 with ⟨_, vsd, dd, _, hvsd, hld, _, hbd⟩
      rw [hp.l_scope_depth] at hld; injection hld with hdd; subst hdd
      rcases evalListN_1 hvsd with ⟨_, sd1, _, rfl, hsd1⟩
      obtain rfl := evalN_var_eq hsd1 rfl
      rcases eval_scope_push_inv (evalN_to_eval hbp1) with ⟨E', Δ', dx, es', hseq, hreq⟩
      injection hseq with _ hargs2; injection hargs2 with hE hargs3
      injection hargs3 with hΔ hargs4; injection hargs4 with hctx _
      subst hE; subst hΔ
      have hbg' : EvalN p mg
          [("s", Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int (dx + 1), Val.con "Cons" [Val.con "LocalDecl" [d], es']]]),
           ("ty", g2)]
          fn_open_indices.body (Result.val (Val.con "MkPair" [si, lvl])) := by
        rw [← hreq]; exact hbg
      have hih := ih mg (by omega) hbg'
      rw [← hreq] at hih
      exact OpenIndicesOk.pi E Δ Γ ty d b g2 g1 si lvl ob2 hdefw
        (evalN_to_eval hbp1) (evalN_to_eval hbd) (evalN_to_eval hbo) hih
    · rcases matchN_con_inv hmw2 with ⟨_, args, rfl, rfl, hlen, hb2⟩ | ⟨_, rfl, _, hmdef⟩
      · rcases args with _ | ⟨l, _ | _⟩ <;> try (cases hlen)
        rcases evalN_con_inv hb2 with ⟨_, vsc, _, hvsc, hpair⟩
        rcases evalListN_2 hvsc with ⟨_, _, c1, c2, _, _, rfl, hc1, hc2⟩
        obtain rfl := evalN_var_eq hc1 rfl
        obtain rfl := evalN_var_eq hc2 rfl
        injection hpair with _ hpargs; injection hpargs with hsi hpargs2; injection hpargs2 with hlvl _
        subst hsi; subst hlvl
        exact OpenIndicesOk.sort E Δ Γ ty lvl hdefw
      · rcases matchN_default_inv hmdef with ⟨_, _, hab⟩
        exact False.elim (evalN_abort_val_false hab)

/-- Per-type postcondition of `check-type` (O-IND-1, I-TYPE & I-MUTUAL). -/
def TypeCheckedOk (p : Prog) (S : IndSem p) (E Δ Γ : Val) (np : Int) (ref t sp l info : Val) : Prop :=
  ∃ (name ty ctors T u body si tele : Val) (dsi : Int),
    t = Val.con "IndType" [name, ty, ctors] ∧
    S.HasType E Δ Γ ty T ∧
    S.DefEq E Δ Γ T (Val.con "Sort" [u]) ∧
    OpenParamsOk p S (Val.con "Scope" [E, Δ, Γ]) ty 0 np ref sp body ∧
    OpenIndicesOk p S sp body si l ∧
    Eval p [("s", si)] fn_scope_depth.body (Result.val (Val.int dsi)) ∧
    info = Val.con "TypeInfo" [name, ty, tele, Val.int (dsi - np), ctors]

private theorem eval_check_type_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E Δ Γ : Val} {np : Int} {ref t sp l info : Val}
    (h : Eval p [("s0", Val.con "Scope" [E, Δ, Γ]), ("p", Val.int np), ("ref", ref), ("t", t)]
      fn_check_type.body (Result.val (Val.con "TypeChecked" [sp, l, info]))) :
    TypeCheckedOk p S E Δ Γ np ref t sp l info := by
  rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩
  obtain rfl := eval_var_eq hvt rfl
  rcases match_con_inv hmt with ⟨args, rfl, hlen, hb⟩ | ⟨_, hnil⟩
  · rcases args with _ | ⟨name, _ | ⟨ty, _ | ⟨ctors, _ | _⟩⟩⟩ <;> try (cases hlen)
    rcases eval_letE_inv hb with ⟨u, hu, hb2⟩
    rcases eval_global_inv hu with ⟨vsu, du, hvsu, hlu, hlenu, hbu⟩
    rcases evalList_2 hvsu with ⟨es1, es2, rfl, hes1, hes2⟩
    obtain rfl := eval_var_eq hes1 rfl
    rcases eval_global_inv hes2 with ⟨vsi, di, hvsi, hli, hleni, hbi⟩
    rcases evalList_2 hvsi with ⟨is1, is2, rfl, his1, his2⟩
    obtain rfl := eval_var_eq his1 rfl
    obtain rfl := eval_var_eq his2 rfl
    have hty := hp.inferSound hli hleni hbi
    have hsort := hp.ensureSortSound hlu hlenu hbu
    rcases eval_letE_inv hb2 with ⟨pp, hpp, hb3⟩
    rcases eval_matchE_inv hb3 with ⟨vpp, hvpp, hmpp⟩
    obtain rfl := eval_var_eq hvpp rfl
    rcases match_con_inv hmpp with ⟨ppargs, rfl, hpplen, hb4⟩ | ⟨_, hnil2⟩
    · rcases ppargs with _ | ⟨sp1, _ | ⟨body, _ | _⟩⟩ <;> try (cases hpplen)
      rcases eval_global_inv hpp with ⟨vsp, dp, hvsp, hlp, _, hbp⟩
      rw [hp.l_open_params] at hlp; injection hlp with hdp; subst hdp
      rcases evalList_5 hvsp with ⟨p1, p2, p3, p4, p5, rfl, hp1, hp2, hp3, hp4, hp5⟩
      obtain rfl := eval_var_eq hp1 rfl
      obtain rfl := eval_var_eq hp2 rfl
      obtain rfl := eval_int_inv hp3
      obtain rfl := eval_var_eq hp4 rfl
      obtain rfl := eval_var_eq hp5 rfl
      rcases eval_to_evalN hbp with ⟨npN, hbpN⟩
      have hop := evalN_open_params_sound hp npN hbpN
      rcases eval_matchE_inv hb4 with ⟨voi, hvoi, hmoi⟩
      rcases match_con_inv hmoi with ⟨oiargs, rfl, hoilen, hb5⟩ | ⟨_, hnil3⟩
      · rcases oiargs with _ | ⟨si, _ | ⟨l1, _ | _⟩⟩ <;> try (cases hoilen)
        rcases eval_global_inv hvoi with ⟨vsoi, doi, hvsoi, hloi, _, hboi⟩
        rw [hp.l_open_indices] at hloi; injection hloi with hdoi; subst hdoi
        rcases evalList_2 hvsoi with ⟨oi1, oi2, rfl, hoi1, hoi2⟩
        obtain rfl := eval_var_eq hoi1 rfl
        obtain rfl := eval_var_eq hoi2 rfl
        -- Note `sp1` is a Scope (from open-params)
        rcases eval_con_inv hb5 with ⟨vstc, hvstc, htc⟩
        rcases evalList_3 hvstc with ⟨tc1, tc2, tc3, rfl, htc1, htc2, htc3⟩
        obtain rfl := eval_var_eq htc1 rfl
        obtain rfl := eval_var_eq htc2 rfl
        injection htc with _ htcargs; injection htcargs with hsp' htcargs2
        injection htcargs2 with hl' htcargs3; injection htcargs3 with hinfo' _
        subst hsp'; subst hl'; subst hinfo'
        rcases eval_con_inv htc3 with ⟨vsti, hvsti, rfl⟩
        rcases evalList_5 hvsti with ⟨ti1, ti2, ti3, ti4, ti5, rfl, hti1, hti2, hti3, hti4, hti5⟩
        obtain rfl := eval_var_eq hti1 rfl
        obtain rfl := eval_var_eq hti2 rfl
        obtain rfl := eval_var_eq hti5 rfl
        rcases eval_prim_inv hti4 with ⟨vsub, hvsub, hpsub⟩
        rcases evalList_2 hvsub with ⟨sd1, sd2, rfl, hsd1, hsd2⟩
        obtain rfl := eval_var_eq hsd2 rfl
        rcases eval_global_inv hsd1 with ⟨vsd, dd, hvsd, hld, _, hbd⟩
        rw [hp.l_scope_depth] at hld; injection hld with hdd; subst hdd
        rcases evalList_1 hvsd with ⟨sdi, rfl, hsdi⟩
        obtain rfl := eval_var_eq hsdi rfl
        rcases eval_prim_sub_inv hpsub with ⟨dsi, y, hdsi, hy, rfl⟩
        injection hy with hy'; subst hy'; subst hdsi
        have hsp_scope : ∀ {s0' ty' i' np' ref' sp' body'},
            OpenParamsOk p S s0' ty' i' np' ref' sp' body' →
            (∃ E' Δ' Γ', s0' = Val.con "Scope" [E', Δ', Γ']) →
            ∃ E' Δ' Γ', sp' = Val.con "Scope" [E', Δ', Γ'] := by
          intro s0' ty' i' np' ref' sp' body' h0 hs0
          induction h0 with
          | done _ _ _ _ => exact hs0
          | stepFirst _ _ _ _ _ _ _ s' _ _ _ _ _ _ hpush _ _ ih =>
            rcases eval_scope_push_inv hpush with ⟨E', Δ', dx, es', _, rfl⟩
            exact ih ⟨E', Δ', _, rfl⟩
          | stepMore _ _ _ _ _ _ _ s' _ _ _ _ _ _ _ _ _ _ hpush _ _ ih =>
            rcases eval_scope_push_inv hpush with ⟨E', Δ', dx, es', _, rfl⟩
            exact ih ⟨E', Δ', _, rfl⟩
        rcases hsp_scope hop ⟨E, Δ, Γ, rfl⟩ with ⟨E', Δ', Γ', hsp_eq⟩
        rcases eval_to_evalN (by rw [hsp_eq] at hboi; exact hboi) with ⟨noiN, hboiN⟩
        have hoi := evalN_open_indices_sound hp noiN hboiN
        rw [← hsp_eq] at hoi
        exact ⟨name, ty, ctors, es2, u, body, si, ti3, dsi, rfl, hty, hsort, hop, hoi, hbd, rfl⟩
      · cases hnil3
    · cases hnil2
  · cases hnil

private theorem evalN_check_more_types_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E Δ Γ : Val} {np : Int} {sp l : Val} {ts : List Val} {infos : Val},
    EvalN p n [("s0", Val.con "Scope" [E, Δ, Γ]), ("p", Val.int np), ("sp", sp), ("l", l), ("types", encodeList ts)]
      fn_check_more_types.body (Result.val infos) →
    ∃ infL, infos = encodeList infL ∧ infL.length = ts.length ∧
      (∀ (t : Val), t ∈ ts → ∃ sp2 l2 info,
        info ∈ infL ∧ TypeCheckedOk p S E Δ Γ np (Val.con "Some" [sp]) t sp2 l2 info ∧ S.LevelEquiv l2 l) ∧
      (∀ info ∈ infL, ∃ t ∈ ts, ∃ sp2 l2,
        TypeCheckedOk p S E Δ Γ np (Val.con "Some" [sp]) t sp2 l2 info) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E Δ Γ np sp l ts infos h
    rcases evalN_matchE_inv h with ⟨m, vm, rfl, hvm, hm⟩
    obtain rfl := evalN_var_eq hvm rfl
    cases ts with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, args, rfl, _, hlen, hb⟩ | ⟨_, _, hne, _⟩
      · cases args with
        | nil =>
          rcases evalN_con_inv hb with ⟨_, vsc, _, hvsc, rfl⟩
          rw [evalListN_0 hvsc]; exact ⟨[], rfl, rfl, (fun _ hm' => by cases hm'), (fun _ hm' => by cases hm')⟩
        | cons _ _ => cases hlen
      · exact absurd rfl (hne [] rfl)
    | cons t rest =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨m', rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨m'', args, rfl, hv, _, hb⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          rcases evalN_matchE_inv hb with ⟨m1, vtc, rfl, hvtc, hmtc⟩
          rcases evalN_global_inv hvtc with ⟨_, vstc, dtc, _, hvstc, hltc, _, hbtc⟩
          rw [hp.l_check_type] at hltc; injection hltc with hdtc; subst hdtc
          rcases evalListN_4 hvstc with ⟨_, _, _, _, c1, c2, c3, c4, _, _, _, _, rfl, hc1, hc2, hc3, hc4⟩
          obtain rfl := evalN_var_eq hc1 rfl
          obtain rfl := evalN_var_eq hc2 rfl
          obtain rfl := evalN_var_eq hc4 rfl
          rcases evalN_con_inv hc3 with ⟨_, vss, _, hvss, rfl⟩
          rcases evalListN_1 hvss with ⟨_, vsp0, _, rfl, hvsp0⟩
          obtain rfl := evalN_var_eq hvsp0 rfl
          rcases matchN_con_inv hmtc with ⟨m2, tcargs, rfl, rfl, hlen, hb2⟩ | ⟨_, _, _, hnil⟩
          · rcases tcargs with _ | ⟨sp2, _ | ⟨l2, _ | ⟨info, _ | _⟩⟩⟩ <;> try (cases hlen)
            have htc := eval_check_type_sound hp (evalN_to_eval hbtc)
            rcases evalN_matchE_inv hb2 with ⟨m3, vle, rfl, hvle, hmle⟩
            rcases matchN_bool_inv hmle with ⟨mb, hmb, ⟨rfl, hleT⟩ | ⟨rfl, hleF⟩⟩
            · rcases evalN_global_inv hvle with ⟨_, vsle, dle, _, hvsle, hlle, _, hble⟩
              rw [hp.l_level_equiv] at hlle; injection hlle with hdle; subst hdle
              rcases evalListN_2 hvsle with ⟨_, _, le1, le2, _, _, rfl, hle1, hle2⟩
              obtain rfl := evalN_var_eq hle1 rfl
              obtain rfl := evalN_var_eq hle2 rfl
              have hleq := S.levelEquivSound (evalN_to_eval hble)
              rcases evalN_con_inv hleT with ⟨_, vsc, _, hvsc, rfl⟩
              rcases evalListN_2 hvsc with ⟨_, _, ci1, ci2, _, _, rfl, hci1, hci2⟩
              obtain rfl := evalN_var_eq hci1 rfl
              rcases evalN_global_inv hci2 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
              rw [hp.l_check_more_types] at hlg; injection hlg with hdg; subst hdg
              rcases evalListN_5 hvsg with ⟨_, _, _, _, _, g1, g2, g3, g4, g5, _, _, _, _, _, rfl, hg1, hg2, hg3, hg4, hg5⟩
              obtain rfl := evalN_var_eq hg1 rfl
              obtain rfl := evalN_var_eq hg2 rfl
              obtain rfl := evalN_var_eq hg3 rfl
              obtain rfl := evalN_var_eq hg4 rfl
              obtain rfl := evalN_var_eq hg5 rfl
              rcases ih mg (by omega) hbg with ⟨infL, rfl, hlen', hall, hback⟩
              refine ⟨info :: infL, rfl, by simp [hlen'], fun t' ht' => ?_, fun info' hinfo' => ?_⟩
              · cases ht' with
                | head => exact ⟨sp2, l2, info, List.mem_cons_self, htc, hleq⟩
                | tail _ ht =>
                  rcases hall t' ht with ⟨sp', l', info', hmem, htc', hleq'⟩
                  exact ⟨sp', l', info', List.mem_cons_of_mem info hmem, htc', hleq'⟩
              · cases hinfo' with
                | head => exact ⟨t, List.mem_cons_self, sp2, l2, htc⟩
                | tail _ hi =>
                  rcases hback info' hi with ⟨t', ht', sp', l', htc'⟩
                  exact ⟨t', List.mem_cons_of_mem t ht', sp', l', htc'⟩
            · exact False.elim (evalN_abort_val_false hleF)
          · cases hnil
        · exact absurd rfl (hne [t, encodeList rest] rfl)

/-- **O-IND-1 (Theorem 1.2):** Soundness of `check-types` (I-TYPE, I-MUTUAL). -/
theorem O_IND_1_check_types_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E Δ Γ us : Val} {np : Int} {names : Val} {ts : List Val} {r : Val}
    (h : Eval p [("s0", Val.con "Scope" [E, Δ, Γ]), ("us", us), ("p", Val.int np), ("names", names), ("types", encodeList ts)]
      fn_check_types.body (Result.val r)) :
    ∃ t0 rest sp pctx l info0 infRest,
      ts = t0 :: rest ∧
      r = Val.con "Block" [us, Val.int np, names, pctx, l, encodeList (info0 :: infRest), Val.con "Nil" []] ∧
      Eval p [("s", sp)] fn_scope_ctx.body (Result.val pctx) ∧
      TypeCheckedOk p S E Δ Γ np (Val.con "None" []) t0 sp l info0 ∧
      infRest.length = rest.length ∧
      (∀ t ∈ rest, ∃ sp2 l2 info,
        info ∈ infRest ∧ TypeCheckedOk p S E Δ Γ np (Val.con "Some" [sp]) t sp2 l2 info ∧ S.LevelEquiv l2 l) ∧
      (∀ info ∈ infRest, ∃ t ∈ rest, ∃ sp2 l2,
        TypeCheckedOk p S E Δ Γ np (Val.con "Some" [sp]) t sp2 l2 info) := by
  rcases eval_matchE_inv h with ⟨vm, hvm, hm⟩
  obtain rfl := eval_var_eq hvm rfl
  cases ts with
  | nil =>
    rcases match_con_inv hm with ⟨_, hv, _, _⟩ | ⟨_, hnil⟩
    · simp [encodeList] at hv
    · cases hnil
  | cons t0 rest =>
    rcases match_con_inv hm with ⟨args, hv, _, hb⟩ | ⟨hne, _⟩
    · injection hv with _ hargs; subst hargs
      rcases eval_matchE_inv hb with ⟨vtc, hvtc, hmtc⟩
      rcases eval_global_inv hvtc with ⟨vstc, dtc, hvstc, hltc, _, hbtc⟩
      rw [hp.l_check_type] at hltc; injection hltc with hdtc; subst hdtc
      rcases evalList_4 hvstc with ⟨c1, c2, c3, c4, rfl, hc1, hc2, hc3, hc4⟩
      obtain rfl := eval_var_eq hc1 rfl
      obtain rfl := eval_var_eq hc2 rfl
      obtain rfl := eval_var_eq hc4 rfl
      rcases eval_con_inv hc3 with ⟨vsn, hvsn, rfl⟩
      obtain rfl := evalList_0 hvsn
      rcases match_con_inv hmtc with ⟨tcargs, rfl, hlen, hb2⟩ | ⟨_, hnil⟩
      · rcases tcargs with _ | ⟨sp, _ | ⟨l, _ | ⟨info0, _ | _⟩⟩⟩ <;> try (cases hlen)
        have htc0 := eval_check_type_sound hp hbtc
        rcases eval_con_inv hb2 with ⟨vsb, hvsb, rfl⟩
        rcases evalList_7 hvsb with ⟨b1, b2, b3, b4, b5, b6, b7, rfl, hb1', hb2', hb3', hb4', hb5', hb6', hb7'⟩
        obtain rfl := eval_var_eq hb1' rfl
        obtain rfl := eval_var_eq hb2' rfl
        obtain rfl := eval_var_eq hb3' rfl
        obtain rfl := eval_var_eq hb5' rfl
        rcases eval_con_inv hb7' with ⟨vsnil, hvsnil, rfl⟩; rw [evalList_0 hvsnil]
        rcases eval_global_inv hb4' with ⟨vsctx, dctx, hvsctx, hlctx, _, hbctx⟩
        rw [hp.l_scope_ctx] at hlctx; injection hlctx with hdctx; subst hdctx
        rcases evalList_1 hvsctx with ⟨vsp1, rfl, hvsp1⟩
        obtain rfl := eval_var_eq hvsp1 rfl
        rcases eval_con_inv hb6' with ⟨vsc, hvsc, rfl⟩
        rcases evalList_2 hvsc with ⟨ci1, ci2, rfl, hci1, hci2⟩
        obtain rfl := eval_var_eq hci1 rfl
        rcases eval_global_inv hci2 with ⟨vsm, dm, hvsm, hlm, _, hbm⟩
        rw [hp.l_check_more_types] at hlm; injection hlm with hdm; subst hdm
        rcases evalList_5 hvsm with ⟨m1, m2, m3, m4, m5, rfl, hm1, hm2, hm3, hm4, hm5⟩
        obtain rfl := eval_var_eq hm1 rfl
        obtain rfl := eval_var_eq hm2 rfl
        obtain rfl := eval_var_eq hm3 rfl
        obtain rfl := eval_var_eq hm4 rfl
        obtain rfl := eval_var_eq hm5 rfl
        rcases eval_to_evalN hbm with ⟨nM, hbmN⟩
        rcases evalN_check_more_types_sound hp nM hbmN with ⟨infRest, rfl, hlenR, hallR, hbackR⟩
        exact ⟨t0, rest, sp, b4, l, info0, infRest, rfl, rfl, hbctx, htc0, hlenR, hallR, hbackR⟩
      · cases hnil
    · exact absurd rfl (hne [t0, encodeList rest] rfl)

/-- Postcondition of `block-occurrence` (I-POS, I-RESULT). -/
def BlockOccOk (p : Prog) (blk e j idx : Val) : Prop :=
  ∃ (us : Val) (np : Int) (names pctx lvl types ctors n ls args pal fv : Val) (nargs nidx : Int) (idxL : List Val),
    blk = Val.con "Block" [us, Val.int np, names, pctx, lvl, types, ctors] ∧
    Eval p [("e", e)] fn_app_head.body (Result.val (Val.con "Const" [n, ls])) ∧
    Eval p [("x", n), ("xs", names)] fn_position.body (Result.val (Val.con "Some" [j])) ∧
    Eval p [("e", e)] fn_app_args.body (Result.val args) ∧
    Eval p [("us", us)] fn_params_as_levels.body (Result.val pal) ∧
    ls = pal ∧
    Eval p [("xs", args)] fn_length.body (Result.val (Val.int nargs)) ∧
    nargs = np + nidx ∧
    Eval p [("lo", Val.int 0), ("hi", Val.int np)] fn_fvar_range.body (Result.val fv) ∧
    Eval p [("n", Val.int np), ("xs", args)] fn_take.body (Result.val fv) ∧
    Eval p [("n", Val.int np), ("xs", args)] fn_drop.body (Result.val (encodeList idxL)) ∧
    idx = encodeList idxL ∧
    ∀ a ∈ idxL, Eval p [("e", a), ("names", names)] fn_mentions_p.body (Result.val (Val.con "False" []))

private theorem eval_block_occurrence_some {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {blk e j idx : Val}
    (h : Eval p [("blk", blk), ("e", e)] fn_block_occurrence.body
      (Result.val (Val.con "Some" [Val.con "MkPair" [j, idx]]))) :
    BlockOccOk p blk e j idx := by
  rcases eval_matchE_inv h with ⟨vblk, hvblk, hmblk⟩
  obtain rfl := eval_var_eq hvblk rfl
  rcases match_con_inv hmblk with ⟨bargs, rfl, hblen, hb⟩ | ⟨_, hnil⟩
  · rcases bargs with _ | ⟨us, _ | ⟨npv, _ | ⟨names, _ | ⟨pctx, _ | ⟨lvl, _ | ⟨types, _ | ⟨ctors, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hblen)
    rcases eval_matchE_inv hb with ⟨vh, hvh, hmh⟩
    rcases eval_global_inv hvh with ⟨vsh, dh, hvsh, hlh, _, hbh⟩
    rw [hp.l_app_head] at hlh; injection hlh with hdh; subst hdh
    rcases evalList_1 hvsh with ⟨ve1, rfl, hve1⟩; obtain rfl := eval_var_eq hve1 rfl
    rcases match_con_inv hmh with ⟨cargs, rfl, hclen, hb2⟩ | ⟨_, hmdef⟩
    · rcases cargs with _ | ⟨n, _ | ⟨ls, _ | _⟩⟩ <;> try (cases hclen)
      rcases eval_matchE_inv hb2 with ⟨vpos, hvpos, hmpos⟩
      rcases eval_global_inv hvpos with ⟨vsp, dp, hvsp, hlp, _, hbp⟩
      rw [hp.l_position] at hlp; injection hlp with hdp; subst hdp
      rcases evalList_2 hvsp with ⟨p1, p2, rfl, hp1, hp2⟩
      obtain rfl := eval_var_eq hp1 rfl; obtain rfl := eval_var_eq hp2 rfl
      rcases match_con_inv hmpos with ⟨pargs, rfl, hplen, hb3⟩ | ⟨_, hmnon⟩
      · rcases pargs with _ | ⟨j1, _ | _⟩ <;> try (cases hplen)
        rcases eval_letE_inv hb3 with ⟨args, hargs, hb4⟩
        rcases eval_global_inv hargs with ⟨vsa, da, hvsa, hla, _, hba⟩
        rw [hp.l_app_args] at hla; injection hla with hda; subst hda
        rcases evalList_1 hvsa with ⟨ae1, rfl, hae1⟩; obtain rfl := eval_var_eq hae1 rfl
        -- Check 1: ls = params-as-levels us
        rcases eval_matchE_inv hb4 with ⟨v1, hv1, hm1⟩
        rcases match_bool_inv hm1 with ⟨rfl, hab1⟩ | ⟨rfl, hb5⟩
        · exact False.elim (eval_abort_val_false hab1)
        · rcases eval_global_inv hv1 with ⟨vs1, d1, hvs1, hl1, _, hbn1⟩
          rw [hp.l_not] at hl1; injection hl1 with hd1; subst hd1
          rcases evalList_1 hvs1 with ⟨eq1, rfl, heq1⟩
          rcases eval_not_inv hbn1 with ⟨rfl, _⟩ | ⟨_, hbad⟩
          · rcases eval_prim_inv heq1 with ⟨vseq, hvseq, hpeq⟩
            rcases evalList_2 hvseq with ⟨e1, e2, rfl, he1, he2⟩
            obtain rfl := eval_var_eq he1 rfl
            have hls := eval_prim_eq_true hpeq; subst hls
            rcases eval_global_inv he2 with ⟨vspal, dpal, hvspal, hlpal, _, hbpal⟩
            rw [hp.l_params_as_levels] at hlpal; injection hlpal with hdpal; subst hdpal
            rcases evalList_1 hvspal with ⟨pu, rfl, hpu⟩; obtain rfl := eval_var_eq hpu rfl
            -- Check 2: length args = np + nidx
            rcases eval_matchE_inv hb5 with ⟨v2, hv2, hm2⟩
            rcases match_bool_inv hm2 with ⟨rfl, hab2⟩ | ⟨rfl, hb6⟩
            · exact False.elim (eval_abort_val_false hab2)
            · rcases eval_global_inv hv2 with ⟨vs2, d2, hvs2, hl2, _, hbn2⟩
              rw [hp.l_not] at hl2; injection hl2 with hd2; subst hd2
              rcases evalList_1 hvs2 with ⟨eq2, rfl, heq2⟩
              rcases eval_not_inv hbn2 with ⟨rfl, _⟩ | ⟨_, hbad2⟩
              · rcases eval_prim_inv heq2 with ⟨vs2', hvs2', hp2'⟩
                rcases evalList_2 hvs2' with ⟨l1, l2, rfl, hl1', hl2'⟩
                rcases eval_prim_intEq_inv hp2' with ⟨nargs, sum, rfl, rfl, ⟨_, hsum⟩ | ⟨hbad3, _⟩⟩
                · rcases eval_global_inv hl1' with ⟨vslen, dlen, hvslen, hllen, _, hblen'⟩
                  rw [hp.l_length] at hllen; injection hllen with hdlen; subst hdlen
                  rcases evalList_1 hvslen with ⟨la, rfl, hla'⟩; obtain rfl := eval_var_eq hla' rfl
                  rcases eval_prim_inv hl2' with ⟨vsadd, hvsadd, hpadd⟩
                  rcases evalList_2 hvsadd with ⟨ad1, ad2, rfl, had1, had2⟩
                  obtain rfl := eval_var_eq had1 rfl
                  rcases eval_prim_add_inv hpadd with ⟨np, nidx, rfl, _, hsum'⟩
                  injection hsum' with hsum''; subst hsum''
                  -- Check 3: take np args = fvar-range 0 np
                  rcases eval_matchE_inv hb6 with ⟨v3, hv3, hm3⟩
                  rcases match_bool_inv hm3 with ⟨rfl, hab3⟩ | ⟨rfl, hb7⟩
                  · exact False.elim (eval_abort_val_false hab3)
                  · rcases eval_global_inv hv3 with ⟨vs3, d3, hvs3, hl3, _, hbn3⟩
                    rw [hp.l_not] at hl3; injection hl3 with hd3; subst hd3
                    rcases evalList_1 hvs3 with ⟨eq3, rfl, heq3⟩
                    rcases eval_not_inv hbn3 with ⟨rfl, _⟩ | ⟨_, hbad4⟩
                    · rcases eval_prim_inv heq3 with ⟨vs3', hvs3', hp3'⟩
                      rcases evalList_2 hvs3' with ⟨tk1, fv1, rfl, htk1, hfv1⟩
                      have htk_eq := eval_prim_eq_true hp3'; subst htk_eq
                      rcases eval_global_inv htk1 with ⟨vstk, dtk, hvstk, hltk, _, hbtk⟩
                      rw [hp.l_take] at hltk; injection hltk with hdtk; subst hdtk
                      rcases evalList_2 hvstk with ⟨t1, t2, rfl, ht1, ht2⟩
                      obtain rfl := eval_var_eq ht1 rfl; obtain rfl := eval_var_eq ht2 rfl
                      rcases eval_global_inv hfv1 with ⟨vsfv, dfv, hvsfv, hlfv, _, hbfv⟩
                      rw [hp.l_fvar_range] at hlfv; injection hlfv with hdfv; subst hdfv
                      rcases evalList_2 hvsfv with ⟨f1, f2, rfl, hf1, hf2⟩
                      obtain rfl := eval_int_inv hf1; obtain rfl := eval_var_eq hf2 rfl
                      -- Check 4: all? (not mentions?) (drop np args)
                      rcases eval_matchE_inv hb7 with ⟨v4, hv4, hm4⟩
                      rcases match_bool_inv hm4 with ⟨rfl, hab4⟩ | ⟨rfl, hb8⟩
                      · exact False.elim (eval_abort_val_false hab4)
                      · rcases eval_global_inv hv4 with ⟨vs4, d4, hvs4, hl4, _, hbn4⟩
                        rw [hp.l_not] at hl4; injection hl4 with hd4; subst hd4
                        rcases evalList_1 hvs4 with ⟨al1, rfl, hal1⟩
                        rcases eval_not_inv hbn4 with ⟨rfl, _⟩ | ⟨_, hbad5⟩
                        · rcases eval_global_inv hal1 with ⟨vsal, dal, hvsal, hlal, _, hbal⟩
                          rw [hp.l_all_p] at hlal; injection hlal with hdal; subst hdal
                          rcases evalList_2 hvsal with ⟨fn1, dr1, rfl, hfn1, hdr1⟩
                          have hlam := eval_lam_inv hfn1; subst hlam
                          rcases eval_global_inv hdr1 with ⟨vsdr, ddr, hvsdr, hldr, _, hbdr⟩
                          rw [hp.l_drop] at hldr; injection hldr with hddr; subst hddr
                          rcases evalList_2 hvsdr with ⟨d1', d2', rfl, hd1', hd2'⟩
                          obtain rfl := eval_var_eq hd1' rfl; obtain rfl := eval_var_eq hd2' rfl
                          -- Extract returned Some (MkPair j1 idx)
                          rcases eval_con_inv hb8 with ⟨vss, hvss, hret⟩
                          rcases evalList_1 hvss with ⟨vpair, rfl, hvpair⟩
                          rcases eval_con_inv hvpair with ⟨vsp2, hvsp2, rfl⟩
                          rcases evalList_2 hvsp2 with ⟨pj, pidx, rfl, hpj, hpidx⟩
                          obtain rfl := eval_var_eq hpj rfl
                          injection hret with _ hr1; injection hr1 with hr2
                          injection hr2 with _ hr3; injection hr3 with hj hr4; injection hr4 with hidx _
                          subst hj; subst hidx
                          -- Note: `dr1` is a list because `all?` returned True!
                          -- Extract `dr1 = encodeList idxL` and `∀ a ∈ idxL, mentions? a names = False`
                          have hdr_list : ∃ idxL, dr1 = encodeList idxL ∧
                              ∀ a ∈ idxL, Eval p [("e", a), ("names", names)] fn_mentions_p.body (Result.val (Val.con "False" [])) := by
                            rcases eval_to_evalN hbal with ⟨nA, hbalN⟩
                            -- Prove directly by induction on nA that any `dr` accepted by `all?` is `encodeList idxL`
                            have aux : ∀ nA {cenv : Env} {dr : Val},
                                lookupEnv cenv "names" = some names →
                                EvalN p nA [("p", Val.closure ["a"] (Expr.global "not" [Expr.global "mentions?" [Expr.var "a", Expr.var "names"]]) cenv), ("xs", dr)]
                                  fn_all_p.body (Result.val (Val.con "True" [])) →
                                ∃ idxL, dr = encodeList idxL ∧
                                  ∀ a ∈ idxL, Eval p [("e", a), ("names", names)] fn_mentions_p.body (Result.val (Val.con "False" [])) := by
                              intro nA
                              induction nA using Nat.strongRecOn with
                              | ind nA ihA =>
                                intro cenv dr hcn hA
                                rcases evalN_matchE_inv hA with ⟨_, vdr, rfl, hvdr, hmdr⟩
                                obtain rfl := evalN_var_eq hvdr rfl
                                rcases matchN_con_inv hmdr with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hmdr2⟩
                                · rcases a0 with _ | _ <;> try (cases hl0)
                                  exact ⟨[], rfl, fun _ hm' => by cases hm'⟩
                                · rcases matchN_con_inv hmdr2 with ⟨_, a1, rfl, rfl, hl1, hbA⟩ | ⟨_, _, _, hnilA⟩
                                  · rcases a1 with _ | ⟨x, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
                                    rcases evalN_matchE_inv hbA with ⟨_, vc, rfl, hvc, hmc⟩
                                    rcases matchN_bool_inv hmc with ⟨_, _, ⟨rfl, hcT⟩ | ⟨rfl, hcF⟩⟩
                                    · rcases evalN_call_inv hvc with ⟨_, ps, bd, ce, vsx, _, hfnx, hvsx, _, hbx⟩
                                      have hfeq := evalN_var_eq hfnx rfl
                                      injection hfeq.symm with hps hbd hce; subst hps; subst hbd; subst hce
                                      rcases evalListN_1 hvsx with ⟨_, vx, _, rfl, hvx⟩
                                      obtain rfl := evalN_var_eq hvx rfl
                                      rcases evalN_global_inv hbx with ⟨_, vsnx, dnx, _, hvsnx, hlnx, _, hbnx⟩
                                      rw [hp.l_not] at hlnx; injection hlnx with hdnx; subst hdnx
                                      rcases evalListN_1 hvsnx with ⟨_, vm1, _, rfl, hvm1⟩
                                      rcases evalN_not_inv hbnx with ⟨_, hbadx⟩ | ⟨rfl, _⟩
                                      · simp at hbadx
                                      · rcases evalN_global_inv hvm1 with ⟨_, vsmx, dmx, _, hvsmx, hlmx, _, hbmx⟩
                                        rw [hp.l_mentions_p] at hlmx; injection hlmx with hdmx; subst hdmx
                                        rcases evalListN_2 hvsmx with ⟨_, _, mx1, mx2, _, _, rfl, hmx1, hmx2⟩
                                        obtain rfl := evalN_var_eq hmx1 rfl
                                        have hmx2' : lookupEnv ([("a", x)] ++ ce) "names" = some names := by
                                          simp [lookupEnv, hcn]
                                        obtain rfl := evalN_var_eq hmx2 hmx2'
                                        rcases evalN_global_inv hcT with ⟨mgA, vsgA, dgA, rfl, hvsgA, hlgA, _, hbgA⟩
                                        rw [hp.l_all_p] at hlgA; injection hlgA with hdgA; subst hdgA
                                        rcases evalListN_2 hvsgA with ⟨_, _, ga1, ga2, _, _, rfl, hga1, hga2⟩
                                        obtain rfl := evalN_var_eq hga1 rfl
                                        obtain rfl := evalN_var_eq hga2 rfl
                                        rcases ihA mgA (by omega) hcn hbgA with ⟨restL, rfl, hrestL⟩
                                        refine ⟨x :: restL, rfl, fun a ha => ?_⟩
                                        cases ha with
                                        | head => exact evalN_to_eval hbmx
                                        | tail _ ht => exact hrestL a ht
                                    · rcases evalN_con_inv hcF with ⟨_, _, _, _, hbadF⟩
                                      simp at hbadF
                                  · cases hnilA
                            exact aux nA rfl hbalN
                          rcases hdr_list with ⟨idxL, rfl, hidxL⟩
                          rcases eval_global_inv hpidx with ⟨vsdr2, ddr2, hvsdr2, hldr2, _, hbdr2⟩
                          rw [hp.l_drop] at hldr2; injection hldr2 with hddr2; subst hddr2
                          rcases evalList_2 hvsdr2 with ⟨d1'', d2'', rfl, hd1'', hd2''⟩
                          obtain rfl := eval_var_eq hd1'' rfl; obtain rfl := eval_var_eq hd2'' rfl
                          have hdrop_eq : idx = encodeList idxL := by
                            -- `hbdr` and `hbdr2` both evaluate `drop np args`
                            have det : ∀ n1 {k xs r1 r2 : Val},
                                EvalN p n1 [("n", k), ("xs", xs)] fn_drop.body (Result.val r1) →
                                Eval p [("n", k), ("xs", xs)] fn_drop.body (Result.val r2) → r1 = r2 := by
                              intro n1
                              induction n1 using Nat.strongRecOn with
                              | ind n1 ih1 =>
                                intro k xs r1 r2 hdA hdB
                                rcases evalN_matchE_inv hdA with ⟨_, v1, rfl, hv1, hm1⟩
                                rcases eval_matchE_inv hdB with ⟨v2, hv2, hm2⟩
                                rcases evalN_prim_inv hv1 with ⟨_, vp1, _, hvp1, hp1⟩
                                rcases eval_prim_inv hv2 with ⟨vp2, hvp2, hp2⟩
                                rcases evalListN_2 hvp1 with ⟨_, _, a1, a2, _, _, rfl, ha1, ha2⟩
                                rcases evalList_2 hvp2 with ⟨b1, b2, rfl, hb1, hb2⟩
                                obtain rfl := evalN_var_eq ha1 rfl; obtain rfl := evalN_int_inv ha2
                                obtain rfl := eval_var_eq hb1 rfl; obtain rfl := eval_int_inv hb2
                                rw [hp1] at hp2; injection hp2 with hv12; subst hv12
                                rcases matchN_bool_inv hm1 with ⟨_, _, ⟨rfl, h1T⟩ | ⟨rfl, h1F⟩⟩
                                · rcases match_bool_inv hm2 with ⟨_, h2T⟩ | ⟨hbad, _⟩
                                  · rw [← evalN_var_eq h1T rfl, ← eval_var_eq h2T rfl]
                                  · simp at hbad
                                · rcases match_bool_inv hm2 with ⟨hbad, _⟩ | ⟨_, h2F⟩
                                  · simp at hbad
                                  · rcases evalN_matchE_inv h1F with ⟨_, x1, rfl, hx1, hmx1⟩
                                    rcases eval_matchE_inv h2F with ⟨x2, hx2, hmx2⟩
                                    obtain rfl := evalN_var_eq hx1 rfl; obtain rfl := eval_var_eq hx2 rfl
                                    rcases matchN_con_inv hmx1 with ⟨_, a0, rfl, rfl, hl0, hb0⟩ | ⟨_, rfl, hne1, hmx1'⟩
                                    · rcases a0 with _ | _ <;> try (cases hl0)
                                      rcases match_con_inv hmx2 with ⟨b0, _, hl0', hb0'⟩ | ⟨hne2, _⟩
                                      · rcases b0 with _ | _ <;> try (cases hl0')
                                        rcases evalN_con_inv hb0 with ⟨_, v0, _, hv0, rfl⟩; rw [evalListN_0 hv0]
                                        rcases eval_con_inv hb0' with ⟨v0', hv0', rfl⟩; rw [evalList_0 hv0']
                                      · exact absurd rfl (hne2 [] rfl)
                                    · rcases matchN_con_inv hmx1' with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil1⟩
                                      · rcases a1 with _ | ⟨hd, _ | ⟨tl, _ | _⟩⟩ <;> try (cases hl1)
                                        rcases match_con_inv hmx2 with ⟨_, hbad, _, _⟩ | ⟨_, hmx2'⟩
                                        · simp at hbad
                                        · rcases match_con_inv hmx2' with ⟨b1, hbe, hl1', hb1'⟩ | ⟨hne2, _⟩
                                          · injection hbe with _ hbe'; subst hbe'
                                            rcases evalN_global_inv hb1 with ⟨mg1, vg1, dg1, rfl, hvg1, hlg1, _, hbg1⟩
                                            rcases eval_global_inv hb1' with ⟨vg2, dg2, hvg2, hlg2, _, hbg2⟩
                                            rw [hp.l_drop] at hlg1 hlg2; injection hlg1 with hd1; injection hlg2 with hd2; subst hd1; subst hd2
                                            rcases evalListN_2 hvg1 with ⟨_, _, g1a, g1b, _, _, rfl, hg1a, hg1b⟩
                                            rcases evalList_2 hvg2 with ⟨g2a, g2b, rfl, hg2a, hg2b⟩
                                            obtain rfl := evalN_var_eq hg1b rfl; obtain rfl := eval_var_eq hg2b rfl
                                            rcases evalN_prim_inv hg1a with ⟨_, vs1, _, hvs1, hps1⟩
                                            rcases eval_prim_inv hg2a with ⟨vs2, hvs2, hps2⟩
                                            rcases evalListN_2 hvs1 with ⟨_, _, s1a, s1b, _, _, rfl, hs1a, hs1b⟩
                                            rcases evalList_2 hvs2 with ⟨s2a, s2b, rfl, hs2a, hs2b⟩
                                            obtain rfl := evalN_var_eq hs1a rfl; obtain rfl := evalN_int_inv hs1b
                                            obtain rfl := eval_var_eq hs2a rfl; obtain rfl := eval_int_inv hs2b
                                            rw [hps1] at hps2; injection hps2 with hga; subst hga
                                            exact ih1 mg1 (by omega) hbg1 hbg2
                                          · exact absurd rfl (hne2 [hd, tl] rfl)
                                      · cases hnil1
                            rcases eval_to_evalN hbdr2 with ⟨nd2, hnd2⟩
                            exact det nd2 hnd2 hbdr
                          exact ⟨us, np, names, pctx, lvl, types, ctors, n, ls, args, ls, tk1, nargs, nidx, idxL,
                            rfl, hbh, hbp, hba, hbpal, rfl, hblen', hsum, hbfv, hbtk, hbdr, hdrop_eq, hidxL⟩
                        · simp at hbad5
                    · simp at hbad4
                · simp at hbad3
              · simp at hbad2
          · simp at hbad
      · rcases match_con_inv hmnon with ⟨_, _, _, hbnone⟩ | ⟨_, hnil2⟩
        · rcases eval_con_inv hbnone with ⟨_, _, hbad⟩; simp at hbad
        · cases hnil2
    · cases hmdef with | default _ _ _ _ _ hbnone =>
      rcases eval_con_inv hbnone with ⟨_, _, hbad⟩; simp at hbad
  · cases hnil

/-- Inductive characterization of strict positivity (`positivity`, O-IND-1, I-POS):
    no inductive name in `names` occurs negatively (in the domain of any `Pi` or
    in any index argument of a recursive occurrence). -/
inductive StrictlyPositive (p : Prog) (S : IndSem p) :
    Val → Val → Val → Int → Val → Prop where
  | notRec (E Δ Γ blk ty w names : Val) (nys : Int) :
      S.DefEq E Δ Γ ty w →
      Eval p [("e", w), ("names", names)] fn_mentions_p.body (Result.val (Val.con "False" [])) →
      StrictlyPositive p S (Val.con "Scope" [E, Δ, Γ]) blk ty nys (Val.con "NotRec" [])
  | pi (E Δ Γ blk ty d b b' s' k names pos : Val) (nys : Int) :
      S.DefEq E Δ Γ ty (Val.con "Pi" [d, b]) →
      Eval p [("e", d), ("names", names)] fn_mentions_p.body (Result.val (Val.con "False" [])) →
      Eval p [("s", Val.con "Scope" [E, Δ, Γ]), ("entry", Val.con "LocalDecl" [d])]
        fn_scope_push.body (Result.val s') →
      Eval p [("s", Val.con "Scope" [E, Δ, Γ])] fn_scope_depth.body (Result.val k) →
      Eval p [("body", b), ("k", k)] fn_open_body.body (Result.val b') →
      StrictlyPositive p S s' blk b' (nys + 1) pos →
      StrictlyPositive p S (Val.con "Scope" [E, Δ, Γ]) blk ty nys pos
  | recOcc (E Δ Γ blk ty w j idx : Val) (nys : Int) :
      S.DefEq E Δ Γ ty w →
      BlockOccOk p blk w j idx →
      StrictlyPositive p S (Val.con "Scope" [E, Δ, Γ]) blk ty nys (Val.con "Rec" [Val.int nys, j])

private theorem evalN_positivity_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E Δ Γ blk ty : Val} {nys : Int} {pos : Val},
    EvalN p n [("s", Val.con "Scope" [E, Δ, Γ]), ("blk", blk), ("ty", ty), ("nys", Val.int nys)]
      fn_positivity.body (Result.val pos) →
    StrictlyPositive p S (Val.con "Scope" [E, Δ, Γ]) blk ty nys pos := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E Δ Γ blk ty nys pos h
    rcases evalN_matchE_inv h with ⟨m, vblk, rfl, hvblk, hmblk⟩
    obtain rfl := evalN_var_eq hvblk rfl
    rcases matchN_con_inv hmblk with ⟨m1, bargs, rfl, rfl, hblen, hb1⟩ | ⟨_, _, _, hnil⟩
    · rcases bargs with _ | ⟨us, _ | ⟨npv, _ | ⟨names, _ | ⟨pctx, _ | ⟨lvl, _ | ⟨types, _ | ⟨ctors, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hblen)
      rcases evalN_letE_inv hb1 with ⟨m2, w, rfl, hw, hb2⟩
      rcases evalN_global_inv hw with ⟨_, vsw, dw, _, hvsw, hlw, hlenw, hbw⟩
      rcases evalListN_2 hvsw with ⟨_, _, ws1, wt1, _, _, rfl, hws1, hwt1⟩
      obtain rfl := evalN_var_eq hws1 rfl; obtain rfl := evalN_var_eq hwt1 rfl
      have hdefw := hp.whnfSound hlw hlenw (evalN_to_eval hbw)
      rcases evalN_matchE_inv hb2 with ⟨m3, vnot, rfl, hvnot, hmnot⟩
      rcases matchN_bool_inv hmnot with ⟨_, _, ⟨rfl, hnotT⟩ | ⟨rfl, hnotF⟩⟩
      · rcases evalN_global_inv hvnot with ⟨_, vsn, dn, _, hvsn, hln, _, hbn⟩
        rw [hp.l_not] at hln; injection hln with hdn; subst hdn
        rcases evalListN_1 hvsn with ⟨_, vm1, _, rfl, hvm1⟩
        rcases evalN_not_inv hbn with ⟨_, hbad⟩ | ⟨rfl, _⟩
        · simp at hbad
        · rcases evalN_global_inv hvm1 with ⟨_, vsm, dm, _, hvsm, hlm, _, hbm⟩
          rw [hp.l_mentions_p] at hlm; injection hlm with hdm; subst hdm
          rcases evalListN_2 hvsm with ⟨_, _, m1', m2', _, _, rfl, hm1', hm2'⟩
          obtain rfl := evalN_var_eq hm1' rfl; obtain rfl := evalN_var_eq hm2' rfl
          rcases evalN_con_inv hnotT with ⟨_, vsnr, _, hvsnr, rfl⟩
          rw [evalListN_0 hvsnr]
          exact StrictlyPositive.notRec E Δ Γ _ ty w names nys hdefw (evalN_to_eval hbm)
      · rcases evalN_matchE_inv hnotF with ⟨m4, vw, rfl, hvw, hmw⟩
        obtain rfl := evalN_var_eq hvw rfl
        rcases matchN_con_inv hmw with ⟨m5, pargs, rfl, rfl, hplen, hbpi⟩ | ⟨m5, rfl, _, hmdef⟩
        · rcases pargs with _ | ⟨d, _ | ⟨b, _ | _⟩⟩ <;> try (cases hplen)
          rcases evalN_matchE_inv hbpi with ⟨m6, vmd, rfl, hvmd, hmmd⟩
          rcases matchN_bool_inv hmmd with ⟨_, _, ⟨rfl, habd⟩ | ⟨rfl, hokd⟩⟩
          · exact False.elim (evalN_abort_val_false habd)
          · rcases evalN_global_inv hvmd with ⟨_, vsmd, dmd, _, hvsmd, hlmd, _, hbmd⟩
            rw [hp.l_mentions_p] at hlmd; injection hlmd with hdmd; subst hdmd
            rcases evalListN_2 hvsmd with ⟨_, _, md1, md2, _, _, rfl, hmd1, hmd2⟩
            obtain rfl := evalN_var_eq hmd1 rfl; obtain rfl := evalN_var_eq hmd2 rfl
            rcases evalN_global_inv hokd with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_positivity] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_4 hvsg with ⟨_, _, _, _, g1, g2, g3, g4, _, _, _, _, rfl, hg1, hg2, hg3, hg4⟩
            obtain rfl := evalN_var_eq hg2 rfl
            rcases evalN_prim_inv hg4 with ⟨_, vsa, _, hvsa, hpa⟩
            rcases evalListN_2 hvsa with ⟨_, _, a1, a2, _, _, rfl, ha1, ha2⟩
            obtain rfl := evalN_var_eq ha1 rfl; obtain rfl := evalN_int_inv ha2
            rcases eval_prim_add_inv hpa with ⟨x, y, hx, hy, rfl⟩
            injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
            rcases evalN_global_inv hg1 with ⟨_, vsp1, dp1, _, hvsp1, hlp1, _, hbp1⟩
            rw [hp.l_scope_push] at hlp1; injection hlp1 with hdp1; subst hdp1
            rcases evalListN_2 hvsp1 with ⟨_, _, sp1, sp2, _, _, rfl, hsp1, hsp2⟩
            obtain rfl := evalN_var_eq hsp1 rfl
            rcases evalN_con_inv hsp2 with ⟨_, vld, _, hvld, rfl⟩
            rcases evalListN_1 hvld with ⟨_, vd1, _, rfl, hvd1⟩
            obtain rfl := evalN_var_eq hvd1 rfl
            rcases evalN_global_inv hg3 with ⟨_, vso, do1, _, hvso, hlo, _, hbo⟩
            rw [hp.l_open_body] at hlo; injection hlo with hdo1; subst hdo1
            rcases evalListN_2 hvso with ⟨_, _, ob1, ob2, _, _, rfl, hob1, hob2⟩
            obtain rfl := evalN_var_eq hob1 rfl
            rcases evalN_global_inv hob2 with ⟨_, vsd, dd, _, hvsd, hld, _, hbd⟩
            rw [hp.l_scope_depth] at hld; injection hld with hdd; subst hdd
            rcases evalListN_1 hvsd with ⟨_, sd1, _, rfl, hsd1⟩
            obtain rfl := evalN_var_eq hsd1 rfl
            rcases eval_scope_push_inv (evalN_to_eval hbp1) with ⟨E', Δ', dx, es', hseq, hreq⟩
            injection hseq with _ hargs2; injection hargs2 with hE hargs3
            injection hargs3 with hΔ hargs4; injection hargs4 with hctx _
            subst hE; subst hΔ
            have hbg' : EvalN p mg
                [("s", Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int (dx + 1), Val.con "Cons" [Val.con "LocalDecl" [d], es']]]),
                 ("blk", Val.con "Block" [us, npv, names, pctx, lvl, types, ctors]),
                 ("ty", g3), ("nys", Val.int (nys + 1))]
                fn_positivity.body (Result.val pos) := by
              rw [← hreq]; exact hbg
            have hih := ih mg (by omega) hbg'
            rw [← hreq] at hih
            exact StrictlyPositive.pi E Δ Γ _ ty d b g3 g1 ob2 names pos nys
              hdefw (evalN_to_eval hbmd) (evalN_to_eval hbp1) (evalN_to_eval hbd) (evalN_to_eval hbo) hih
        · rcases matchN_default_inv hmdef with ⟨_, rfl, hbocc⟩
          rcases evalN_matchE_inv hbocc with ⟨_, vocc, _, hvocc, hmocc⟩
          rcases matchN_con_inv hmocc with ⟨_, oargs, _, rfl, holen, hbsome⟩ | ⟨_, _, _, hmnone⟩
          · rcases oargs with _ | ⟨occ, _ | _⟩ <;> try (cases holen)
            rcases evalN_matchE_inv hbsome with ⟨_, vpair, _, hvpair, hmpair⟩
            obtain rfl := evalN_var_eq hvpair rfl
            rcases matchN_con_inv hmpair with ⟨_, pargs, _, rfl, hplen, hbrec⟩ | ⟨_, _, _, hnil2⟩
            · rcases pargs with _ | ⟨j, _ | ⟨idx, _ | _⟩⟩ <;> try (cases hplen)
              rcases evalN_con_inv hbrec with ⟨_, vsr, _, hvsr, rfl⟩
              rcases evalListN_2 hvsr with ⟨_, _, r1, r2, _, _, rfl, hr1, hr2⟩
              obtain rfl := evalN_var_eq hr1 rfl; obtain rfl := evalN_var_eq hr2 rfl
              rcases evalN_global_inv hvocc with ⟨_, vsbo, dbo, _, hvsbo, hlbo, _, hbbo⟩
              rw [hp.l_block_occurrence] at hlbo; injection hlbo with hdbo; subst hdbo
              rcases evalListN_2 hvsbo with ⟨_, _, bo1, bo2, _, _, rfl, hbo1, hbo2⟩
              obtain rfl := evalN_var_eq hbo1 rfl; obtain rfl := evalN_var_eq hbo2 rfl
              exact StrictlyPositive.recOcc E Δ Γ _ ty w j idx nys hdefw
                (eval_block_occurrence_some hp (evalN_to_eval hbbo))
            · cases hnil2
          · rcases matchN_con_inv hmnone with ⟨_, _, _, _, _, hbnone⟩ | ⟨_, _, _, hnil3⟩
            · rcases evalN_matchE_inv hbnone with ⟨_, _, _, _, hmn⟩
              rcases matchN_bool_inv hmn with ⟨_, _, ⟨_, hab1⟩ | ⟨_, hab2⟩⟩
              · exact False.elim (evalN_abort_val_false hab1)
              · exact False.elim (evalN_abort_val_false hab2)
            · cases hnil3
    · cases hnil

/-- **O-IND-1 (Strict Positivity, I-POS):** `block-occurrence` and `positivity` soundness. -/
theorem O_IND_1_positivity_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    (∀ {blk e j idx : Val},
      Eval p [("blk", blk), ("e", e)] fn_block_occurrence.body
        (Result.val (Val.con "Some" [Val.con "MkPair" [j, idx]])) →
      BlockOccOk p blk e j idx) ∧
    (∀ {E Δ Γ blk ty : Val} {nys : Int} {pos : Val},
      Eval p [("s", Val.con "Scope" [E, Δ, Γ]), ("blk", blk), ("ty", ty), ("nys", Val.int nys)]
        fn_positivity.body (Result.val pos) →
      StrictlyPositive p S (Val.con "Scope" [E, Δ, Γ]) blk ty nys pos) :=
  ⟨fun h => eval_block_occurrence_some hp h,
   fun h => let ⟨n, hn⟩ := eval_to_evalN h; evalN_positivity_sound hp n hn⟩

/-! ### 6. Obligation O-IND-2: Constructor Checks & Universe Level Bounds -/

/-- Inductive characterization of `ctor-params` (I-CTOR):
    strips `np - i` manifest `Pi` binders (no reduction), checking `DefEq` against `pctx`. -/
inductive CtorParamsOk (p : Prog) (S : IndSem p) :
    Val → Val → Int → Int → Val → Val → Prop where
  | done (s ty : Val) (np : Int) (sp : Val) :
      CtorParamsOk p S s ty np np sp ty
  | step (E Δ Γ d b pt b' s' sp body : Val) (i np : Int) :
      i ≠ np →
      S.DefEq E Δ Γ d pt →
      Eval p [("s", Val.con "Scope" [E, Δ, Γ]), ("entry", Val.con "LocalDecl" [pt])]
        fn_scope_push.body (Result.val s') →
      Eval p [("body", b), ("k", Val.int i)] fn_open_body.body (Result.val b') →
      CtorParamsOk p S s' b' (i + 1) np sp body →
      CtorParamsOk p S (Val.con "Scope" [E, Δ, Γ]) (Val.con "Pi" [d, b]) i np sp body

private theorem evalN_ctor_params_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E Δ Γ ty : Val} {i np : Int} {sp body : Val},
    EvalN p n [("s", Val.con "Scope" [E, Δ, Γ]), ("ty", ty), ("i", Val.int i), ("p", Val.int np), ("sp", sp)]
      fn_ctor_params.body (Result.val body) →
    CtorParamsOk p S (Val.con "Scope" [E, Δ, Γ]) ty i np sp body := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E Δ Γ ty i np sp body h
    rcases evalN_matchE_inv h with ⟨m, vm, rfl, hvm, hm⟩
    rcases evalN_prim_inv hvm with ⟨_, vsp, _, hvsp, hprim⟩
    rcases evalListN_2 hvsp with ⟨_, _, a1, a2, _, _, rfl, ha1, ha2⟩
    obtain rfl := evalN_var_eq ha1 rfl; obtain rfl := evalN_var_eq ha2 rfl
    rcases eval_prim_intEq_inv hprim with ⟨ix, npy, hix, hnpy, heq⟩
    injection hix with hix'; injection hnpy with hnpy'; subst hix'; subst hnpy'
    rcases matchN_bool_inv hm with ⟨_, _, ⟨rfl, hbt⟩ | ⟨rfl, hbf⟩⟩
    · rcases heq with ⟨_, rfl⟩ | ⟨hbad, _⟩
      · obtain rfl := evalN_var_eq hbt rfl
        exact CtorParamsOk.done _ ty i sp
      · simp at hbad
    · rcases heq with ⟨hbad, _⟩ | ⟨_, hne⟩
      · simp at hbad
      · rcases evalN_matchE_inv hbf with ⟨_, vty, rfl, hvty, hmty⟩
        obtain rfl := evalN_var_eq hvty rfl
        rcases matchN_con_inv hmty with ⟨_, pargs, rfl, rfl, hplen, hbpi⟩ | ⟨_, rfl, _, hmdef⟩
        · rcases pargs with _ | ⟨d, _ | ⟨b, _ | _⟩⟩ <;> try (cases hplen)
          rcases evalN_letE_inv hbpi with ⟨_, pt, rfl, _, hbd⟩
          rcases evalN_matchE_inv hbd with ⟨_, vdeq, rfl, hvdeq, hmdeq⟩
          rcases matchN_bool_inv hmdeq with ⟨_, _, ⟨rfl, hdeqT⟩ | ⟨rfl, hdeqF⟩⟩
          · rcases evalN_global_inv hvdeq with ⟨_, vsd, dd, _, hvsd, hld, hlend, hbd2⟩
            rcases evalListN_3 hvsd with ⟨_, _, _, ds1, ds2, ds3, _, _, _, rfl, hds1, hds2, hds3⟩
            obtain rfl := evalN_var_eq hds1 rfl; obtain rfl := evalN_var_eq hds2 rfl; obtain rfl := evalN_var_eq hds3 rfl
            have hdef := hp.defeqSound hld hlend (evalN_to_eval hbd2)
            rcases evalN_global_inv hdeqT with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_ctor_params] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_5 hvsg with ⟨_, _, _, _, _, g1, g2, g3, g4, g5, _, _, _, _, _, rfl, hg1, hg2, hg3, hg4, hg5⟩
            obtain rfl := evalN_var_eq hg4 rfl; obtain rfl := evalN_var_eq hg5 rfl
            rcases evalN_prim_inv hg3 with ⟨_, vsa, _, hvsa, hpa⟩
            rcases evalListN_2 hvsa with ⟨_, _, p1, p2, _, _, rfl, hp1, hp2⟩
            obtain rfl := evalN_var_eq hp1 rfl; obtain rfl := evalN_int_inv hp2
            rcases eval_prim_add_inv hpa with ⟨x, y, hx, hy, rfl⟩
            injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
            rcases evalN_global_inv hg1 with ⟨_, vsp1, dp1, _, hvsp1, hlp1, _, hbp1⟩
            rw [hp.l_scope_push] at hlp1; injection hlp1 with hdp1; subst hdp1
            rcases evalListN_2 hvsp1 with ⟨_, _, sp1, sp2, _, _, rfl, hsp1, hsp2⟩
            obtain rfl := evalN_var_eq hsp1 rfl
            rcases evalN_con_inv hsp2 with ⟨_, vld, _, hvld, rfl⟩
            rcases evalListN_1 hvld with ⟨_, vpt, _, rfl, hvpt⟩
            obtain rfl := evalN_var_eq hvpt rfl
            rcases evalN_global_inv hg2 with ⟨_, vso, do1, _, hvso, hlo, _, hbo⟩
            rw [hp.l_open_body] at hlo; injection hlo with hdo1; subst hdo1
            rcases evalListN_2 hvso with ⟨_, _, ob1, ob2, _, _, rfl, hob1, hob2⟩
            obtain rfl := evalN_var_eq hob1 rfl; obtain rfl := evalN_var_eq hob2 rfl
            rcases eval_scope_push_inv (evalN_to_eval hbp1) with ⟨E', Δ', dx, es', hseq, hreq⟩
            injection hseq with _ hargs2; injection hargs2 with hE hargs3
            injection hargs3 with hΔ hargs4; subst hE; subst hΔ
            have hbg' : EvalN p mg
                [("s", Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int (dx + 1), Val.con "Cons" [Val.con "LocalDecl" [pt], es']]]),
                 ("ty", g2), ("i", Val.int (i + 1)), ("p", Val.int np), ("sp", sp)]
                fn_ctor_params.body (Result.val body) := by
              rw [← hreq]; exact hbg
            have hih := ih mg (by omega) hbg'
            rw [← hreq] at hih
            exact CtorParamsOk.step E Δ Γ d b pt g2 g1 sp body i np hne hdef
              (evalN_to_eval hbp1) (evalN_to_eval hbo) hih
          · exact False.elim (evalN_abort_val_false hdeqF)
        · rcases matchN_default_inv hmdef with ⟨_, _, hab⟩
          exact False.elim (evalN_abort_val_false hab)

/-- Inductive characterization of `ctor-fields` (O-IND-2, I-UNIV & I-POS):
    every manifest field binder `d` has a sort `sl` satisfying `lvl == 0 ∨ sl ≤ lvl`
    (impredicative `Prop` or `sl ≤ lvl`) and is strictly positive (`StrictlyPositive`). -/
inductive CtorFieldsOk (p : Prog) (S : IndSem p) :
    Val → Val → Val → Val → Val → List Val → List Val → Prop where
  | done (s blk res : Val) :
      (∀ d b, res ≠ Val.con "Pi" [d, b]) →
      CtorFieldsOk p S s blk res s res [] []
  | field (E Δ Γ us np names pctx lvl types ctors d b T sl pos s' k b' sf res : Val)
      (restL restP : List Val) :
      S.HasType E Δ Γ d T →
      S.DefEq E Δ Γ T (Val.con "Sort" [sl]) →
      (S.LevelEquiv lvl (Val.con "Zero" []) ∨ S.LevelLeq sl lvl) →
      StrictlyPositive p S (Val.con "Scope" [E, Δ, Γ])
        (Val.con "Block" [us, np, names, pctx, lvl, types, ctors]) d 0 pos →
      Eval p [("s", Val.con "Scope" [E, Δ, Γ]), ("entry", Val.con "LocalDecl" [d])]
        fn_scope_push.body (Result.val s') →
      Eval p [("s", Val.con "Scope" [E, Δ, Γ])] fn_scope_depth.body (Result.val k) →
      Eval p [("body", b), ("k", k)] fn_open_body.body (Result.val b') →
      CtorFieldsOk p S s' (Val.con "Block" [us, np, names, pctx, lvl, types, ctors]) b' sf res restL restP →
      CtorFieldsOk p S (Val.con "Scope" [E, Δ, Γ])
        (Val.con "Block" [us, np, names, pctx, lvl, types, ctors]) (Val.con "Pi" [d, b])
        sf res (sl :: restL) (pos :: restP)

private theorem evalN_reverse_onto_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {xs acc : List Val} {r : Val},
    EvalN p n [("xs", encodeList xs), ("acc", encodeList acc)] fn_reverse_onto.body (Result.val r) →
    r = encodeList (xs.reverseAux acc) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs acc r h
    rcases evalN_matchE_inv h with ⟨_, vxs, rfl, hvxs, hm⟩
    obtain rfl := evalN_var_eq hvxs rfl
    cases xs with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, a0, rfl, _, hl0, hb⟩ | ⟨_, _, hne, _⟩
      · rcases a0 with _ | _ <;> try (cases hl0)
        exact (evalN_var_eq hb rfl).symm
      · exact absurd rfl (hne [] rfl)
    | cons hd tl =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨_, rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, hv, _, hb⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          rcases evalN_global_inv hb with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
          rw [hp.l_reverse_onto] at hlg; injection hlg with hdg; subst hdg
          rcases evalListN_2 hvsg with ⟨_, _, g1, g2, _, _, rfl, hg1, hg2⟩
          obtain rfl := evalN_var_eq hg1 rfl
          rcases evalN_con_inv hg2 with ⟨_, vsc, _, hvsc, rfl⟩
          rcases evalListN_2 hvsc with ⟨_, _, c1, c2, _, _, rfl, hc1, hc2⟩
          obtain rfl := evalN_var_eq hc1 rfl; obtain rfl := evalN_var_eq hc2 rfl
          exact ih mg (by omega) (acc := hd :: acc) hbg
        · exact absurd rfl (hne [hd, encodeList tl] rfl)

private theorem eval_reverse_inv {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {xs : List Val} {r : Val}
    (h : Eval p [("xs", encodeList xs)] fn_reverse.body (Result.val r)) :
    r = encodeList xs.reverse := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hl, _, hb⟩
  rw [hp.l_reverse_onto] at hl; injection hl with hd; subst hd
  rcases evalList_2 hvs with ⟨v1, v2, rfl, h1, h2⟩
  obtain rfl := eval_var_eq h1 rfl
  rcases eval_con_inv h2 with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
  rcases eval_to_evalN hb with ⟨n, hn⟩
  exact evalN_reverse_onto_inv hp n (acc := []) hn

private theorem evalN_ctor_fields_for_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E Δ Γ us np names pctx lvl types ctors allowHigher ty sf res lvls poss : Val} {accL accP : List Val},
    (allowHigher = Val.con "True" [] → S.LevelEquiv lvl (Val.con "Zero" [])) →
    EvalN p n [("s", Val.con "Scope" [E, Δ, Γ]),
               ("blk", Val.con "Block" [us, np, names, pctx, lvl, types, ctors]),
               ("allow-higher", allowHigher), ("ty", ty),
               ("lvls", encodeList accL), ("poss", encodeList accP)]
      fn_ctor_fields_for.body (Result.val (Val.con "Fields" [sf, res, lvls, poss])) →
    ∃ fL fP,
      lvls = encodeList (accL.reverse ++ fL) ∧
      poss = encodeList (accP.reverse ++ fP) ∧
      CtorFieldsOk p S (Val.con "Scope" [E, Δ, Γ])
        (Val.con "Block" [us, np, names, pctx, lvl, types, ctors]) ty sf res fL fP := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E Δ Γ us np names pctx lvl types ctors allowHigher ty sf res lvls poss accL accP hallow h
    rcases evalN_matchE_inv h with ⟨_, vty, rfl, hvty, hmty⟩
    obtain rfl := evalN_var_eq hvty rfl
    rcases matchN_con_inv hmty with ⟨_, pargs, rfl, rfl, hplen, hbpi⟩ | ⟨_, rfl, hne, hmdef⟩
    · rcases pargs with _ | ⟨d, _ | ⟨b, _ | _⟩⟩ <;> try (cases hplen)
      rcases evalN_matchE_inv hbpi with ⟨_, vblk, rfl, hvblk, hmblk⟩
      obtain rfl := evalN_var_eq hvblk rfl
      rcases matchN_con_inv hmblk with ⟨_, bargs, rfl, hbv, _, hb1⟩ | ⟨_, _, hneB, _⟩
      · injection hbv with _ hba; subst hba
        rcases evalN_letE_inv hb1 with ⟨_, sl, rfl, hsl, hb2⟩
        rcases evalN_global_inv hsl with ⟨_, vsu, du, _, hvsu, hlu, hlenu, hbu⟩
        rcases evalListN_2 hvsu with ⟨_, _, es1, es2, _, _, rfl, hes1, hes2⟩
        obtain rfl := evalN_var_eq hes1 rfl
        rcases evalN_global_inv hes2 with ⟨_, vsi, di, _, hvsi, hli, hleni, hbi⟩
        rcases evalListN_2 hvsi with ⟨_, _, is1, is2, _, _, rfl, his1, his2⟩
        obtain rfl := evalN_var_eq his1 rfl; obtain rfl := evalN_var_eq his2 rfl
        have hty := hp.inferSound hli hleni (evalN_to_eval hbi)
        have hsort := hp.ensureSortSound hlu hlenu (evalN_to_eval hbu)
        -- Universe check (I-UNIV): `or allow-higher (level<= sl lvl)`
        rcases evalN_letE_inv hb2 with ⟨_, _, rfl, huniv, hb3⟩
        have hlv_ok : S.LevelEquiv lvl (Val.con "Zero" []) ∨ S.LevelLeq sl lvl := by
          rcases evalN_matchE_inv huniv with ⟨_, vor, _, hvor, hmor⟩
          rcases matchN_bool_inv hmor with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, hab⟩⟩
          · rcases evalN_matchE_inv hvor with ⟨_, vah, _, hvah, hmah⟩
            obtain rfl := evalN_var_eq hvah rfl
            rcases matchN_bool_inv hmah with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, hleF⟩⟩
            · exact Or.inl (hallow rfl)
            · rcases evalN_global_inv hleF with ⟨_, vslq, dlq, _, hvslq, hllq, _, hblq⟩
              rw [hp.l_level_lt_eq] at hllq; injection hllq with hdlq; subst hdlq
              rcases evalListN_2 hvslq with ⟨_, _, lq1, lq2, _, _, rfl, hlq1, hlq2⟩
              obtain rfl := evalN_var_eq hlq1 rfl; obtain rfl := evalN_var_eq hlq2 rfl
              exact Or.inr (S.levelLeqSound (evalN_to_eval hblq))
          · exact False.elim (evalN_abort_val_false hab)
        -- Positivity check (I-POS)
        rcases evalN_letE_inv hb3 with ⟨_, pos, rfl, hpos, hb4⟩
        rcases evalN_global_inv hpos with ⟨_, vsp, dp, _, hvsp, hlp, _, hbp⟩
        rw [hp.l_positivity] at hlp; injection hlp with hdp; subst hdp
        rcases evalListN_4 hvsp with ⟨_, _, _, _, p1, p2, p3, p4, _, _, _, _, rfl, hp1, hp2, hp3, hp4⟩
        obtain rfl := evalN_var_eq hp1 rfl; obtain rfl := evalN_var_eq hp2 rfl
        obtain rfl := evalN_var_eq hp3 rfl; obtain rfl := evalN_int_inv hp4
        have hpos_ok := evalN_positivity_sound hp _ hbp
        -- Scope depth & recursive call
        rcases evalN_letE_inv hb4 with ⟨_, kv, rfl, hkv, hb5⟩
        rcases evalN_global_inv hkv with ⟨_, vsd, dd, _, hvsd, hld, _, hbd⟩
        rw [hp.l_scope_depth] at hld; injection hld with hdd; subst hdd
        rcases evalListN_1 hvsd with ⟨_, sd1, _, rfl, hsd1⟩; obtain rfl := evalN_var_eq hsd1 rfl
        rcases evalN_global_inv hb5 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
        rw [hp.l_ctor_fields_for] at hlg; injection hlg with hdg; subst hdg
        rcases evalListN_6 hvsg with ⟨_, _, _, _, _, _, g1, g2, g3, g4, g5, g6, _, _, _, _, _, _, rfl, hg1, hg2, hg3, hg4, hg5, hg6⟩
        obtain rfl := evalN_var_eq hg2 rfl; obtain rfl := evalN_var_eq hg3 rfl
        rcases evalN_global_inv hg1 with ⟨_, vsp1, dp1, _, hvsp1, hlp1, _, hbp1⟩
        rw [hp.l_scope_push] at hlp1; injection hlp1 with hdp1; subst hdp1
        rcases evalListN_2 hvsp1 with ⟨_, _, sp1, sp2, _, _, rfl, hsp1, hsp2⟩
        obtain rfl := evalN_var_eq hsp1 rfl
        rcases evalN_con_inv hsp2 with ⟨_, vld, _, hvld, rfl⟩
        rcases evalListN_1 hvld with ⟨_, vd1, _, rfl, hvd1⟩; obtain rfl := evalN_var_eq hvd1 rfl
        rcases evalN_global_inv hg4 with ⟨_, vso, do1, _, hvso, hlo, _, hbo⟩
        rw [hp.l_open_body] at hlo; injection hlo with hdo1; subst hdo1
        rcases evalListN_2 hvso with ⟨_, _, ob1, ob2, _, _, rfl, hob1, hob2⟩
        obtain rfl := evalN_var_eq hob1 rfl; obtain rfl := evalN_var_eq hob2 rfl
        rcases evalN_con_inv hg5 with ⟨_, vscL, _, hvscL, rfl⟩
        rcases evalListN_2 hvscL with ⟨_, _, cl1, cl2, _, _, rfl, hcl1, hcl2⟩
        obtain rfl := evalN_var_eq hcl1 rfl; obtain rfl := evalN_var_eq hcl2 rfl
        rcases evalN_con_inv hg6 with ⟨_, vscP, _, hvscP, rfl⟩
        rcases evalListN_2 hvscP with ⟨_, _, cp1, cp2, _, _, rfl, hcp1, hcp2⟩
        obtain rfl := evalN_var_eq hcp1 rfl; obtain rfl := evalN_var_eq hcp2 rfl
        rcases eval_scope_push_inv (evalN_to_eval hbp1) with ⟨E', Δ', dx, es', hseq, hreq⟩
        injection hseq with _ hargs2; injection hargs2 with hE hargs3
        injection hargs3 with hΔ hargs4; subst hE; subst hΔ
        have hbg' : EvalN p mg
            [("s", Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int (dx + 1), Val.con "Cons" [Val.con "LocalDecl" [d], es']]]),
             ("blk", Val.con "Block" [us, np, names, pctx, lvl, types, ctors]),
             ("allow-higher", allowHigher), ("ty", g4),
             ("lvls", encodeList (sl :: accL)), ("poss", encodeList (pos :: accP))]
            fn_ctor_fields_for.body (Result.val (Val.con "Fields" [sf, res, lvls, poss])) := by
          rw [← hreq]; exact hbg
        rcases ih mg (by omega) hallow hbg' with ⟨fL, fP, hlvls, hposs, hcf⟩
        rw [← hreq] at hcf
        refine ⟨sl :: fL, pos :: fP, ?_, ?_,
          CtorFieldsOk.field E Δ Γ us np names pctx lvl types ctors d b es2 sl pos g1 kv g4 sf res fL fP
            hty hsort hlv_ok hpos_ok (evalN_to_eval hbp1) (evalN_to_eval hbd) (evalN_to_eval hbo) hcf⟩
        · simpa [List.reverse_cons, List.append_assoc] using hlvls
        · simpa [List.reverse_cons, List.append_assoc] using hposs
      · exact absurd rfl (hneB [us, np, names, pctx, lvl, types, ctors] rfl)
    · rcases matchN_default_inv hmdef with ⟨_, _, hb⟩
      rcases evalN_con_inv hb with ⟨_, vsc, _, hvsc, hfld⟩
      rcases evalListN_4 hvsc with ⟨_, _, _, _, c1, c2, c3, c4, _, _, _, _, rfl, hc1, hc2, hc3, hc4⟩
      obtain rfl := evalN_var_eq hc1 rfl; obtain rfl := evalN_var_eq hc2 rfl
      rcases evalN_global_inv hc3 with ⟨_, vsr1, dr1, _, hvsr1, hlr1, _, hbr1⟩
      rw [hp.l_reverse] at hlr1; injection hlr1 with hdr1; subst hdr1
      rcases evalListN_1 hvsr1 with ⟨_, r1, _, rfl, hr1⟩; obtain rfl := evalN_var_eq hr1 rfl
      rcases evalN_global_inv hc4 with ⟨_, vsr2, dr2, _, hvsr2, hlr2, _, hbr2⟩
      rw [hp.l_reverse] at hlr2; injection hlr2 with hdr2; subst hdr2
      rcases evalListN_1 hvsr2 with ⟨_, r2, _, rfl, hr2⟩; obtain rfl := evalN_var_eq hr2 rfl
      have hrL := eval_reverse_inv hp (evalN_to_eval hbr1)
      have hrP := eval_reverse_inv hp (evalN_to_eval hbr2)
      injection hfld with _ hfa; injection hfa with hsf hfa2; injection hfa2 with hres hfa3
      injection hfa3 with hlv hfa4; injection hfa4 with hpo _
      subst hsf; subst hres; subst hlv; subst hpo
      exact ⟨[], [], by simp [hrL], by simp [hrP],
        CtorFieldsOk.done _ _ res (fun d0 b0 heq => absurd rfl (hne [d0, b0] heq))⟩

/-- **O-IND-2 (Universe Bounds & Positivity of Fields, I-UNIV & I-POS):**
    Soundness of `ctor-fields`. -/
theorem O_IND_2_ctor_fields_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E Δ Γ blk ty sf res lvls poss : Val}
    (h : Eval p [("s", Val.con "Scope" [E, Δ, Γ]), ("blk", blk), ("ty", ty),
                 ("lvls", Val.con "Nil" []), ("poss", Val.con "Nil" [])]
      fn_ctor_fields.body (Result.val (Val.con "Fields" [sf, res, lvls, poss]))) :
    ∃ fL fP,
      lvls = encodeList fL ∧ poss = encodeList fP ∧
      CtorFieldsOk p S (Val.con "Scope" [E, Δ, Γ]) blk ty sf res fL fP := by
  rcases eval_matchE_inv h with ⟨vblk, hvblk, hmblk⟩
  obtain rfl := eval_var_eq hvblk rfl
  rcases match_con_inv hmblk with ⟨bargs, rfl, hblen, hb⟩ | ⟨_, hnil⟩
  · rcases bargs with _ | ⟨us, _ | ⟨np, _ | ⟨names, _ | ⟨pctx, _ | ⟨lvl, _ | ⟨types, _ | ⟨ctors, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hblen)
    rcases eval_global_inv hb with ⟨vs, d, hvs, hl, _, hb2⟩
    rw [hp.l_ctor_fields_for] at hl; injection hl with hd; subst hd
    rcases evalList_6 hvs with ⟨a1, a2, a3, a4, a5, a6, rfl, ha1, ha2, ha3, ha4, ha5, ha6⟩
    obtain rfl := eval_var_eq ha1 rfl; obtain rfl := eval_var_eq ha2 rfl
    obtain rfl := eval_var_eq ha4 rfl; obtain rfl := eval_var_eq ha5 rfl; obtain rfl := eval_var_eq ha6 rfl
    have hallow : a3 = Val.con "True" [] → S.LevelEquiv lvl (Val.con "Zero" []) := by
      intro hT; subst hT
      rcases eval_global_inv ha3 with ⟨vsle, dle, hvsle, hlle, _, hble⟩
      rw [hp.l_level_equiv] at hlle; injection hlle with hdle; subst hdle
      rcases evalList_2 hvsle with ⟨l1, l2, rfl, hl1, hl2⟩
      obtain rfl := eval_var_eq hl1 rfl
      rcases eval_con_inv hl2 with ⟨vsz, hvsz, rfl⟩; obtain rfl := evalList_0 hvsz
      exact S.levelEquivSound hble
    rcases eval_to_evalN hb2 with ⟨n, hn⟩
    simpa [encodeList] using evalN_ctor_fields_for_sound hp n (accL := []) (accP := []) hallow hn
  · cases hnil

/-- Postcondition of `check-ctor` (O-IND-2, I-CTOR / I-UNIV / I-POS / I-RESULT). -/
def CtorCheckedOk (p : Prog) (S : IndSem p) (E1 blk : Val) (owner : Int) (tname cidx c info : Val) : Prop :=
  ∃ (us : Val) (np : Int) (names pctx lvl types ctors name ty T u ctele sf res idx : Val)
    (fL fP : List Val) (ls : Val),
    blk = Val.con "Block" [us, Val.int np, names, pctx, lvl, types, ctors] ∧
    c = Val.con "IndCtor" [name, ty] ∧
    S.HasType E1 us (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) ty T ∧
    S.DefEq E1 us (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) T (Val.con "Sort" [u]) ∧
    CtorParamsOk p S (Val.con "Scope" [E1, us, Val.con "Ctx" [Val.int 0, Val.con "Nil" []]])
      ty 0 np (Val.con "Scope" [E1, us, pctx]) ctele ∧
    CtorFieldsOk p S (Val.con "Scope" [E1, us, pctx]) blk ctele sf res fL fP ∧
    Eval p [("e", res)] fn_app_head.body (Result.val (Val.con "Const" [tname, ls])) ∧
    BlockOccOk p blk res (Val.int owner) idx ∧
    info = Val.con "CtorInfo" [name, ty, Val.int owner, cidx, ctele, Val.int fL.length,
                               encodeList fL, encodeList fP, idx]

private theorem eval_check_result_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {s blk : Val} {owner : Int} {tname res idx : Val}
    (h : Eval p [("s", s), ("blk", blk), ("owner", Val.int owner), ("tname", tname), ("res", res)]
      fn_check_result.body (Result.val idx)) :
    (∃ ls, Eval p [("e", res)] fn_app_head.body (Result.val (Val.con "Const" [tname, ls]))) ∧
    BlockOccOk p blk res (Val.int owner) idx := by
  rcases eval_matchE_inv h with ⟨vh, hvh, hmh⟩
  rcases eval_global_inv hvh with ⟨vsh, dh, hvsh, hlh, _, hbh⟩
  rw [hp.l_app_head] at hlh; injection hlh with hdh; subst hdh
  rcases evalList_1 hvsh with ⟨vr, rfl, hvr⟩; obtain rfl := eval_var_eq hvr rfl
  rcases match_con_inv hmh with ⟨cargs, rfl, hclen, hb1⟩ | ⟨_, hmdef⟩
  · rcases cargs with _ | ⟨n, _ | ⟨ls, _ | _⟩⟩ <;> try (cases hclen)
    rcases eval_matchE_inv hb1 with ⟨veq, hveq, hmeq⟩
    rcases match_bool_inv hmeq with ⟨rfl, heqT⟩ | ⟨rfl, hab⟩
    · rcases eval_prim_inv hveq with ⟨vseq, hvseq, hpeq⟩
      rcases evalList_2 hvseq with ⟨a1, a2, rfl, ha1, ha2⟩
      obtain rfl := eval_var_eq ha1 rfl; obtain rfl := eval_var_eq ha2 rfl
      have hnt := eval_prim_eq_true hpeq; subst hnt
      rcases eval_matchE_inv heqT with ⟨vbo, hvbo, hmbo⟩
      rcases match_con_inv hmbo with ⟨bargs, rfl, hblen, hb2⟩ | ⟨_, hnil⟩
      · rcases bargs with _ | ⟨occ, _ | _⟩ <;> try (cases hblen)
        rcases eval_matchE_inv hb2 with ⟨vocc, hvocc, hmocc⟩
        obtain rfl := eval_var_eq hvocc rfl
        rcases match_con_inv hmocc with ⟨pargs, rfl, hplen, hb3⟩ | ⟨_, hnil2⟩
        · rcases pargs with _ | ⟨j, _ | ⟨idx', _ | _⟩⟩ <;> try (cases hplen)
          rcases eval_matchE_inv hb3 with ⟨vj, hvj, hmj⟩
          rcases match_bool_inv hmj with ⟨rfl, hjT⟩ | ⟨rfl, habj⟩
          · obtain rfl := eval_var_eq hjT rfl
            rcases eval_prim_inv hvj with ⟨vsj, hvsj, hpj⟩
            rcases evalList_2 hvsj with ⟨j1, j2, rfl, hj1, hj2⟩
            obtain rfl := eval_var_eq hj1 rfl; obtain rfl := eval_var_eq hj2 rfl
            rcases eval_prim_intEq_inv hpj with ⟨jx, oy, rfl, hoy, ⟨_, hjo⟩ | ⟨hbad, _⟩⟩
            · injection hoy with hoy'; subst hoy'; subst hjo
              rcases eval_global_inv hvbo with ⟨vsbo, dbo, hvsbo, hlbo, _, hbbo⟩
              rw [hp.l_block_occurrence] at hlbo; injection hlbo with hdbo; subst hdbo
              rcases evalList_2 hvsbo with ⟨bo1, bo2, rfl, hbo1, hbo2⟩
              obtain rfl := eval_var_eq hbo1 rfl; obtain rfl := eval_var_eq hbo2 rfl
              exact ⟨⟨ls, hbh⟩, eval_block_occurrence_some hp hbbo⟩
            · simp at hbad
          · exact False.elim (eval_abort_val_false habj)
        · cases hnil2
      · cases hnil
    · exact False.elim (eval_abort_val_false hab)
  · cases hmdef with | default _ _ _ _ _ hab => exact False.elim (eval_abort_val_false hab)

private theorem eval_check_ctor_for_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E1 us : Val} {np : Int} {names pctx lvl types ctors allowHigher : Val}
    {owner : Int} {tname cidx c info : Val}
    (hallow : allowHigher = Val.con "True" [] → S.LevelEquiv lvl (Val.con "Zero" []))
    (h : Eval p [("env1", E1),
                 ("blk", Val.con "Block" [us, Val.int np, names, pctx, lvl, types, ctors]),
                 ("allow-higher", allowHigher),
                 ("owner", Val.int owner), ("tname", tname), ("cidx", cidx), ("c", c)]
      fn_check_ctor_for.body (Result.val info)) :
    CtorCheckedOk p S E1 (Val.con "Block" [us, Val.int np, names, pctx, lvl, types, ctors])
      owner tname cidx c info := by
  rcases eval_matchE_inv h with ⟨vblk, hvblk, hmblk⟩
  obtain rfl := eval_var_eq hvblk rfl
  rcases match_con_inv hmblk with ⟨bargs, hv, _, hb1⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    rcases eval_matchE_inv hb1 with ⟨vc, hvc, hmc⟩
    obtain rfl := eval_var_eq hvc rfl
    rcases match_con_inv hmc with ⟨cargs, rfl, hclen, hb2⟩ | ⟨_, hnil⟩
    · rcases cargs with _ | ⟨name, _ | ⟨ty, _ | _⟩⟩ <;> try (cases hclen)
      rcases eval_letE_inv hb2 with ⟨s1, hs1, hb3⟩
      rcases eval_con_inv hs1 with ⟨vss1, hvss1, rfl⟩
      rcases evalList_3 hvss1 with ⟨s1a, s1b, s1c, rfl, hs1a, hs1b, hs1c⟩
      obtain rfl := eval_var_eq hs1a rfl; obtain rfl := eval_var_eq hs1b rfl
      rcases eval_global_inv hs1c with ⟨vsec, dec, hvsec, hlec, _, hbec⟩
      rw [hp.l_empty_context] at hlec; injection hlec with hdec; subst hdec
      obtain rfl := evalList_0 hvsec
      have hec := eval_empty_context_inv hbec; subst hec
      rcases eval_letE_inv hb3 with ⟨u, hu, hb4⟩
      rcases eval_global_inv hu with ⟨vsu, du, hvsu, hlu, hlenu, hbu⟩
      rcases evalList_2 hvsu with ⟨es1, es2, rfl, hes1, hes2⟩
      obtain rfl := eval_var_eq hes1 rfl
      rcases eval_global_inv hes2 with ⟨vsi, di, hvsi, hli, hleni, hbi⟩
      rcases evalList_2 hvsi with ⟨is1, is2, rfl, his1, his2⟩
      obtain rfl := eval_var_eq his1 rfl; obtain rfl := eval_var_eq his2 rfl
      have hty := hp.inferSound hli hleni hbi
      have hsort := hp.ensureSortSound hlu hlenu hbu
      rcases eval_letE_inv hb4 with ⟨ctele, hctele, hb5⟩
      rcases eval_global_inv hctele with ⟨vscp, dcp, hvscp, hlcp, _, hbcp⟩
      rw [hp.l_ctor_params] at hlcp; injection hlcp with hdcp; subst hdcp
      rcases evalList_5 hvscp with ⟨cp1, cp2, cp3, cp4, cp5, rfl, hcp1, hcp2, hcp3, hcp4, hcp5⟩
      obtain rfl := eval_var_eq hcp1 rfl; obtain rfl := eval_var_eq hcp2 rfl
      obtain rfl := eval_int_inv hcp3; obtain rfl := eval_var_eq hcp4 rfl
      rcases eval_con_inv hcp5 with ⟨vssp, hvssp, rfl⟩
      rcases evalList_3 hvssp with ⟨sp1, sp2, sp3, rfl, hsp1, hsp2, hsp3⟩
      obtain rfl := eval_var_eq hsp1 rfl; obtain rfl := eval_var_eq hsp2 rfl; obtain rfl := eval_var_eq hsp3 rfl
      rcases eval_to_evalN hbcp with ⟨ncp, hbcpN⟩
      have hcp_ok := evalN_ctor_params_sound hp ncp hbcpN
      rcases eval_matchE_inv hb5 with ⟨vcf, hvcf, hmcf⟩
      rcases eval_global_inv hvcf with ⟨vscf, dcf, hvscf, hlcf, _, hbcf⟩
      rw [hp.l_ctor_fields_for] at hlcf; injection hlcf with hdcf; subst hdcf
      rcases evalList_6 hvscf with ⟨cf1, cf2, cf3, cf4, cf5, cf6, rfl, hcf1, hcf2, hcf3, hcf4, hcf5, hcf6⟩
      obtain rfl := eval_var_eq hcf2 rfl; obtain rfl := eval_var_eq hcf3 rfl; obtain rfl := eval_var_eq hcf4 rfl
      rcases eval_con_inv hcf1 with ⟨vss2, hvss2, rfl⟩
      rcases evalList_3 hvss2 with ⟨s2a, s2b, s2c, rfl, hs2a, hs2b, hs2c⟩
      obtain rfl := eval_var_eq hs2a rfl; obtain rfl := eval_var_eq hs2b rfl; obtain rfl := eval_var_eq hs2c rfl
      rcases eval_con_inv hcf5 with ⟨vn1, hvn1, rfl⟩; obtain rfl := evalList_0 hvn1
      rcases eval_con_inv hcf6 with ⟨vn2, hvn2, rfl⟩; obtain rfl := evalList_0 hvn2
      rcases match_con_inv hmcf with ⟨fargs, rfl, hflen, hb6⟩ | ⟨_, hnil2⟩
      · rcases fargs with _ | ⟨sf, _ | ⟨res, _ | ⟨lvls, _ | ⟨poss, _ | _⟩⟩⟩⟩ <;> try (cases hflen)
        rcases eval_to_evalN hbcf with ⟨ncf, hbcfN⟩
        rcases evalN_ctor_fields_for_sound hp ncf (accL := []) (accP := []) hallow hbcfN with ⟨fL, fP, hlv_eq, hpo_eq, hcf_ok⟩
        simp only [List.reverse_nil, List.nil_append] at hlv_eq hpo_eq
        subst hlv_eq; subst hpo_eq
        rcases eval_letE_inv hb6 with ⟨idx, hidx, hb7⟩
        rcases eval_global_inv hidx with ⟨vscr, dcr, hvscr, hlcr, _, hbcr⟩
        rw [hp.l_check_result] at hlcr; injection hlcr with hdcr; subst hdcr
        rcases evalList_5 hvscr with ⟨cr1, cr2, cr3, cr4, cr5, rfl, hcr1, hcr2, hcr3, hcr4, hcr5⟩
        obtain rfl := eval_var_eq hcr1 rfl; obtain rfl := eval_var_eq hcr2 rfl
        obtain rfl := eval_var_eq hcr3 rfl; obtain rfl := eval_var_eq hcr4 rfl; obtain rfl := eval_var_eq hcr5 rfl
        rcases eval_check_result_sound hp hbcr with ⟨⟨ls, hhead⟩, hocc⟩
        rcases eval_con_inv hb7 with ⟨vsci, hvsci, rfl⟩
        rcases evalList_9 hvsci with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, rfl,
          hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9⟩
        obtain rfl := eval_var_eq hi1 rfl; obtain rfl := eval_var_eq hi2 rfl
        obtain rfl := eval_var_eq hi3 rfl; obtain rfl := eval_var_eq hi4 rfl
        obtain rfl := eval_var_eq hi5 rfl; obtain rfl := eval_var_eq hi7 rfl
        obtain rfl := eval_var_eq hi8 rfl; obtain rfl := eval_var_eq hi9 rfl
        rcases eval_global_inv hi6 with ⟨vsl, dl, hvsl, hll, _, hbl⟩
        rw [hp.l_length] at hll; injection hll with hdl; subst hdl
        rcases evalList_1 hvsl with ⟨vl, rfl, hvl⟩; obtain rfl := eval_var_eq hvl rfl
        rcases eval_to_evalN hbl with ⟨nl, hblN⟩
        rcases evalN_length_inv hp nl hblN with ⟨fL', hfL', rfl⟩
        have hfLeq : fL = fL' := encodeList_inj hfL'
        subst hfLeq
        exact ⟨us, np, names, pctx, lvl, types, ctors, name, ty, es2, u, ctele, sf, res, idx, fL, fP, ls,
          rfl, rfl, hty, hsort, hcp_ok, hcf_ok, hhead, hocc, rfl⟩
      · cases hnil2
    · cases hnil
  · exact absurd rfl (hne [us, Val.int np, names, pctx, lvl, types, ctors] rfl)

private theorem evalN_append_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {xs ys : List Val} {r : Val},
    EvalN p n [("xs", encodeList xs), ("ys", encodeList ys)] fn_append.body (Result.val r) →
    r = encodeList (xs ++ ys) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs ys r h
    rcases evalN_matchE_inv h with ⟨_, vxs, rfl, hvxs, hm⟩
    obtain rfl := evalN_var_eq hvxs rfl
    cases xs with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, a0, rfl, _, hl0, hb⟩ | ⟨_, _, hne, _⟩
      · rcases a0 with _ | _ <;> try (cases hl0)
        exact (evalN_var_eq hb rfl).symm
      · exact absurd rfl (hne [] rfl)
    | cons hd tl =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨_, rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, hv, _, hb⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          rcases evalN_con_inv hb with ⟨_, vsc, _, hvsc, rfl⟩
          rcases evalListN_2 hvsc with ⟨_, _, c1, c2, _, _, rfl, hc1, hc2⟩
          obtain rfl := evalN_var_eq hc1 rfl
          rcases evalN_global_inv hc2 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
          rw [hp.l_append] at hlg; injection hlg with hdg; subst hdg
          rcases evalListN_2 hvsg with ⟨_, _, g1, g2, _, _, rfl, hg1, hg2⟩
          obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
          rw [ih mg (by omega) hbg]; rfl
        · exact absurd rfl (hne [hd, encodeList tl] rfl)

private theorem evalN_check_ctor_list_for_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E1 us : Val} {np : Int} {names pctx lvl types ctors allowHigher : Val}
      {owner : Int} {tname : Val} {cidx : Int} {cs : List Val} {r : Val},
    (allowHigher = Val.con "True" [] → S.LevelEquiv lvl (Val.con "Zero" [])) →
    EvalN p n [("env1", E1),
               ("blk", Val.con "Block" [us, Val.int np, names, pctx, lvl, types, ctors]),
               ("allow-higher", allowHigher),
               ("owner", Val.int owner), ("tname", tname), ("cidx", Val.int cidx), ("cs", encodeList cs)]
      fn_check_ctor_list_for.body (Result.val r) →
    ∃ infos, r = encodeList infos ∧ infos.length = cs.length ∧
      (∀ c ∈ cs, ∃ (ci : Int) (info : Val),
        info ∈ infos ∧ CtorCheckedOk p S E1
          (Val.con "Block" [us, Val.int np, names, pctx, lvl, types, ctors]) owner tname (Val.int ci) c info) ∧
      (∀ info ∈ infos, ∃ c ∈ cs, ∃ (ci : Int),
        CtorCheckedOk p S E1
          (Val.con "Block" [us, Val.int np, names, pctx, lvl, types, ctors]) owner tname (Val.int ci) c info) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E1 us np names pctx lvl types ctors allowHigher owner tname cidx cs r hallow h
    rcases evalN_matchE_inv h with ⟨_, vcs, rfl, hvcs, hm⟩
    obtain rfl := evalN_var_eq hvcs rfl
    cases cs with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, a0, rfl, _, hl0, hb⟩ | ⟨_, _, hne, _⟩
      · rcases a0 with _ | _ <;> try (cases hl0)
        rcases evalN_con_inv hb with ⟨_, vsn, _, hvsn, rfl⟩; obtain rfl := evalListN_0 hvsn
        exact ⟨[], rfl, rfl, (fun _ hm' => by cases hm'), (fun _ hm' => by cases hm')⟩
      · exact absurd rfl (hne [] rfl)
    | cons c rest =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨_, rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, hv, _, hb⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          rcases evalN_letE_inv hb with ⟨_, info, rfl, hinfo, hb2⟩
          rcases evalN_global_inv hinfo with ⟨_, vsc, dc, _, hvsc, hlc, _, hbc⟩
          rw [hp.l_check_ctor_for] at hlc; injection hlc with hdc; subst hdc
          rcases evalListN_7 hvsc with ⟨_, _, _, _, _, _, _, a1', a2', a3', a4', a5', a6', a7', _, _, _, _, _, _, _, rfl, ha1', ha2', ha3', ha4', ha5', ha6', ha7'⟩
          obtain rfl := evalN_var_eq ha1' rfl; obtain rfl := evalN_var_eq ha2' rfl
          obtain rfl := evalN_var_eq ha3' rfl; obtain rfl := evalN_var_eq ha4' rfl
          obtain rfl := evalN_var_eq ha5' rfl; obtain rfl := evalN_var_eq ha6' rfl; obtain rfl := evalN_var_eq ha7' rfl
          have hc_ok := eval_check_ctor_for_sound hp hallow (evalN_to_eval hbc)
          rcases evalN_con_inv hb2 with ⟨_, vcons, _, hvcons, rfl⟩
          rcases evalListN_2 hvcons with ⟨_, _, c1, c2, _, _, rfl, hc1, hc2⟩
          obtain rfl := evalN_var_eq hc1 rfl
          rcases evalN_global_inv hc2 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
          rw [hp.l_check_ctor_list_for] at hlg; injection hlg with hdg; subst hdg
          rcases evalListN_7 hvsg with ⟨_, _, _, _, _, _, _, g1, g2, g3, g4, g5, g6, g7, _, _, _, _, _, _, _, rfl, hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩
          obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
          obtain rfl := evalN_var_eq hg3 rfl; obtain rfl := evalN_var_eq hg4 rfl
          obtain rfl := evalN_var_eq hg5 rfl; obtain rfl := evalN_var_eq hg7 rfl
          rcases evalN_prim_inv hg6 with ⟨_, vsa, _, hvsa, hpa⟩
          rcases evalListN_2 hvsa with ⟨_, _, p1, p2, _, _, rfl, hp1, hp2⟩
          obtain rfl := evalN_var_eq hp1 rfl; obtain rfl := evalN_int_inv hp2
          rcases eval_prim_add_inv hpa with ⟨x, y, hx, hy, rfl⟩
          injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
          rcases ih mg (by omega) hallow hbg with ⟨infos, rfl, hlen', hall, hback⟩
          refine ⟨info :: infos, rfl, by simp [hlen'], fun c' hc' => ?_, fun info' hi' => ?_⟩
          · cases hc' with
            | head => exact ⟨cidx, info, List.mem_cons_self, hc_ok⟩
            | tail _ ht =>
              rcases hall c' ht with ⟨ci', info', hmem, hok'⟩
              exact ⟨ci', info', List.mem_cons_of_mem info hmem, hok'⟩
          · cases hi' with
            | head => exact ⟨c, List.mem_cons_self, cidx, hc_ok⟩
            | tail _ ht =>
              rcases hback info' ht with ⟨c', hc', ci', hok'⟩
              exact ⟨c', List.mem_cons_of_mem c hc', ci', hok'⟩
        · exact absurd rfl (hne [c, encodeList rest] rfl)

private theorem evalN_check_type_ctors_for_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E1 us : Val} {np : Int} {names pctx lvl types ctors allowHigher : Val}
      {j : Int} {ts : List Val} {r : Val},
    (allowHigher = Val.con "True" [] → S.LevelEquiv lvl (Val.con "Zero" [])) →
    EvalN p n [("env1", E1),
               ("blk", Val.con "Block" [us, Val.int np, names, pctx, lvl, types, ctors]),
               ("allow-higher", allowHigher),
               ("j", Val.int j), ("types", encodeList ts)]
      fn_check_type_ctors_for.body (Result.val r) →
    ∃ infos, r = encodeList infos ∧
      (∀ t ∈ ts, ∃ tn ty tele nidx csL,
        t = Val.con "TypeInfo" [tn, ty, tele, nidx, encodeList csL] ∧
        ∀ c ∈ csL, ∃ (owner ci : Int) (info : Val),
          info ∈ infos ∧ CtorCheckedOk p S E1
            (Val.con "Block" [us, Val.int np, names, pctx, lvl, types, ctors]) owner tn (Val.int ci) c info) ∧
      (∀ info ∈ infos, ∃ t ∈ ts, ∃ tn ty tele nidx csL c,
        t = Val.con "TypeInfo" [tn, ty, tele, nidx, encodeList csL] ∧ c ∈ csL ∧
        ∃ (owner ci : Int), CtorCheckedOk p S E1
          (Val.con "Block" [us, Val.int np, names, pctx, lvl, types, ctors]) owner tn (Val.int ci) c info) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E1 us np names pctx lvl types ctors allowHigher j ts r hallow h
    rcases evalN_matchE_inv h with ⟨_, vts, rfl, hvts, hm⟩
    obtain rfl := evalN_var_eq hvts rfl
    cases ts with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, a0, rfl, _, hl0, hb⟩ | ⟨_, _, hne, _⟩
      · rcases a0 with _ | _ <;> try (cases hl0)
        rcases evalN_con_inv hb with ⟨_, vsn, _, hvsn, rfl⟩; obtain rfl := evalListN_0 hvsn
        exact ⟨[], rfl, (fun _ hm' => by cases hm'), (fun _ hm' => by cases hm')⟩
      · exact absurd rfl (hne [] rfl)
    | cons t rest =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨_, rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, hv, _, hb⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          rcases evalN_matchE_inv hb with ⟨_, vt, rfl, hvt, hmt⟩
          obtain rfl := evalN_var_eq hvt rfl
          rcases matchN_con_inv hmt with ⟨_, targs, rfl, rfl, htlen, hb2⟩ | ⟨_, _, _, hnil⟩
          · rcases targs with _ | ⟨tn, _ | ⟨ty, _ | ⟨tele, _ | ⟨nidx, _ | ⟨cs, _ | _⟩⟩⟩⟩⟩ <;> try (cases htlen)
            rcases evalN_global_inv hb2 with ⟨_, vsap, dap, rfl, hvsap, hlap, _, hbap⟩
            rw [hp.l_append] at hlap; injection hlap with hdap; subst hdap
            rcases evalListN_2 hvsap with ⟨_, _, ap1, ap2, _, _, rfl, hap1, hap2⟩
            rcases evalN_global_inv hap1 with ⟨mcl, vscl, dcl, _, hvscl, hlcl, _, hbcl⟩
            rw [hp.l_check_ctor_list_for] at hlcl; injection hlcl with hdcl; subst hdcl
            rcases evalListN_7 hvscl with ⟨_, _, _, _, _, _, _, c1, c2, c3, c4, c5, c6, c7, _, _, _, _, _, _, _, rfl, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
            obtain rfl := evalN_var_eq hc1 rfl; obtain rfl := evalN_var_eq hc2 rfl
            obtain rfl := evalN_var_eq hc3 rfl; obtain rfl := evalN_var_eq hc4 rfl
            obtain rfl := evalN_var_eq hc5 rfl; obtain rfl := evalN_int_inv hc6; obtain rfl := evalN_var_eq hc7 rfl
            have hcs_list : ∃ csL, cs = encodeList csL := by
              have aux : ∀ m0 {E1' blk' ah' o' tn' ci' cs' r' : Val},
                  EvalN p m0 [("env1", E1'), ("blk", blk'), ("allow-higher", ah'), ("owner", o'), ("tname", tn'), ("cidx", ci'), ("cs", cs')]
                    fn_check_ctor_list_for.body (Result.val r') → ∃ csL, cs' = encodeList csL := by
                intro m0; induction m0 using Nat.strongRecOn with
                | ind m0 ihm =>
                  intro E1' blk' ah' o' tn' ci' cs' r' h0
                  rcases evalN_matchE_inv h0 with ⟨_, v0, rfl, hv0, hm0⟩
                  obtain rfl := evalN_var_eq hv0 rfl
                  rcases matchN_con_inv hm0 with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hm0'⟩
                  · rcases a0 with _ | _
                    · exact ⟨[], rfl⟩
                    · cases hl0
                  · rcases matchN_con_inv hm0' with ⟨_, a1, rfl, rfl, hl1, hb0⟩ | ⟨_, _, _, hnil0⟩
                    · rcases a1 with _ | ⟨cc, _ | ⟨cr, _ | _⟩⟩ <;> try (cases hl1)
                      rcases evalN_letE_inv hb0 with ⟨_, _, rfl, _, hb0'⟩
                      rcases evalN_con_inv hb0' with ⟨_, vc0, _, hvc0, _⟩
                      rcases evalListN_2 hvc0 with ⟨_, _, _, g0, _, _, rfl, _, hg0⟩
                      rcases evalN_global_inv hg0 with ⟨mg0, vsg0, dg0, rfl, hvsg0, hlg0, _, hbg0⟩
                      rw [hp.l_check_ctor_list_for] at hlg0; injection hlg0 with hdg0; subst hdg0
                      rcases evalListN_7 hvsg0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, cr', _, _, _, _, _, _, _, rfl, _, _, _, _, _, _, hcr'⟩
                      obtain rfl := evalN_var_eq hcr' rfl
                      rcases ihm mg0 (by omega) hbg0 with ⟨restL, rfl⟩
                      exact ⟨cc :: restL, rfl⟩
                    · cases hnil0
              exact aux mcl hbcl
            rcases hcs_list with ⟨csL, rfl⟩
            rcases evalN_check_ctor_list_for_sound hp mcl hallow hbcl with ⟨infos1, rfl, _, hall1, hback1⟩
            rcases evalN_global_inv hap2 with ⟨mrest, vsr, dr, _, hvsr, hlr, _, hbr⟩
            rw [hp.l_check_type_ctors_for] at hlr; injection hlr with hdr; subst hdr
            rcases evalListN_5 hvsr with ⟨_, _, _, _, _, r1, r2, r3, r4, r5, _, _, _, _, _, rfl, hr1, hr2, hr3, hr4, hr5⟩
            obtain rfl := evalN_var_eq hr1 rfl; obtain rfl := evalN_var_eq hr2 rfl
            obtain rfl := evalN_var_eq hr3 rfl; obtain rfl := evalN_var_eq hr5 rfl
            rcases evalN_prim_inv hr4 with ⟨_, vsa, _, hvsa, hpa⟩
            rcases evalListN_2 hvsa with ⟨_, _, p1, p2, _, _, rfl, hp1, hp2⟩
            obtain rfl := evalN_var_eq hp1 rfl; obtain rfl := evalN_int_inv hp2
            rcases eval_prim_add_inv hpa with ⟨x, y, hx, hy, rfl⟩
            injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
            rcases ih mrest (by omega) hallow hbr with ⟨infos2, rfl, hall2, hback2⟩
            have happ := evalN_append_inv hp _ hbap
            refine ⟨infos1 ++ infos2, happ, fun t' ht' => ?_, fun info' hi' => ?_⟩
            · cases ht' with
              | head =>
                refine ⟨tn, ty, tele, nidx, csL, rfl, fun c hc => ?_⟩
                rcases hall1 c hc with ⟨ci, info, hmem, hok⟩
                exact ⟨j, ci, info, List.mem_append_left infos2 hmem, hok⟩
              | tail _ ht =>
                rcases hall2 t' ht with ⟨tn', ty', tele', nidx', csL', rfl, hc2⟩
                refine ⟨tn', ty', tele', nidx', csL', rfl, fun c hc => ?_⟩
                rcases hc2 c hc with ⟨ow, ci, info, hmem, hok⟩
                exact ⟨ow, ci, info, List.mem_append_right infos1 hmem, hok⟩
            · rcases List.mem_append.mp hi' with hi1 | hi2
              · rcases hback1 info' hi1 with ⟨c, hc, ci, hok⟩
                exact ⟨_, List.mem_cons_self, tn, ty, tele, nidx, csL, c, rfl, hc, j, ci, hok⟩
              · rcases hback2 info' hi2 with ⟨t', ht', tn', ty', tele', nidx', csL', c, hteq, hc, ow, ci, hok⟩
                exact ⟨t', List.mem_cons_of_mem _ ht', tn', ty', tele', nidx', csL', c, hteq, hc, ow, ci, hok⟩
          · cases hnil
        · exact absurd rfl (hne [t, encodeList rest] rfl)

private theorem eval_check_ctors_for_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E1 us : Val} {np : Int} {names pctx lvl : Val} {ts : List Val} {ctors allowHigher r : Val}
    (hallow : allowHigher = Val.con "True" [] → S.LevelEquiv lvl (Val.con "Zero" []))
    (h : Eval p [("env1", E1),
                 ("blk", Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList ts, ctors]),
                 ("allow-higher", allowHigher)]
      fn_check_ctors_for.body (Result.val r)) :
    ∃ infos, r = encodeList infos ∧
      (∀ t ∈ ts, ∃ tn ty tele nidx csL,
        t = Val.con "TypeInfo" [tn, ty, tele, nidx, encodeList csL] ∧
        ∀ c ∈ csL, ∃ (owner ci : Int) (info : Val),
          info ∈ infos ∧ CtorCheckedOk p S E1
            (Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList ts, ctors])
            owner tn (Val.int ci) c info) ∧
      (∀ info ∈ infos, ∃ t ∈ ts, ∃ tn ty tele nidx csL c,
        t = Val.con "TypeInfo" [tn, ty, tele, nidx, encodeList csL] ∧ c ∈ csL ∧
        ∃ (owner ci : Int), CtorCheckedOk p S E1
          (Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList ts, ctors])
          owner tn (Val.int ci) c info) := by
  rcases eval_matchE_inv h with ⟨vblk, hvblk, hmblk⟩
  obtain rfl := eval_var_eq hvblk rfl
  rcases match_con_inv hmblk with ⟨bargs, hv, _, hb⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    rcases eval_global_inv hb with ⟨vs, d, hvs, hl, _, hb2⟩
    rw [hp.l_check_type_ctors_for] at hl; injection hl with hd; subst hd
    rcases evalList_5 hvs with ⟨a1, a2, a3, a4, a5, rfl, ha1, ha2, ha3, ha4, ha5⟩
    obtain rfl := eval_var_eq ha1 rfl; obtain rfl := eval_var_eq ha2 rfl
    obtain rfl := eval_var_eq ha3 rfl; obtain rfl := eval_int_inv ha4; obtain rfl := eval_var_eq ha5 rfl
    rcases eval_to_evalN hb2 with ⟨n, hn⟩
    exact evalN_check_type_ctors_for_sound hp n hallow hn
  · exact absurd rfl (hne [us, Val.int np, names, pctx, lvl, encodeList ts, ctors] rfl)

/-- **O-IND-2 (Theorem 2.1):** Top-level soundness of `check-ctors`
    (I-CTOR, I-UNIV, I-POS, I-RESULT). -/
theorem O_IND_2_check_ctors_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E1 us : Val} {np : Int} {names pctx lvl : Val} {ts : List Val} {ctors r : Val}
    (h : Eval p [("env1", E1),
                 ("blk", Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList ts, ctors])]
      fn_check_ctors.body (Result.val r)) :
    ∃ infos, r = encodeList infos ∧
      (∀ t ∈ ts, ∃ tn ty tele nidx csL,
        t = Val.con "TypeInfo" [tn, ty, tele, nidx, encodeList csL] ∧
        ∀ c ∈ csL, ∃ (owner ci : Int) (info : Val),
          info ∈ infos ∧ CtorCheckedOk p S E1
            (Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList ts, ctors])
            owner tn (Val.int ci) c info) ∧
      (∀ info ∈ infos, ∃ t ∈ ts, ∃ tn ty tele nidx csL c,
        t = Val.con "TypeInfo" [tn, ty, tele, nidx, encodeList csL] ∧ c ∈ csL ∧
        ∃ (owner ci : Int), CtorCheckedOk p S E1
          (Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList ts, ctors])
          owner tn (Val.int ci) c info) := by
  rcases eval_matchE_inv h with ⟨vblk, hvblk, hmblk⟩
  obtain rfl := eval_var_eq hvblk rfl
  rcases match_con_inv hmblk with ⟨bargs, hv, _, hb⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    rcases eval_global_inv hb with ⟨vs, d, hvs, hl, _, hb2⟩
    rw [hp.l_check_ctors_for] at hl; injection hl with hd; subst hd
    rcases evalList_3 hvs with ⟨a1, a2, a3, rfl, ha1, ha2, ha3⟩
    obtain rfl := eval_var_eq ha1 rfl; obtain rfl := eval_var_eq ha2 rfl
    have hallow : a3 = Val.con "True" [] → S.LevelEquiv lvl (Val.con "Zero" []) := by
      intro hT; subst hT
      rcases eval_global_inv ha3 with ⟨vsle, dle, hvsle, hlle, _, hble⟩
      rw [hp.l_level_equiv] at hlle; injection hlle with hdle; subst hdle
      rcases evalList_2 hvsle with ⟨l1, l2, rfl, hl1, hl2⟩
      obtain rfl := eval_var_eq hl1 rfl
      rcases eval_con_inv hl2 with ⟨vsz, hvsz, rfl⟩; obtain rfl := evalList_0 hvsz
      exact S.levelEquivSound hble
    exact eval_check_ctors_for_sound hp hallow hb2
  · exact absurd rfl (hne [us, Val.int np, names, pctx, lvl, encodeList ts, ctors] rfl)

/-! ### 7. Obligation O-IND-3: Derived Inductive Flags (`block-rec?`, `block-reflexive?`, `large-elim?`, `k-like?`) -/

/-- **O-IND-3 (`fields-elim-ok-from?`, `fields-elim-ok?`, `large-elim?`, I-ELIM):**
    `large-elim?` returns `(True)` only when `1 ≤ ℓ`, OR the block has 1 type with
    0 constructors, OR 1 constructor whose every field `i` has sort level `== 0`
    or occurs as `(FVar (p + i))` in the constructor's result indices. -/
def FieldsElimOk (S : IndSem p) (c : Val) (np : Int) : Prop :=
  ∃ (n ty o ci ct nf : Val) (lvlsL : List Val) (poss : Val) (idxL : List Val),
    c = Val.con "CtorInfo" [n, ty, o, ci, ct, nf, encodeList lvlsL, poss, encodeList idxL] ∧
    ∀ (i : Nat) (hi : i < lvlsL.length),
      S.LevelEquiv lvlsL[i] (Val.con "Zero" []) ∨ Val.con "FVar" [Val.int (np + i)] ∈ idxL

private theorem evalN_fields_elim_ok_from_true {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {lvlsL idxL : List Val} {k : Int},
    EvalN p n [("lvls", encodeList lvlsL), ("k", Val.int k), ("idx", encodeList idxL)]
      fn_fields_elim_ok_from_p.body (Result.val (Val.con "True" [])) →
    ∀ (i : Nat) (hi : i < lvlsL.length),
      S.LevelEquiv lvlsL[i] (Val.con "Zero" []) ∨ Val.con "FVar" [Val.int (k + i)] ∈ idxL := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro lvlsL idxL k h
    rcases evalN_matchE_inv h with ⟨_, vl, rfl, hvl, hm⟩
    obtain rfl := evalN_var_eq hvl rfl
    cases lvlsL with
    | nil => intro i hi; cases hi
    | cons l rest =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨_, rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, hv, _, hb⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          -- `and (or (level-equiv l (Zero)) (member? (FVar k) idx)) (fields-elim-ok-from? rest (+ k 1) idx)`
          rcases evalN_matchE_inv hb with ⟨_, vor, rfl, hvor, hmor⟩
          rcases matchN_bool_inv hmor with ⟨_, _, ⟨rfl, handT⟩ | ⟨rfl, handF⟩⟩
          · have hl_ok : S.LevelEquiv l (Val.con "Zero" []) ∨ Val.con "FVar" [Val.int k] ∈ idxL := by
              rcases evalN_matchE_inv hvor with ⟨_, vle, _, hvle, hmle⟩
              rcases matchN_bool_inv hmle with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, hleF⟩⟩
              · rcases evalN_global_inv hvle with ⟨_, vsle, dle, _, hvsle, hlle, _, hble⟩
                rw [hp.l_level_equiv] at hlle; injection hlle with hdle; subst hdle
                rcases evalListN_2 hvsle with ⟨_, _, le1, le2, _, _, rfl, hle1, hle2⟩
                obtain rfl := evalN_var_eq hle1 rfl
                rcases evalN_con_inv hle2 with ⟨_, vsz, _, hvsz, rfl⟩; obtain rfl := evalListN_0 hvsz
                exact Or.inl (S.levelEquivSound (evalN_to_eval hble))
              · rcases evalN_global_inv hleF with ⟨mm, vsm, dm, _, hvsm, hlm, _, hbm⟩
                rw [hp.l_member_p] at hlm; injection hlm with hdm; subst hdm
                rcases evalListN_2 hvsm with ⟨_, _, m1, m2, _, _, rfl, hm1, hm2⟩
                obtain rfl := evalN_var_eq hm2 rfl
                rcases evalN_con_inv hm1 with ⟨_, vsf, _, hvsf, rfl⟩
                rcases evalListN_1 hvsf with ⟨_, fk, _, rfl, hfk⟩; obtain rfl := evalN_var_eq hfk rfl
                rcases evalN_member_p_inv hp mm hbm with ⟨_, hmem⟩ | ⟨hbad, _⟩
                · exact Or.inr hmem
                · simp at hbad
            rcases evalN_global_inv handT with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_fields_elim_ok_from_p] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_3 hvsg with ⟨_, _, _, g1, g2, g3, _, _, _, rfl, hg1, hg2, hg3⟩
            obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg3 rfl
            rcases evalN_prim_inv hg2 with ⟨_, vsa, _, hvsa, hpa⟩
            rcases evalListN_2 hvsa with ⟨_, _, p1, p2, _, _, rfl, hp1, hp2⟩
            obtain rfl := evalN_var_eq hp1 rfl; obtain rfl := evalN_int_inv hp2
            rcases eval_prim_add_inv hpa with ⟨x, y, hx, hy, rfl⟩
            injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
            have hrest := ih mg (by omega) hbg
            intro i hi
            cases i with
            | zero => simpa using hl_ok
            | succ i' =>
              have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
              have h := hrest i' hi'
              have hadd : k + 1 + (i' : Int) = k + ((i' + 1 : Nat) : Int) := by omega
              simpa [hadd] using h
          · rcases evalN_con_inv handF with ⟨_, _, _, _, hbad⟩; simp at hbad
        · exact absurd rfl (hne [l, encodeList rest] rfl)

theorem O_IND_3_large_elim_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {us : Val} {np : Int} {names pctx lvl : Val} {ts cs : List Val}
    (h : Eval p [("blk", Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList ts, encodeList cs])]
      fn_large_elim_p.body (Result.val (Val.con "True" []))) :
    S.LevelLeq (Val.con "Succ" [Val.con "Zero" []]) lvl ∨
    (ts.length = 1 ∧ (cs = [] ∨ ∃ c, cs = [c] ∧
      ∀ n ty o ci ct nf lvlsL poss idxL,
        c = Val.con "CtorInfo" [n, ty, o, ci, ct, nf, encodeList lvlsL, poss, encodeList idxL] →
        FieldsElimOk S c np)) := by
  rcases eval_matchE_inv h with ⟨vblk, hvblk, hmblk⟩
  obtain rfl := eval_var_eq hvblk rfl
  rcases match_con_inv hmblk with ⟨bargs, hv, _, hb⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    rcases eval_matchE_inv hb with ⟨vlq, hvlq, hmlq⟩
    rcases match_bool_inv hmlq with ⟨rfl, _⟩ | ⟨rfl, hlqF⟩
    · rcases eval_global_inv hvlq with ⟨vs, d, hvs, hl, _, hbl⟩
      rw [hp.l_level_lt_eq] at hl; injection hl with hd; subst hd
      rcases evalList_2 hvs with ⟨a1, a2, rfl, ha1, ha2⟩
      obtain rfl := eval_var_eq ha2 rfl
      rcases eval_con_inv ha1 with ⟨vss, hvss, rfl⟩
      rcases evalList_1 hvss with ⟨vz, rfl, hvz⟩
      rcases eval_con_inv hvz with ⟨vsz, hvsz, rfl⟩; obtain rfl := evalList_0 hvsz
      exact Or.inl (S.levelLeqSound hbl)
    · rcases eval_matchE_inv hlqF with ⟨vlen, hvlen, hmlen⟩
      rcases match_bool_inv hmlen with ⟨rfl, hlenT⟩ | ⟨rfl, hlenF⟩
      · rcases eval_prim_inv hvlen with ⟨vseq, hvseq, hpeq⟩
        rcases evalList_2 hvseq with ⟨e1, e2, rfl, he1, he2⟩
        obtain rfl := eval_int_inv he2
        rcases eval_global_inv he1 with ⟨vsl, dl, hvsl, hll, _, hbl⟩
        rw [hp.l_length] at hll; injection hll with hdl; subst hdl
        rcases evalList_1 hvsl with ⟨vt, rfl, hvt⟩; obtain rfl := eval_var_eq hvt rfl
        rcases eval_to_evalN hbl with ⟨nl, hblN⟩
        rcases evalN_length_inv hp nl hblN with ⟨ts', hts', rfl⟩
        have hteq : ts = ts' := encodeList_inj hts'
        subst hteq
        rcases eval_prim_intEq_inv hpeq with ⟨x, y, hx, hy, ⟨_, hxy⟩ | ⟨hbad, _⟩⟩
        · injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
          have hts1 : ts.length = 1 := by omega
          rcases eval_matchE_inv hlenT with ⟨vcs, hvcs, hmcs⟩
          obtain rfl := eval_var_eq hvcs rfl
          cases cs with
          | nil => exact Or.inr ⟨hts1, Or.inl rfl⟩
          | cons c more =>
            rcases match_con_inv hmcs with ⟨_, hv0, _, _⟩ | ⟨_, hmcs2⟩
            · simp [encodeList] at hv0
            · rcases match_con_inv hmcs2 with ⟨cargs, hv1, _, hb1⟩ | ⟨hne2, _⟩
              · injection hv1 with _ hca; subst hca
                rcases eval_matchE_inv hb1 with ⟨veq, hveq, hmeq⟩
                rcases match_bool_inv hmeq with ⟨rfl, heqT⟩ | ⟨rfl, heqF⟩
                · rcases eval_prim_inv hveq with ⟨vsp, hvsp, hpp⟩
                  rcases evalList_2 hvsp with ⟨p1, p2, rfl, hp1, hp2⟩
                  obtain rfl := eval_var_eq hp1 rfl
                  rcases eval_con_inv hp2 with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
                  have hmnil := eval_prim_eq_true hpp
                  have hmore : more = [] := by cases more with | nil => rfl | cons _ _ => simp [encodeList] at hmnil
                  subst hmore
                  refine Or.inr ⟨hts1, Or.inr ⟨c, rfl, fun n ty o ci ct nf lvlsL poss idxL hc => ?_⟩⟩
                  subst hc
                  rcases eval_global_inv heqT with ⟨vsf, df, hvsf, hlf, _, hbf⟩
                  rw [hp.l_fields_elim_ok_p] at hlf; injection hlf with hdf; subst hdf
                  rcases evalList_2 hvsf with ⟨f1, f2, rfl, hf1, hf2⟩
                  obtain rfl := eval_var_eq hf1 rfl; obtain rfl := eval_var_eq hf2 rfl
                  rcases eval_matchE_inv hbf with ⟨vc2, hvc2, hmc2⟩
                  obtain rfl := eval_var_eq hvc2 rfl
                  rcases match_con_inv hmc2 with ⟨ciargs, hvci, _, hbci⟩ | ⟨hne3, _⟩
                  · injection hvci with _ hcia; subst hcia
                    rcases eval_global_inv hbci with ⟨vsff, dff, hvsff, hlff, _, hbff⟩
                    rw [hp.l_fields_elim_ok_from_p] at hlff; injection hlff with hdff; subst hdff
                    rcases evalList_3 hvsff with ⟨ff1, ff2, ff3, rfl, hff1, hff2, hff3⟩
                    obtain rfl := eval_var_eq hff1 rfl; obtain rfl := eval_var_eq hff2 rfl; obtain rfl := eval_var_eq hff3 rfl
                    rcases eval_to_evalN hbff with ⟨nff, hbffN⟩
                    exact ⟨n, ty, o, ci, ct, nf, lvlsL, poss, idxL, rfl, evalN_fields_elim_ok_from_true hp nff hbffN⟩
                  · exact absurd rfl (hne3 [n, ty, o, ci, ct, nf, encodeList lvlsL, poss, encodeList idxL] rfl)
                · rcases eval_con_inv heqF with ⟨_, _, hbad2⟩; simp at hbad2
              · exact absurd rfl (hne2 [c, encodeList more] rfl)
        · simp at hbad
      · rcases eval_con_inv hlenF with ⟨_, _, hbad⟩; simp at hbad
  · exact absurd rfl (hne [us, Val.int np, names, pctx, lvl, encodeList ts, encodeList cs] rfl)

/-- **O-IND-3 (`k-like?`, I-K):**
    `k-like?` returns `(True)` only when `ℓ == 0` (`Prop`), `|types| = 1`, and
    there is exactly 1 constructor with 0 fields. -/
theorem O_IND_3_k_like_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {us : Val} {np : Int} {names pctx lvl : Val} {ts cs : List Val}
    (h : Eval p [("blk", Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList ts, encodeList cs])]
      fn_k_like_p.body (Result.val (Val.con "True" []))) :
    S.LevelEquiv lvl (Val.con "Zero" []) ∧ ts.length = 1 ∧
    ∃ n ty o ci ct lv poss idx,
      cs = [Val.con "CtorInfo" [n, ty, o, ci, ct, Val.int 0, lv, poss, idx]] := by
  rcases eval_matchE_inv h with ⟨vblk, hvblk, hmblk⟩
  obtain rfl := eval_var_eq hvblk rfl
  rcases match_con_inv hmblk with ⟨bargs, hv, _, hb⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    rcases eval_matchE_inv hb with ⟨vle, hvle, hmle⟩
    rcases match_bool_inv hmle with ⟨rfl, hleT⟩ | ⟨rfl, hleF⟩
    · rcases eval_global_inv hvle with ⟨vs, d, hvs, hl, _, hbl⟩
      rw [hp.l_level_equiv] at hl; injection hl with hd; subst hd
      rcases evalList_2 hvs with ⟨a1, a2, rfl, ha1, ha2⟩
      obtain rfl := eval_var_eq ha1 rfl
      rcases eval_con_inv ha2 with ⟨vsz, hvsz, rfl⟩; obtain rfl := evalList_0 hvsz
      have hprop := S.levelEquivSound hbl
      rcases eval_matchE_inv hleT with ⟨vlen, hvlen, hmlen⟩
      rcases match_bool_inv hmlen with ⟨rfl, hlenT⟩ | ⟨rfl, hlenF⟩
      · rcases eval_prim_inv hvlen with ⟨vseq, hvseq, hpeq⟩
        rcases evalList_2 hvseq with ⟨e1, e2, rfl, he1, he2⟩
        obtain rfl := eval_int_inv he2
        rcases eval_global_inv he1 with ⟨vsl, dl, hvsl, hll, _, hbl2⟩
        rw [hp.l_length] at hll; injection hll with hdl; subst hdl
        rcases evalList_1 hvsl with ⟨vt, rfl, hvt⟩; obtain rfl := eval_var_eq hvt rfl
        rcases eval_to_evalN hbl2 with ⟨nl, hblN⟩
        rcases evalN_length_inv hp nl hblN with ⟨ts', hts', rfl⟩
        have hteq : ts = ts' := encodeList_inj hts'
        subst hteq
        rcases eval_prim_intEq_inv hpeq with ⟨x, y, hx, hy, ⟨_, hxy⟩ | ⟨hbad, _⟩⟩
        · injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
          have hts1 : ts.length = 1 := by omega
          rcases eval_matchE_inv hlenT with ⟨vcs, hvcs, hmcs⟩
          obtain rfl := eval_var_eq hvcs rfl
          cases cs with
          | nil =>
            rcases match_con_inv hmcs with ⟨_, hv0, _, _⟩ | ⟨_, hmcs2⟩
            · simp [encodeList] at hv0
            · rcases match_con_inv hmcs2 with ⟨_, _, _, hbf⟩ | ⟨_, hnil⟩
              · rcases eval_con_inv hbf with ⟨_, _, hbad2⟩; simp at hbad2
              · cases hnil
          | cons c more =>
            rcases match_con_inv hmcs with ⟨cargs, hv1, _, hb1⟩ | ⟨hne2, _⟩
            · injection hv1 with _ hca; subst hca
              rcases eval_matchE_inv hb1 with ⟨veq, hveq, hmeq⟩
              rcases match_bool_inv hmeq with ⟨rfl, heqT⟩ | ⟨rfl, heqF⟩
              · rcases eval_prim_inv hveq with ⟨vsp, hvsp, hpp⟩
                rcases evalList_2 hvsp with ⟨p1, p2, rfl, hp1, hp2⟩
                obtain rfl := eval_var_eq hp1 rfl
                rcases eval_con_inv hp2 with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
                have hmnil := eval_prim_eq_true hpp
                have hmore : more = [] := by cases more with | nil => rfl | cons _ _ => simp [encodeList] at hmnil
                subst hmore
                rcases eval_matchE_inv heqT with ⟨vc2, hvc2, hmc2⟩
                obtain rfl := eval_var_eq hvc2 rfl
                rcases match_con_inv hmc2 with ⟨ciargs, rfl, hcilen, hbci⟩ | ⟨_, hnil⟩
                · rcases ciargs with _ | ⟨n, _ | ⟨ty, _ | ⟨o, _ | ⟨ci, _ | ⟨ct, _ | ⟨nf, _ | ⟨lv, _ | ⟨poss, _ | ⟨idx, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hcilen)
                  rcases eval_prim_inv hbci with ⟨vsnf, hvsnf, hpnf⟩
                  rcases evalList_2 hvsnf with ⟨n1, n2, rfl, hn1, hn2⟩
                  obtain rfl := eval_var_eq hn1 rfl; obtain rfl := eval_int_inv hn2
                  rcases eval_prim_intEq_inv hpnf with ⟨nx, ny, rfl, hny, ⟨_, hnx0⟩ | ⟨hbad3, _⟩⟩
                  · injection hny with hny'; subst hny'; subst hnx0
                    exact ⟨hprop, hts1, n, ty, o, ci, ct, lv, poss, idx, rfl⟩
                  · simp at hbad3
                · cases hnil
              · rcases eval_con_inv heqF with ⟨_, _, hbad2⟩; simp at hbad2
            · exact absurd rfl (hne2 [c, encodeList more] rfl)
        · simp at hbad
      · rcases eval_con_inv hlenF with ⟨_, _, hbad⟩; simp at hbad
    · rcases eval_con_inv hleF with ⟨_, _, hbad⟩; simp at hbad
  · exact absurd rfl (hne [us, Val.int np, names, pctx, lvl, encodeList ts, encodeList cs] rfl)

/-- Membership in a KC `Cons`-list prefix (does not require inspecting the tail). -/
inductive MemKC (x : Val) : Val → Prop where
  | head (tl : Val) : MemKC x (Val.con "Cons" [x, tl])
  | tail (hd tl : Val) : MemKC x tl → MemKC x (Val.con "Cons" [hd, tl])

private theorem evalN_all_p_false_mem {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {fn xs : Val},
    EvalN p n [("p", fn), ("xs", xs)] fn_all_p.body (Result.val (Val.con "False" [])) →
    ∃ x, MemKC x xs ∧
      Eval p [("f", fn), ("x", x)] (Expr.call (Expr.var "f") [Expr.var "x"]) (Result.val (Val.con "False" [])) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fn xs h
    rcases evalN_matchE_inv h with ⟨_, vxs, rfl, hvxs, hm⟩
    obtain rfl := evalN_var_eq hvxs rfl
    rcases matchN_con_inv hm with ⟨_, a0, rfl, rfl, hl0, hb0⟩ | ⟨_, rfl, _, hm2⟩
    · rcases a0 with _ | _ <;> try (cases hl0)
      rcases evalN_con_inv hb0 with ⟨_, _, _, _, hbad⟩; simp at hbad
    · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil⟩
      · rcases a1 with _ | ⟨hd, _ | ⟨tl, _ | _⟩⟩ <;> try (cases hl1)
        rcases evalN_matchE_inv hb1 with ⟨_, vc, rfl, hvc, hmc⟩
        rcases evalN_call_inv hvc with ⟨_, ps, bd, ce, vsc, _, hfn, hvsc, hlen, hcb⟩
        have hfn' := evalN_var_eq hfn rfl
        rcases evalListN_1 hvsc with ⟨_, vx, _, rfl, hvx⟩; obtain rfl := evalN_var_eq hvx rfl
        have hcall : Eval p [("f", fn), ("x", hd)] (Expr.call (Expr.var "f") [Expr.var "x"]) (Result.val vc) :=
          Eval.call [("f", fn), ("x", hd)] (Expr.var "f") [Expr.var "x"] ps bd ce [hd] (Result.val vc)
            (Eval.var _ _ _ (by rw [hfn']; rfl))
            (EvalList.cons _ _ _ _ _ (Eval.var _ _ _ rfl) (EvalList.nil _))
            hlen (evalN_to_eval hcb)
        rcases matchN_bool_inv hmc with ⟨_, _, ⟨rfl, hcT⟩ | ⟨rfl, hcF⟩⟩
        · rcases evalN_global_inv hcT with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
          rw [hp.l_all_p] at hlg; injection hlg with hdg; subst hdg
          rcases evalListN_2 hvsg with ⟨_, _, g1, g2, _, _, rfl, hg1, hg2⟩
          obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
          rcases ih mg (by omega) hbg with ⟨x, hmem, hx⟩
          exact ⟨x, MemKC.tail hd tl hmem, hx⟩
        · exact ⟨hd, MemKC.head tl, hcall⟩
      · cases hnil

/-- **O-IND-3 (`block-rec?` and `block-reflexive?`):**
    `block-rec?` returns `(True)` only when some constructor has a non-`NotRec` (i.e. recursive) field;
    `block-reflexive?` returns `(True)` only when some constructor has a `(Rec nys _)` field with `nys ≠ 0`. -/
theorem O_IND_3_block_flags_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {us np names pctx lvl types : Val} {cs : List Val} :
    (Eval p [("blk", Val.con "Block" [us, np, names, pctx, lvl, types, encodeList cs])]
      fn_block_rec_p.body (Result.val (Val.con "True" [])) →
      ∃ c ∈ cs, ∃ n ty o ci ct nf lv poss idx x,
        c = Val.con "CtorInfo" [n, ty, o, ci, ct, nf, lv, poss, idx] ∧
        MemKC x poss ∧ x ≠ Val.con "NotRec" []) ∧
    (Eval p [("blk", Val.con "Block" [us, np, names, pctx, lvl, types, encodeList cs])]
      fn_block_reflexive_p.body (Result.val (Val.con "True" [])) →
      ∃ c ∈ cs, ∃ (n ty o ci ct nf lv poss idx : Val) (nys : Int) (j : Val),
        c = Val.con "CtorInfo" [n, ty, o, ci, ct, nf, lv, poss, idx] ∧
        MemKC (Val.con "Rec" [Val.int nys, j]) poss ∧ nys ≠ 0) := by
  constructor
  · intro h
    rcases eval_matchE_inv h with ⟨vblk, hvblk, hmblk⟩
    obtain rfl := eval_var_eq hvblk rfl
    rcases match_con_inv hmblk with ⟨bargs, hv, _, hb⟩ | ⟨hne, _⟩
    · injection hv with _ hba; subst hba
      rcases eval_global_inv hb with ⟨vsn, dn, hvsn, hln, _, hbn⟩
      rw [hp.l_not] at hln; injection hln with hdn; subst hdn
      rcases evalList_1 hvsn with ⟨val, rfl, hval⟩
      rcases eval_not_inv hbn with ⟨_, hbad⟩ | ⟨rfl, _⟩
      · simp at hbad
      · rcases eval_global_inv hval with ⟨vsa, da, hvsa, hla, _, hba⟩
        rw [hp.l_all_p] at hla; injection hla with hda; subst hda
        rcases evalList_2 hvsa with ⟨fn1, cs1, rfl, hfn1, hcs1⟩
        have hlam := eval_lam_inv hfn1; subst hlam
        obtain rfl := eval_var_eq hcs1 rfl
        rcases eval_to_evalN hba with ⟨nA, hbaN⟩
        rcases evalN_all_p_inv hp nA hbaN with ⟨hbad, _⟩ | ⟨_, c, hc, hcf⟩
        · simp at hbad
        · rcases eval_call_inv hcf with ⟨ps, bd, ce, vsx, hfnx, hvsx, _, hbx⟩
          have hfeq := eval_var_eq hfnx rfl; injection hfeq with hps hbd hce; subst hps; subst hbd; subst hce
          rcases evalList_1 hvsx with ⟨vx, rfl, hvx⟩; obtain rfl := eval_var_eq hvx rfl
          rcases eval_matchE_inv hbx with ⟨vc, hvc, hmc⟩; obtain rfl := eval_var_eq hvc rfl
          rcases match_con_inv hmc with ⟨ciargs, rfl, hcilen, hbci⟩ | ⟨_, hnil⟩
          · rcases ciargs with _ | ⟨n, _ | ⟨ty, _ | ⟨o, _ | ⟨ci, _ | ⟨ct, _ | ⟨nf, _ | ⟨lv, _ | ⟨poss, _ | ⟨idx, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hcilen)
            rcases eval_global_inv hbci with ⟨vsa2, da2, hvsa2, hla2, _, hba2⟩
            rw [hp.l_all_p] at hla2; injection hla2 with hda2; subst hda2
            rcases evalList_2 hvsa2 with ⟨fn2, p2, rfl, hfn2, hp2⟩
            have hlam2 := eval_lam_inv hfn2; subst hlam2
            obtain rfl := eval_var_eq hp2 rfl
            rcases eval_to_evalN hba2 with ⟨nP, hba2N⟩
            rcases evalN_all_p_false_mem hp nP hba2N with ⟨x, hmem, hx⟩
            rcases eval_call_inv hx with ⟨ps2, bd2, ce2, vsx2, hfn2', hvsx2, _, hbx2⟩
            have hfeq2 := eval_var_eq hfn2' rfl; injection hfeq2 with hps2 hbd2 hce2; subst hps2; subst hbd2; subst hce2
            rcases evalList_1 hvsx2 with ⟨vx2, rfl, hvx2⟩; obtain rfl := eval_var_eq hvx2 rfl
            rcases eval_matchE_inv hbx2 with ⟨vx3, hvx3, hmx3⟩; obtain rfl := eval_var_eq hvx3 rfl
            rcases match_con_inv hmx3 with ⟨_, _, _, hbt⟩ | ⟨hne2, _⟩
            · rcases eval_con_inv hbt with ⟨_, _, hbad2⟩; simp at hbad2
            · exact ⟨_, hc, n, ty, o, ci, ct, nf, lv, poss, idx, x, rfl, hmem, fun heq => absurd rfl (hne2 [] heq)⟩
          · cases hnil
    · exact absurd rfl (hne [us, np, names, pctx, lvl, types, encodeList cs] rfl)
  · intro h
    rcases eval_matchE_inv h with ⟨vblk, hvblk, hmblk⟩
    obtain rfl := eval_var_eq hvblk rfl
    rcases match_con_inv hmblk with ⟨bargs, hv, _, hb⟩ | ⟨hne, _⟩
    · injection hv with _ hba; subst hba
      rcases eval_global_inv hb with ⟨vsn, dn, hvsn, hln, _, hbn⟩
      rw [hp.l_not] at hln; injection hln with hdn; subst hdn
      rcases evalList_1 hvsn with ⟨val, rfl, hval⟩
      rcases eval_not_inv hbn with ⟨_, hbad⟩ | ⟨rfl, _⟩
      · simp at hbad
      · rcases eval_global_inv hval with ⟨vsa, da, hvsa, hla, _, hba⟩
        rw [hp.l_all_p] at hla; injection hla with hda; subst hda
        rcases evalList_2 hvsa with ⟨fn1, cs1, rfl, hfn1, hcs1⟩
        have hlam := eval_lam_inv hfn1; subst hlam
        obtain rfl := eval_var_eq hcs1 rfl
        rcases eval_to_evalN hba with ⟨nA, hbaN⟩
        rcases evalN_all_p_inv hp nA hbaN with ⟨hbad, _⟩ | ⟨_, c, hc, hcf⟩
        · simp at hbad
        · rcases eval_call_inv hcf with ⟨ps, bd, ce, vsx, hfnx, hvsx, _, hbx⟩
          have hfeq := eval_var_eq hfnx rfl; injection hfeq with hps hbd hce; subst hps; subst hbd; subst hce
          rcases evalList_1 hvsx with ⟨vx, rfl, hvx⟩; obtain rfl := eval_var_eq hvx rfl
          rcases eval_matchE_inv hbx with ⟨vc, hvc, hmc⟩; obtain rfl := eval_var_eq hvc rfl
          rcases match_con_inv hmc with ⟨ciargs, rfl, hcilen, hbci⟩ | ⟨_, hnil⟩
          · rcases ciargs with _ | ⟨n, _ | ⟨ty, _ | ⟨o, _ | ⟨ci, _ | ⟨ct, _ | ⟨nf, _ | ⟨lv, _ | ⟨poss, _ | ⟨idx, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hcilen)
            rcases eval_global_inv hbci with ⟨vsa2, da2, hvsa2, hla2, _, hba2⟩
            rw [hp.l_all_p] at hla2; injection hla2 with hda2; subst hda2
            rcases evalList_2 hvsa2 with ⟨fn2, p2, rfl, hfn2, hp2⟩
            have hlam2 := eval_lam_inv hfn2; subst hlam2
            obtain rfl := eval_var_eq hp2 rfl
            rcases eval_to_evalN hba2 with ⟨nP, hba2N⟩
            rcases evalN_all_p_false_mem hp nP hba2N with ⟨x, hmem, hx⟩
            rcases eval_call_inv hx with ⟨ps2, bd2, ce2, vsx2, hfn2', hvsx2, _, hbx2⟩
            have hfeq2 := eval_var_eq hfn2' rfl; injection hfeq2 with hps2 hbd2 hce2; subst hps2; subst hbd2; subst hce2
            rcases evalList_1 hvsx2 with ⟨vx2, rfl, hvx2⟩; obtain rfl := eval_var_eq hvx2 rfl
            rcases eval_matchE_inv hbx2 with ⟨vx3, hvx3, hmx3⟩; obtain rfl := eval_var_eq hvx3 rfl
            rcases match_con_inv hmx3 with ⟨rargs, rfl, hrlen, hbr⟩ | ⟨_, hmdef⟩
            · rcases rargs with _ | ⟨nys, _ | ⟨j, _ | _⟩⟩ <;> try (cases hrlen)
              rcases eval_prim_inv hbr with ⟨vsn0, hvsn0, hpn0⟩
              rcases evalList_2 hvsn0 with ⟨z1, z2, rfl, hz1, hz2⟩
              obtain rfl := eval_var_eq hz1 rfl; obtain rfl := eval_int_inv hz2
              rcases eval_prim_intEq_inv hpn0 with ⟨nx, ny, rfl, hny, ⟨hbad2, _⟩ | ⟨_, hne0⟩⟩
              · simp at hbad2
              · injection hny with hny'; subst hny'
                exact ⟨_, hc, n, ty, o, ci, ct, nf, lv, poss, idx, nx, j, rfl, hmem, hne0⟩
            · cases hmdef with | default _ _ _ _ _ hbt => rcases eval_con_inv hbt with ⟨_, _, hbad2⟩; simp at hbad2
          · cases hnil
    · exact absurd rfl (hne [us, np, names, pctx, lvl, types, encodeList cs] rfl)

/-! ### 8. Obligation O-IND-6: Projection, Structure-like, and Inductive-Prop (`kernel/env.kc`) -/

/-- **O-IND-6 (`projectable?`, SPEC §4.9 T-PROJ):**
    `projectable? env name` returns `(Some (MkPair k cinfo))` only when `name` is an
    `InductiveK` of `env` with `nidx = 0` and exactly one constructor `c` which is a `CtorK` in `env`. -/
theorem O_IND_6_projectable_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E name k cinfo : Val}
    (h : Eval p [("env", E), ("name", name)] fn_projectable_p.body
      (Result.val (Val.con "Some" [Val.con "MkPair" [k, cinfo]]))) :
    ∃ tconst cn us ty v ht hint ax ok np all c isRec isRefl lvl
      ccn cus cty cv cht chint cax cok ci cidx cnp cnf,
      S.EnvLookup E name (some tconst) ∧
      tconst = Val.con "Constant" [cn, k, us, ty, v, ht, hint, ax, ok] ∧
      k = Val.con "InductiveK" [np, Val.int 0, all, Val.con "Cons" [c, Val.con "Nil" []], isRec, isRefl, lvl] ∧
      S.EnvLookup E c (some cinfo) ∧
      cinfo = Val.con "Constant" [ccn, Val.con "CtorK" [ci, cidx, cnp, cnf], cus, cty, cv, cht, chint, cax, cok] := by
  rcases eval_matchE_inv h with ⟨vlk, hvlk, hmlk⟩
  rcases match_con_inv hmlk with ⟨lkargs, rfl, hlklen, hb1⟩ | ⟨_, hmlk2⟩
  · rcases lkargs with _ | ⟨k1, _ | _⟩ <;> try (cases hlklen)
    rcases eval_global_inv hvlk with ⟨vslk, dlk, hvslk, hllk, _, hblk⟩
    rw [hp.l_lookup_kind] at hllk; injection hllk with hdlk; subst hdlk
    rcases evalList_2 hvslk with ⟨l1, l2, rfl, hl1, hl2⟩
    obtain rfl := eval_var_eq hl1 rfl; obtain rfl := eval_var_eq hl2 rfl
    rcases eval_lookup_kind_some hp hblk with ⟨tconst, cn, us, ty, v, ht, hint, ax, ok, hlook1, htconst⟩
    rcases eval_matchE_inv hb1 with ⟨vk1, hvk1, hmk1⟩; obtain rfl := eval_var_eq hvk1 rfl
    rcases match_con_inv hmk1 with ⟨iargs, rfl, hilen, hb2⟩ | ⟨_, hmkdef⟩
    · rcases iargs with _ | ⟨np, _ | ⟨nidx, _ | ⟨all, _ | ⟨ctors, _ | ⟨isRec, _ | ⟨isRefl, _ | ⟨lvl, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hilen)
      rcases eval_letE_inv hb2 with ⟨allowProj, _, hb2'⟩
      rcases eval_matchE_inv hb2' with ⟨vcs, hvcs, hmcs⟩; obtain rfl := eval_var_eq hvcs rfl
      rcases match_con_inv hmcs with ⟨cargs, rfl, hclen, hb3⟩ | ⟨_, hmcdef⟩
      · rcases cargs with _ | ⟨c, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hclen)
        rcases eval_matchE_inv hb3 with ⟨vand, hvand, hmand⟩
        rcases match_bool_inv hmand with ⟨rfl, handT⟩ | ⟨rfl, handF⟩
        · -- `and allow-proj (and (= nidx 0) (equal rest (Nil)))`
          rcases eval_matchE_inv hvand with ⟨vap, hvap, hmap⟩
          obtain rfl := eval_var_eq hvap rfl
          rcases match_bool_inv hmap with ⟨rfl, hapT⟩ | ⟨rfl, hapF⟩
          · rcases eval_matchE_inv hapT with ⟨vn0, hvn0, hmn0⟩
            rcases match_bool_inv hmn0 with ⟨rfl, hn0T⟩ | ⟨rfl, hn0F⟩
            · rcases eval_prim_inv hvn0 with ⟨vsn0, hvsn0, hpn0⟩
              rcases evalList_2 hvsn0 with ⟨z1, z2, rfl, hz1, hz2⟩
              obtain rfl := eval_var_eq hz1 rfl; obtain rfl := eval_int_inv hz2
              rcases eval_prim_intEq_inv hpn0 with ⟨nx, ny, rfl, hny, ⟨_, hnx0⟩ | ⟨hbad, _⟩⟩
              · injection hny with hny'; subst hny'; subst hnx0
                rcases eval_prim_inv hn0T with ⟨vsr0, hvsr0, hpr0⟩
                rcases evalList_2 hvsr0 with ⟨r1, r2, rfl, hr1, hr2⟩
                obtain rfl := eval_var_eq hr1 rfl
                rcases eval_con_inv hr2 with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
                have hrest := eval_prim_eq_true hpr0; subst hrest
                -- `match (env-lookup env c)`
                rcases eval_matchE_inv handT with ⟨vel, hvel, hmel⟩
                rcases match_con_inv hmel with ⟨elargs, rfl, hellen, hb4⟩ | ⟨_, hmel2⟩
                · rcases elargs with _ | ⟨ci1, _ | _⟩ <;> try (cases hellen)
                  rcases eval_global_inv hvel with ⟨vsel, del, hvsel, hlel, _, hbel⟩
                  rw [hp.l_env_lookup] at hlel; injection hlel with hdel; subst hdel
                  rcases evalList_2 hvsel with ⟨el1, el2, rfl, hel1, hel2⟩
                  obtain rfl := eval_var_eq hel1 rfl; obtain rfl := eval_var_eq hel2 rfl
                  have hlook2 := S.envLookupSome hbel
                  rcases eval_matchE_inv hb4 with ⟨vck, hvck, hmck⟩
                  rcases eval_global_inv hvck with ⟨vsck, dck, hvsck, hlck, _, hbck⟩
                  rw [hp.l_constant_kind] at hlck; injection hlck with hdck; subst hdck
                  rcases evalList_1 hvsck with ⟨ck1, rfl, hck1⟩; obtain rfl := eval_var_eq hck1 rfl
                  rcases eval_constant_kind_inv hbck with ⟨ccn, ck', cus, cty, cv, cht, chint, cax, cok, hcinfo, rfl⟩
                  rcases match_con_inv hmck with ⟨ckargs, rfl, hcklen, hb5⟩ | ⟨_, hmckdef⟩
                  · rcases ckargs with _ | ⟨ci, _ | ⟨cidx, _ | ⟨cnp, _ | ⟨cnf, _ | _⟩⟩⟩⟩ <;> try (cases hcklen)
                    rcases eval_con_inv hb5 with ⟨vss, hvss, hret⟩
                    rcases evalList_1 hvss with ⟨vp, rfl, hvp⟩
                    rcases eval_con_inv hvp with ⟨vsp, hvsp, rfl⟩
                    rcases evalList_2 hvsp with ⟨p1, p2, rfl, hp1, hp2⟩
                    obtain rfl := eval_var_eq hp1 rfl; obtain rfl := eval_var_eq hp2 rfl
                    injection hret with _ hr1; injection hr1 with hr2
                    injection hr2 with _ hr3; injection hr3 with hk hr4; injection hr4 with hci _
                    subst hk; subst hci
                    exact ⟨tconst, cn, us, ty, v, ht, hint, ax, ok, np, all, c, isRec, isRefl, lvl,
                      ccn, cus, cty, cv, cht, chint, cax, cok, ci, cidx, cnp, cnf,
                      hlook1, htconst, rfl, hlook2, hcinfo⟩
                  · cases hmckdef with | default _ _ _ _ _ hbn => rcases eval_con_inv hbn with ⟨_, _, hbad2⟩; simp at hbad2
                · rcases match_con_inv hmel2 with ⟨_, _, _, hbn⟩ | ⟨_, hnil⟩
                  · rcases eval_con_inv hbn with ⟨_, _, hbad2⟩; simp at hbad2
                  · cases hnil
              · simp at hbad
            · rcases eval_con_inv hn0F with ⟨_, _, hbad⟩; simp at hbad
          · rcases eval_con_inv hapF with ⟨_, _, hbad⟩; simp at hbad
        · rcases eval_con_inv handF with ⟨_, _, hbad⟩; simp at hbad
      · cases hmcdef with | default _ _ _ _ _ hbn => rcases eval_con_inv hbn with ⟨_, _, hbad⟩; simp at hbad
    · cases hmkdef with | default _ _ _ _ _ hbn => rcases eval_con_inv hbn with ⟨_, _, hbad⟩; simp at hbad
  · rcases match_con_inv hmlk2 with ⟨_, _, _, hbn⟩ | ⟨_, hnil⟩
    · rcases eval_con_inv hbn with ⟨_, _, hbad⟩; simp at hbad
    · cases hnil

/-- **O-IND-6 (`structure-like?`, SPEC §4.9 R-PROJ-1):**
    `structure-like? env name` returns `(Some (MkPair k cinfo))` only when `projectable?`
    succeeds AND `is-rec = (False)` (non-recursive structure). -/
theorem O_IND_6_structure_like_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E name k cinfo : Val}
    (h : Eval p [("env", E), ("name", name)] fn_structure_like_p.body
      (Result.val (Val.con "Some" [Val.con "MkPair" [k, cinfo]]))) :
    Eval p [("env", E), ("name", name)] fn_projectable_p.body
      (Result.val (Val.con "Some" [Val.con "MkPair" [k, cinfo]])) ∧
    ∃ np nidx all ctors isRefl lvl,
      k = Val.con "InductiveK" [np, nidx, all, ctors, Val.con "False" [], isRefl, lvl] := by
  rcases eval_matchE_inv h with ⟨vpr, hvpr, hmpr⟩
  rcases match_con_inv hmpr with ⟨pargs, rfl, hplen, hb1⟩ | ⟨_, hmpr2⟩
  · rcases pargs with _ | ⟨pair, _ | _⟩ <;> try (cases hplen)
    rcases eval_global_inv hvpr with ⟨vspr, dpr, hvspr, hlpr, _, hbpr⟩
    rw [hp.l_projectable_p] at hlpr; injection hlpr with hdpr; subst hdpr
    rcases evalList_2 hvspr with ⟨a1, a2, rfl, ha1, ha2⟩
    obtain rfl := eval_var_eq ha1 rfl; obtain rfl := eval_var_eq ha2 rfl
    rcases eval_matchE_inv hb1 with ⟨vp, hvp, hmp⟩; obtain rfl := eval_var_eq hvp rfl
    rcases match_con_inv hmp with ⟨mpargs, rfl, hmplen, hb2⟩ | ⟨_, hnil⟩
    · rcases mpargs with _ | ⟨k1, _ | ⟨ci1, _ | _⟩⟩ <;> try (cases hmplen)
      rcases eval_matchE_inv hb2 with ⟨vk1, hvk1, hmk1⟩; obtain rfl := eval_var_eq hvk1 rfl
      rcases match_con_inv hmk1 with ⟨iargs, rfl, hilen, hb3⟩ | ⟨_, hnil2⟩
      · rcases iargs with _ | ⟨np, _ | ⟨nidx, _ | ⟨all, _ | ⟨ctors, _ | ⟨isRec, _ | ⟨isRefl, _ | ⟨lvl, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hilen)
        rcases eval_letE_inv hb3 with ⟨allowEta, _, hb3'⟩
        rcases eval_matchE_inv hb3' with ⟨vor, hvor, hmor⟩
        rcases match_bool_inv hmor with ⟨rfl, hbn⟩ | ⟨rfl, hbs⟩
        · rcases eval_con_inv hbn with ⟨_, _, hbad⟩; simp at hbad
        · rcases eval_matchE_inv hvor with ⟨vr, hvr, hmr⟩; obtain rfl := eval_var_eq hvr rfl
          rcases match_bool_inv hmr with ⟨rfl, htr⟩ | ⟨rfl, _⟩
          · rcases eval_con_inv htr with ⟨_, _, hbad⟩; simp at hbad
          · rcases eval_con_inv hbs with ⟨vss, hvss, hret⟩
            rcases evalList_1 hvss with ⟨vp2, rfl, hvp2⟩; obtain rfl := eval_var_eq hvp2 rfl
            injection hret with _ hr1; injection hr1 with hr2
            injection hr2 with _ hr3; injection hr3 with hk hr4; injection hr4 with hci _
            subst hk; subst hci
            exact ⟨hbpr, np, nidx, all, ctors, isRefl, lvl, rfl⟩
      · cases hnil2
    · cases hnil
  · rcases match_con_inv hmpr2 with ⟨_, _, _, hbn⟩ | ⟨_, hnil⟩
    · rcases eval_con_inv hbn with ⟨_, _, hbad⟩; simp at hbad
    · cases hnil

/-- **O-IND-6 (`inductive-prop?`, SPEC §4.9 R-PROP-1):**
    `inductive-prop? env name ls` returns `(True)` only when `name` is an `InductiveK`
    in `env`, `|ls| = |us|`, and its declared result level instantiated with `ls`
    is equivalent to `0`. -/
theorem O_IND_6_inductive_prop_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E name ls : Val}
    (h : Eval p [("env", E), ("name", name), ("ls", ls)] fn_inductive_prop_p.body
      (Result.val (Val.con "True" []))) :
    ∃ (c cn np nidx all ctors isRec isRefl lvl us ty v ht hint ax ok : Val)
      (lsL usL : List Val) (sub l' : Val),
      S.EnvLookup E name (some c) ∧
      c = Val.con "Constant" [cn, Val.con "InductiveK" [np, nidx, all, ctors, isRec, isRefl, lvl],
                              us, ty, v, ht, hint, ax, ok] ∧
      ls = encodeList lsL ∧ us = encodeList usL ∧ lsL.length = usL.length ∧
      Eval p [("xs", us), ("ys", ls)] fn_zip_pairs.body (Result.val sub) ∧
      S.LevelInst lvl sub l' ∧ S.LevelEquiv l' (Val.con "Zero" []) := by
  rcases eval_matchE_inv h with ⟨vel, hvel, hmel⟩
  rcases match_con_inv hmel with ⟨elargs, rfl, hellen, hb1⟩ | ⟨_, hnil⟩
  · rcases elargs with _ | ⟨c, _ | _⟩ <;> try (cases hellen)
    rcases eval_global_inv hvel with ⟨vsel, del, hvsel, hlel, _, hbel⟩
    rw [hp.l_env_lookup] at hlel; injection hlel with hdel; subst hdel
    rcases evalList_2 hvsel with ⟨el1, el2, rfl, hel1, hel2⟩
    obtain rfl := eval_var_eq hel1 rfl; obtain rfl := eval_var_eq hel2 rfl
    have hlook := S.envLookupSome hbel
    rcases eval_matchE_inv hb1 with ⟨vck, hvck, hmck⟩
    rcases eval_global_inv hvck with ⟨vsck, dck, hvsck, hlck, _, hbck⟩
    rw [hp.l_constant_kind] at hlck; injection hlck with hdck; subst hdck
    rcases evalList_1 hvsck with ⟨ck1, rfl, hck1⟩; obtain rfl := eval_var_eq hck1 rfl
    rcases eval_constant_kind_inv hbck with ⟨cn, ck', us, ty, v, ht, hint, ax, ok, hc, rfl⟩
    rcases match_con_inv hmck with ⟨iargs, rfl, hilen, hb2⟩ | ⟨_, hnil2⟩
    · rcases iargs with _ | ⟨np, _ | ⟨nidx, _ | ⟨all, _ | ⟨ctors, _ | ⟨isRec, _ | ⟨isRefl, _ | ⟨lvl, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hilen)
      rcases eval_matchE_inv hb2 with ⟨vlen, hvlen, hmlen⟩
      rcases match_bool_inv hmlen with ⟨rfl, hlenT⟩ | ⟨rfl, hab⟩
      · rcases eval_prim_inv hvlen with ⟨vseq, hvseq, hpeq⟩
        rcases evalList_2 hvseq with ⟨e1, e2, rfl, he1, he2⟩
        rcases eval_global_inv he1 with ⟨vsl1, dl1, hvsl1, hll1, _, hbl1⟩
        rw [hp.l_length] at hll1; injection hll1 with hdl1; subst hdl1
        rcases evalList_1 hvsl1 with ⟨vl1, rfl, hvl1⟩; obtain rfl := eval_var_eq hvl1 rfl
        rcases eval_to_evalN hbl1 with ⟨nl1, hbl1N⟩
        rcases evalN_length_inv hp nl1 hbl1N with ⟨lsL, rfl, rfl⟩
        rcases eval_global_inv he2 with ⟨vsl2, dl2, hvsl2, hll2, _, hbl2⟩
        rw [hp.l_length] at hll2; injection hll2 with hdl2; subst hdl2
        rcases evalList_1 hvsl2 with ⟨vl2, rfl, hvl2⟩
        rcases eval_global_inv hvl2 with ⟨vsu, du, hvsu, hlu, _, hbu⟩
        rw [hp.l_constant_uparams] at hlu; injection hlu with hdu; subst hdu
        rcases evalList_1 hvsu with ⟨vc2, rfl, hvc2⟩; obtain rfl := eval_var_eq hvc2 rfl
        rcases eval_constant_uparams_inv hbu with ⟨_, _, us', _, _, _, _, _, _, hc', rfl⟩
        rw [hc] at hc'; injection hc' with _ hca; injection hca with _ hca2
        injection hca2 with _ hca3; injection hca3 with hus _
        subst hus
        rcases eval_to_evalN hbl2 with ⟨nl2, hbl2N⟩
        rcases evalN_length_inv hp nl2 hbl2N with ⟨usL, rfl, rfl⟩
        rcases eval_prim_intEq_inv hpeq with ⟨x, y, hx, hy, ⟨_, hxy⟩ | ⟨hbad, _⟩⟩
        · injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
          have hleq : lsL.length = usL.length := by omega
          rcases eval_global_inv hlenT with ⟨vsle, dle, hvsle, hlle, _, hble⟩
          rw [hp.l_level_equiv] at hlle; injection hlle with hdle; subst hdle
          rcases evalList_2 hvsle with ⟨l1, l2, rfl, hl1, hl2⟩
          rcases eval_con_inv hl2 with ⟨vsz, hvsz, rfl⟩; obtain rfl := evalList_0 hvsz
          have hle0 := S.levelEquivSound hble
          rcases eval_global_inv hl1 with ⟨vsli, dli, hvsli, hlli, _, hbli⟩
          rw [hp.l_level_instantiate] at hlli; injection hlli with hdli; subst hdli
          rcases evalList_2 hvsli with ⟨li1, li2, rfl, hli1, hli2⟩
          obtain rfl := eval_var_eq hli1 rfl
          have hinst := S.levelInstSound hbli
          rcases eval_global_inv hli2 with ⟨vszp, dzp, hvszp, hlzp, _, hbzp⟩
          rw [hp.l_zip_pairs] at hlzp; injection hlzp with hdzp; subst hdzp
          rcases evalList_2 hvszp with ⟨zp1, zp2, rfl, hzp1, hzp2⟩
          obtain rfl := eval_var_eq hzp2 rfl
          rcases eval_global_inv hzp1 with ⟨vsu2, du2, hvsu2, hlu2, _, hbu2⟩
          rw [hp.l_constant_uparams] at hlu2; injection hlu2 with hdu2; subst hdu2
          rcases evalList_1 hvsu2 with ⟨vc3, rfl, hvc3⟩; obtain rfl := eval_var_eq hvc3 rfl
          rcases eval_constant_uparams_inv hbu2 with ⟨_, _, us'', _, _, _, _, _, _, hc'', rfl⟩
          rw [hc] at hc''; injection hc'' with _ hca'; injection hca' with _ hca2'
          injection hca2' with _ hca3'; injection hca3' with hus' _
          subst hus'
          exact ⟨c, cn, np, nidx, all, ctors, isRec, isRefl, lvl, encodeList usL, ty, v, ht, hint, ax, ok,
            lsL, usL, li2, l1, hlook, hc, rfl, rfl, hleq, hbzp, hinst, hle0⟩
        · simp at hbad
      · exact False.elim (eval_abort_val_false hab)
    · cases hnil2
  · cases hnil

/-- **O-IND-6 (`ctor-num-fields`):**
    `ctor-num-fields c` returns `nf` only when `constant-kind c = CtorK i ci np nf`. -/
theorem O_IND_6_ctor_num_fields_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {c nf : Val}
    (h : Eval p [("c", c)] fn_ctor_num_fields.body (Result.val nf)) :
    ∃ cn us ty v ht hint ax ok i ci np,
      c = Val.con "Constant" [cn, Val.con "CtorK" [i, ci, np, nf], us, ty, v, ht, hint, ax, ok] := by
  rcases eval_matchE_inv h with ⟨vck, hvck, hmck⟩
  rcases eval_global_inv hvck with ⟨vsck, dck, hvsck, hlck, _, hbck⟩
  rw [hp.l_constant_kind] at hlck; injection hlck with hdck; subst hdck
  rcases evalList_1 hvsck with ⟨vc1, rfl, hvc1⟩; obtain rfl := eval_var_eq hvc1 rfl
  rcases eval_constant_kind_inv hbck with ⟨cn, ck', us, ty, v, ht, hint, ax, ok, hc, rfl⟩
  rcases match_con_inv hmck with ⟨ckargs, rfl, hcklen, hb⟩ | ⟨_, hnil⟩
  · rcases ckargs with _ | ⟨i, _ | ⟨ci, _ | ⟨np, _ | ⟨nf', _ | _⟩⟩⟩⟩ <;> try (cases hcklen)
    obtain rfl := eval_var_eq hb rfl
    exact ⟨cn, us, ty, v, ht, hint, ax, ok, i, ci, np, hc⟩
  · cases hnil

/-! ### 9. Obligation O-IND-4: Recursor Generation & Self-Check (`inductive.kc:771-1175`) -/

private theorem evalN_fresh_uparam_from_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {usL : List Val} {i : Int} {u : Val},
    EvalN p n [("us", encodeList usL), ("i", Val.int i)] fn_fresh_uparam_from.body (Result.val u) →
    u ∉ usL := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro usL i u h
    rcases evalN_letE_inv h with ⟨_, nv, rfl, _, hb⟩
    rcases evalN_matchE_inv hb with ⟨_, vm, rfl, hvm, hm⟩
    rcases matchN_bool_inv hm with ⟨_, _, ⟨rfl, hT⟩ | ⟨rfl, hF⟩⟩
    · rcases evalN_global_inv hT with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
      rw [hp.l_fresh_uparam_from] at hlg; injection hlg with hdg; subst hdg
      rcases evalListN_2 hvsg with ⟨_, _, g1, g2, _, _, rfl, hg1, hg2⟩
      obtain rfl := evalN_var_eq hg1 rfl
      rcases evalN_prim_inv hg2 with ⟨_, vsa, _, hvsa, hpa⟩
      rcases evalListN_2 hvsa with ⟨_, _, a1, a2, _, _, rfl, ha1, ha2⟩
      obtain rfl := evalN_var_eq ha1 rfl; obtain rfl := evalN_int_inv ha2
      rcases eval_prim_add_inv hpa with ⟨x, y, hx, hy, rfl⟩
      injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
      exact ih mg (by omega) hbg
    · obtain rfl := evalN_var_eq hF rfl
      rcases evalN_global_inv hvm with ⟨mm, vsm, dm, _, hvsm, hlm, _, hbm⟩
      rw [hp.l_member_p] at hlm; injection hlm with hdm; subst hdm
      rcases evalListN_2 hvsm with ⟨_, _, m1, m2, _, _, rfl, hm1, hm2⟩
      obtain rfl := evalN_var_eq hm1 rfl; obtain rfl := evalN_var_eq hm2 rfl
      rcases evalN_member_p_inv hp mm hbm with ⟨hbad, _⟩ | ⟨_, hnot⟩
      · simp at hbad
      · exact hnot

private theorem eval_fresh_uparam_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {usL : List Val} {u : Val}
    (h : Eval p [("us", encodeList usL)] fn_fresh_uparam.body (Result.val u)) :
    u ∉ usL := by
  rcases eval_matchE_inv h with ⟨vm, hvm, hm⟩
  rcases match_bool_inv hm with ⟨rfl, hT⟩ | ⟨rfl, hF⟩
  · rcases eval_global_inv hT with ⟨vsg, dg, hvsg, hlg, _, hbg⟩
    rw [hp.l_fresh_uparam_from] at hlg; injection hlg with hdg; subst hdg
    rcases evalList_2 hvsg with ⟨g1, g2, rfl, hg1, hg2⟩
    obtain rfl := eval_var_eq hg1 rfl; obtain rfl := eval_int_inv hg2
    rcases eval_to_evalN hbg with ⟨n, hn⟩
    exact evalN_fresh_uparam_from_sound hp n hn
  · rcases eval_global_inv hvm with ⟨vsm, dm, hvsm, hlm, _, hbm⟩
    rw [hp.l_member_p] at hlm; injection hlm with hdm; subst hdm
    rcases evalList_2 hvsm with ⟨m1, m2, rfl, hm1, hm2⟩
    obtain rfl := eval_var_eq hm2 rfl
    rcases eval_to_evalN hbm with ⟨n, hn⟩
    rcases evalN_member_p_inv hp n hn with ⟨hbad, _⟩ | ⟨_, hnot⟩
    · simp at hbad
    · -- Both `hm1` and `hF` evaluate `(Str (Anon) "u")`; prove they are equal!
      rcases eval_con_inv hm1 with ⟨vs1, hvs1, rfl⟩
      rcases eval_con_inv hF with ⟨vs2, hvs2, rfl⟩
      rcases evalList_2 hvs1 with ⟨a1, a2, rfl, ha1, ha2⟩
      rcases evalList_2 hvs2 with ⟨b1, b2, rfl, hb1, hb2⟩
      rcases eval_con_inv ha1 with ⟨va1, hva1, rfl⟩; obtain rfl := evalList_0 hva1
      rcases eval_con_inv hb1 with ⟨vb1, hvb1, rfl⟩; obtain rfl := evalList_0 hvb1
      rcases eval_con_inv ha2 with ⟨vc1, hvc1, rfl⟩
      rcases eval_con_inv hb2 with ⟨vc2, hvc2, rfl⟩
      rcases evalList_2 hvc1 with ⟨c1a, c1b, rfl, hc1a, hc1b⟩
      rcases evalList_2 hvc2 with ⟨c2a, c2b, rfl, hc2a, hc2b⟩
      obtain rfl := eval_int_inv hc1a; obtain rfl := eval_int_inv hc2a
      rcases eval_con_inv hc1b with ⟨vn1, hvn1, rfl⟩; obtain rfl := evalList_0 hvn1
      rcases eval_con_inv hc2b with ⟨vn2, hvn2, rfl⟩; obtain rfl := evalList_0 hvn2
      exact hnot

private theorem evalN_claimed_elim_name_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {usL : List Val} {rcs large acc r : Val},
    (∀ u, acc = Val.con "Some" [u] → u ∉ usL) →
    EvalN p n [("us", encodeList usL), ("rcs", rcs), ("large", large), ("acc", acc)]
      fn_claimed_elim_name.body (Result.val r) →
    (∀ u, r = Val.con "Some" [u] → u ∉ usL) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro usL rcs large acc r hacc h
    rcases evalN_matchE_inv h with ⟨_, vrcs, rfl, hvrcs, hm⟩
    obtain rfl := evalN_var_eq hvrcs rfl
    rcases matchN_con_inv hm with ⟨_, a0, rfl, rfl, hl0, hb0⟩ | ⟨_, rfl, _, hm2⟩
    · rcases a0 with _ | _ <;> try (cases hl0)
      obtain rfl := evalN_var_eq hb0 rfl; exact hacc
    · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil⟩
      · rcases a1 with _ | ⟨rc, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
        rcases evalN_matchE_inv hb1 with ⟨_, vrc, rfl, hvrc, hmrc⟩
        obtain rfl := evalN_var_eq hvrc rfl
        rcases matchN_con_inv hmrc with ⟨_, rcargs, rfl, rfl, hrclen, hb2⟩ | ⟨_, _, _, hnil2⟩
        · rcases rcargs with _ | ⟨cn, _ | ⟨lps, _ | ⟨ty, _ | ⟨all, _ | ⟨np, _ | ⟨ni, _ | ⟨nmot, _ | ⟨nmin, _ | ⟨rules, _ | ⟨k, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hrclen)
          rcases evalN_matchE_inv hb2 with ⟨_, vnotl, rfl, _, hmnotl⟩
          rcases matchN_bool_inv hmnotl with ⟨_, _, ⟨rfl, hab1⟩ | ⟨rfl, hb3⟩⟩
          · exact False.elim (evalN_abort_val_false hab1)
          · rcases evalN_matchE_inv hb3 with ⟨_, vlg, rfl, hvlg, hmlg⟩
            obtain rfl := evalN_var_eq hvlg rfl
            rcases matchN_bool_inv hmlg with ⟨_, _, ⟨rfl, hlgT⟩ | ⟨rfl, hlgF⟩⟩
            · rcases evalN_matchE_inv hlgT with ⟨_, vlps, rfl, hvlps, hmlps⟩
              obtain rfl := evalN_var_eq hvlps rfl
              rcases matchN_con_inv hmlps with ⟨_, pargs, rfl, rfl, hplen, hb4⟩ | ⟨_, _, _, hmnil⟩
              · rcases pargs with _ | ⟨u0, _ | ⟨more, _ | _⟩⟩ <;> try (cases hplen)
                rcases evalN_matchE_inv hb4 with ⟨_, vc1, rfl, hvc1, hmc1⟩
                rcases matchN_bool_inv hmc1 with ⟨_, _, ⟨rfl, hab2⟩ | ⟨rfl, hb5⟩⟩
                · exact False.elim (evalN_abort_val_false hab2)
                · -- From `hvc1 = False`, `not (and (equal more us) (and (name? u0) (not (member? u0 us)))) = False`
                  -- So `member? u0 us = False`, hence `u0 ∉ usL`!
                  have hu0 : u0 ∉ usL := by
                    rcases evalN_global_inv hvc1 with ⟨_, vsn, dn, _, hvsn, hln, _, hbn⟩
                    rw [hp.l_not] at hln; injection hln with hdn; subst hdn
                    rcases evalListN_1 hvsn with ⟨_, vand1, _, rfl, hvand1⟩
                    rcases evalN_not_inv hbn with ⟨rfl, _⟩ | ⟨_, hbad⟩
                    · rcases evalN_matchE_inv hvand1 with ⟨_, _, _, _, hma1⟩
                      rcases matchN_bool_inv hma1 with ⟨_, _, ⟨rfl, ha1T⟩ | ⟨rfl, ha1F⟩⟩
                      · rcases evalN_matchE_inv ha1T with ⟨_, _, _, _, hma2⟩
                        rcases matchN_bool_inv hma2 with ⟨_, _, ⟨rfl, ha2T⟩ | ⟨rfl, ha2F⟩⟩
                        · rcases evalN_global_inv ha2T with ⟨_, vsn2, dn2, _, hvsn2, hln2, _, hbn2⟩
                          rw [hp.l_not] at hln2; injection hln2 with hdn2; subst hdn2
                          rcases evalListN_1 hvsn2 with ⟨_, vm, _, rfl, hvm⟩
                          rcases evalN_not_inv hbn2 with ⟨_, hbad2⟩ | ⟨rfl, _⟩
                          · simp at hbad2
                          · rcases evalN_global_inv hvm with ⟨mm, vsm, dm, _, hvsm, hlm, _, hbm⟩
                            rw [hp.l_member_p] at hlm; injection hlm with hdm; subst hdm
                            rcases evalListN_2 hvsm with ⟨_, _, m1, m2, _, _, rfl, hm1, hm2⟩
                            obtain rfl := evalN_var_eq hm1 rfl; obtain rfl := evalN_var_eq hm2 rfl
                            rcases evalN_member_p_inv hp mm hbm with ⟨hbad3, _⟩ | ⟨_, hnot⟩
                            · simp at hbad3
                            · exact hnot
                        · rcases evalN_con_inv ha2F with ⟨_, _, _, _, hbad2⟩; simp at hbad2
                      · rcases evalN_con_inv ha1F with ⟨_, _, _, _, hbad2⟩; simp at hbad2
                    · simp at hbad
                  rcases evalN_matchE_inv hb5 with ⟨_, _, rfl, _, hmc2⟩
                  rcases matchN_bool_inv hmc2 with ⟨_, _, ⟨rfl, hab3⟩ | ⟨rfl, hb6⟩⟩
                  · exact False.elim (evalN_abort_val_false hab3)
                  · rcases evalN_global_inv hb6 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                    rw [hp.l_claimed_elim_name] at hlg; injection hlg with hdg; subst hdg
                    rcases evalListN_4 hvsg with ⟨_, _, _, _, g1, g2, g3, g4, _, _, _, _, rfl, hg1, hg2, hg3, hg4⟩
                    obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl; obtain rfl := evalN_var_eq hg3 rfl
                    rcases evalN_con_inv hg4 with ⟨_, vsu, _, hvsu, rfl⟩
                    rcases evalListN_1 hvsu with ⟨_, gu, _, rfl, hgu⟩; obtain rfl := evalN_var_eq hgu rfl
                    exact ih mg (by omega) (fun u' hu' => by injection hu' with _ ha; injection ha with h'; subst h'; exact hu0) hbg
              · rcases matchN_con_inv hmnil with ⟨_, _, _, _, _, hab4⟩ | ⟨_, _, _, hnil3⟩
                · exact False.elim (evalN_abort_val_false hab4)
                · cases hnil3
            · rcases evalN_matchE_inv hlgF with ⟨_, _, rfl, _, hmeq⟩
              rcases matchN_bool_inv hmeq with ⟨_, _, ⟨rfl, heqT⟩ | ⟨rfl, hab5⟩⟩
              · rcases evalN_global_inv heqT with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                rw [hp.l_claimed_elim_name] at hlg; injection hlg with hdg; subst hdg
                rcases evalListN_4 hvsg with ⟨_, _, _, _, g1, g2, g3, g4, _, _, _, _, rfl, hg1, hg2, hg3, hg4⟩
                obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
                obtain rfl := evalN_var_eq hg3 rfl; obtain rfl := evalN_var_eq hg4 rfl
                exact ih mg (by omega) hacc hbg
              · exact False.elim (evalN_abort_val_false hab5)
        · cases hnil2
      · cases hnil

/-- **O-IND-4 (`elim-name`):**
    If `large = (True)`, `elim-name` returns `(Some u)` with `u ∉ us` (fresh elimination universe);
    if `large = (False)`, `elim-name` returns `(None)`. -/
theorem O_IND_4_elim_name_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {usL : List Val} {np names pctx lvl types ctors claims large r : Val}
    (h : Eval p [("blk", Val.con "Block" [encodeList usL, np, names, pctx, lvl, types, ctors]),
                 ("claims", claims), ("large", large)]
      fn_elim_name.body (Result.val r)) :
    (large = Val.con "True" [] ∧ ∃ u, r = Val.con "Some" [u] ∧ u ∉ usL) ∨
    (large = Val.con "False" [] ∧ r = Val.con "None" []) := by
  rcases eval_matchE_inv h with ⟨vblk, hvblk, hmblk⟩
  obtain rfl := eval_var_eq hvblk rfl
  rcases match_con_inv hmblk with ⟨bargs, hv, _, hb⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    rcases eval_letE_inv hb with ⟨found, hfound, hb2⟩
    have hfound_ok : ∀ u, found = Val.con "Some" [u] → u ∉ usL := by
      rcases eval_matchE_inv hfound with ⟨vcl, hvcl, hmcl⟩
      obtain rfl := eval_var_eq hvcl rfl
      rcases match_con_inv hmcl with ⟨a0, _, hl0, hbn⟩ | ⟨_, hmcl2⟩
      · rcases a0 with _ | _ <;> try (cases hl0)
        rcases eval_con_inv hbn with ⟨_, _, rfl⟩; intro u hu; simp at hu
      · rcases match_con_inv hmcl2 with ⟨a1, _, hl1, hbc⟩ | ⟨_, hnil⟩
        · rcases a1 with _ | ⟨tcs, _ | ⟨ccs, _ | ⟨rcs, _ | _⟩⟩⟩ <;> try (cases hl1)
          rcases eval_global_inv hbc with ⟨vsc, dc, hvsc, hlc, _, hbc2⟩
          rw [hp.l_claimed_elim_name] at hlc; injection hlc with hdc; subst hdc
          rcases evalList_4 hvsc with ⟨c1, c2, c3, c4, rfl, hc1, hc2, hc3, hc4⟩
          obtain rfl := eval_var_eq hc1 rfl; obtain rfl := eval_var_eq hc2 rfl; obtain rfl := eval_var_eq hc3 rfl
          rcases eval_con_inv hc4 with ⟨vn, hvn, rfl⟩; obtain rfl := evalList_0 hvn
          rcases eval_to_evalN hbc2 with ⟨n, hn⟩
          exact evalN_claimed_elim_name_sound hp n (fun _ hu => by simp at hu) hn
        · cases hnil
    rcases eval_matchE_inv hb2 with ⟨vlg, hvlg, hmlg⟩
    obtain rfl := eval_var_eq hvlg rfl
    rcases match_bool_inv hmlg with ⟨rfl, hlgT⟩ | ⟨rfl, hlgF⟩
    · rcases eval_matchE_inv hlgT with ⟨vf, hvf, hmf⟩
      obtain rfl := eval_var_eq hvf rfl
      rcases match_con_inv hmf with ⟨a0, rfl, hl0, hbs⟩ | ⟨_, hmf2⟩
      · rcases a0 with _ | ⟨u, _ | _⟩ <;> try (cases hl0)
        obtain rfl := eval_var_eq hbs rfl
        exact Or.inl ⟨rfl, u, rfl, hfound_ok u rfl⟩
      · rcases match_con_inv hmf2 with ⟨a1, rfl, hl1, hbn⟩ | ⟨_, hnil⟩
        · rcases a1 with _ | _ <;> try (cases hl1)
          rcases eval_con_inv hbn with ⟨vss, hvss, rfl⟩
          rcases evalList_1 hvss with ⟨vu, rfl, hvu⟩
          rcases eval_global_inv hvu with ⟨vsf, df, hvsf, hlf, _, hbf⟩
          rw [hp.l_fresh_uparam] at hlf; injection hlf with hdf; subst hdf
          rcases evalList_1 hvsf with ⟨v1, rfl, hv1⟩; obtain rfl := eval_var_eq hv1 rfl
          exact Or.inl ⟨rfl, vu, rfl, eval_fresh_uparam_sound hp hbf⟩
        · cases hnil
    · rcases eval_con_inv hlgF with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
      exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl (hne [encodeList usL, np, names, pctx, lvl, types, ctors] rfl)

/-- Pairwise typing of generated recursor rules (`rules-typed?`, O-IND-4). -/
inductive RulesTypedOk (p : Prog) (S : IndSem p) (E3 recUs : Val) : Val → Val → Prop where
  | nil (rts : Val) : RulesTypedOk p S E3 recUs (Val.con "Nil" []) rts
  | cons (ctor nf rhs rt restR restT T : Val) :
      S.HasType E3 recUs (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) rhs T →
      S.DefEq E3 recUs (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) T rt →
      RulesTypedOk p S E3 recUs restR restT →
      RulesTypedOk p S E3 recUs
        (Val.con "Cons" [Val.con "Rule" [ctor, nf, rhs], restR])
        (Val.con "Cons" [rt, restT])

private theorem evalN_rules_typed_true {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E3 recUs rules rts : Val},
    EvalN p n [("s", Val.con "Scope" [E3, recUs, Val.con "Ctx" [Val.int 0, Val.con "Nil" []]]),
               ("rules", rules), ("rts", rts)]
      fn_rules_typed_p.body (Result.val (Val.con "True" [])) →
    RulesTypedOk p S E3 recUs rules rts := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E3 recUs rules rts h
    rcases evalN_matchE_inv h with ⟨_, vr, rfl, hvr, hm⟩
    obtain rfl := evalN_var_eq hvr rfl
    rcases matchN_con_inv hm with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hm2⟩
    · rcases a0 with _ | _
      · exact RulesTypedOk.nil rts
      · cases hl0
    · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil⟩
      · rcases a1 with _ | ⟨r, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
        rcases evalN_matchE_inv hb1 with ⟨_, vrts, rfl, hvrts, hmrts⟩
        obtain rfl := evalN_var_eq hvrts rfl
        rcases matchN_con_inv hmrts with ⟨_, targs, rfl, rfl, htlen, hb2⟩ | ⟨_, _, _, hnil2⟩
        · rcases targs with _ | ⟨rt, _ | ⟨more, _ | _⟩⟩ <;> try (cases htlen)
          rcases evalN_matchE_inv hb2 with ⟨_, vr2, rfl, hvr2, hmr2⟩
          obtain rfl := evalN_var_eq hvr2 rfl
          rcases matchN_con_inv hmr2 with ⟨_, rargs, rfl, rfl, hrlen, hb3⟩ | ⟨_, _, _, hnil3⟩
          · rcases rargs with _ | ⟨ctor, _ | ⟨nf, _ | ⟨rhs, _ | _⟩⟩⟩ <;> try (cases hrlen)
            rcases evalN_matchE_inv hb3 with ⟨_, vdeq, rfl, hvdeq, hmdeq⟩
            rcases matchN_bool_inv hmdeq with ⟨_, _, ⟨rfl, hT⟩ | ⟨rfl, hF⟩⟩
            · rcases evalN_global_inv hvdeq with ⟨_, vsd, dd, _, hvsd, hld, hlend, hbd⟩
              rcases evalListN_3 hvsd with ⟨_, _, _, d1, d2, d3, _, _, _, rfl, hd1, hd2, hd3⟩
              obtain rfl := evalN_var_eq hd1 rfl; obtain rfl := evalN_var_eq hd3 rfl
              rcases evalN_global_inv hd2 with ⟨_, vsi, di, _, hvsi, hli, hleni, hbi⟩
              rcases evalListN_2 hvsi with ⟨_, _, i1, i2, _, _, rfl, hi1, hi2⟩
              obtain rfl := evalN_var_eq hi1 rfl; obtain rfl := evalN_var_eq hi2 rfl
              have hty := hp.inferSound hli hleni (evalN_to_eval hbi)
              have hdef := hp.defeqSound hld hlend (evalN_to_eval hbd)
              rcases evalN_global_inv hT with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
              rw [hp.l_rules_typed_p] at hlg; injection hlg with hdg; subst hdg
              rcases evalListN_3 hvsg with ⟨_, _, _, g1, g2, g3, _, _, _, rfl, hg1, hg2, hg3⟩
              obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl; obtain rfl := evalN_var_eq hg3 rfl
              exact RulesTypedOk.cons ctor nf rhs rt rest more d2 hty hdef (ih mg (by omega) hbg)
            · rcases evalN_con_inv hF with ⟨_, _, _, _, hbad⟩; simp at hbad
          · cases hnil3
        · cases hnil2
      · cases hnil

/-- Postcondition of `self-check` (O-IND-4): every generated recursor type is a valid
    type in `env3`, and every iota rule RHS has its exact rule type (`RulesTypedOk`). -/
inductive SelfCheckOk (p : Prog) (S : IndSem p) (E3 : Val) : Val → Prop where
  | nil : SelfCheckOk p S E3 (Val.con "Nil" [])
  | cons (c cn induct np ni nmot nmin rules k recUs rtype v ht hint ax ok rts rest T l : Val) :
      c = Val.con "Constant" [cn, Val.con "RecK" [induct, np, ni, nmot, nmin, rules, k],
                              recUs, rtype, v, ht, hint, ax, ok] →
      S.HasType E3 recUs (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) rtype T →
      S.DefEq E3 recUs (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) T (Val.con "Sort" [l]) →
      RulesTypedOk p S E3 recUs rules rts →
      SelfCheckOk p S E3 rest →
      SelfCheckOk p S E3 (Val.con "Cons" [Val.con "GenRec" [c, rts], rest])

private theorem evalN_self_check_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E3 gens : Val},
    EvalN p n [("env3", E3), ("gens", gens)] fn_self_check.body (Result.val (Val.con "True" [])) →
    SelfCheckOk p S E3 gens := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E3 gens h
    rcases evalN_matchE_inv h with ⟨_, vg, rfl, hvg, hm⟩
    obtain rfl := evalN_var_eq hvg rfl
    rcases matchN_con_inv hm with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hm2⟩
    · rcases a0 with _ | _
      · exact SelfCheckOk.nil
      · cases hl0
    · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil⟩
      · rcases a1 with _ | ⟨g, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
        rcases evalN_matchE_inv hb1 with ⟨_, vg2, rfl, hvg2, hmg2⟩
        obtain rfl := evalN_var_eq hvg2 rfl
        rcases matchN_con_inv hmg2 with ⟨_, gargs, rfl, rfl, hglen, hb2⟩ | ⟨_, _, _, hnil2⟩
        · rcases gargs with _ | ⟨c, _ | ⟨rts, _ | _⟩⟩ <;> try (cases hglen)
          rcases evalN_letE_inv hb2 with ⟨_, sv, rfl, hsv, hb3⟩
          rcases evalN_con_inv hsv with ⟨_, vss, _, hvss, rfl⟩
          rcases evalListN_3 hvss with ⟨_, _, _, s1, s2, s3, _, _, _, rfl, hs1, hs2, hs3⟩
          obtain rfl := evalN_var_eq hs1 rfl
          rcases evalN_global_inv hs2 with ⟨_, vsu, du, _, hvsu, hlu, _, hbu⟩
          rw [hp.l_constant_uparams] at hlu; injection hlu with hdu; subst hdu
          rcases evalListN_1 hvsu with ⟨_, vc1, _, rfl, hvc1⟩; obtain rfl := evalN_var_eq hvc1 rfl
          rcases eval_constant_uparams_inv (evalN_to_eval hbu) with ⟨cn, ck, recUs, rtype, v, ht, hint, ax, ok, hc, rfl⟩
          rcases evalN_global_inv hs3 with ⟨_, vsec, dec, _, hvsec, hlec, _, hbec⟩
          rw [hp.l_empty_context] at hlec; injection hlec with hdec; subst hdec
          obtain rfl := evalListN_0 hvsec
          have hec := eval_empty_context_inv (evalN_to_eval hbec); subst hec
          -- `match (whnf s (infer s (constant-type c)))`
          rcases evalN_matchE_inv hb3 with ⟨_, vw, rfl, hvw, hmw⟩
          rcases evalN_global_inv hvw with ⟨_, vsw, dw, _, hvsw, hlw, hlenw, hbw⟩
          rcases evalListN_2 hvsw with ⟨_, _, w1, w2, _, _, rfl, hw1, hw2⟩
          obtain rfl := evalN_var_eq hw1 rfl
          rcases evalN_global_inv hw2 with ⟨_, vsi, di, _, hvsi, hli, hleni, hbi⟩
          rcases evalListN_2 hvsi with ⟨_, _, i1, i2, _, _, rfl, hi1, hi2⟩
          obtain rfl := evalN_var_eq hi1 rfl
          rcases evalN_global_inv hi2 with ⟨_, vst, dt, _, hvst, hlt, _, hbt⟩
          rw [hp.l_constant_type] at hlt; injection hlt with hdt; subst hdt
          rcases evalListN_1 hvst with ⟨_, vc2, _, rfl, hvc2⟩; obtain rfl := evalN_var_eq hvc2 rfl
          rcases eval_constant_type_inv (evalN_to_eval hbt) with ⟨_, _, _, rtype', _, _, _, _, _, hc', rfl⟩
          rw [hc] at hc'; injection hc' with _ hca; injection hca with _ hca2
          injection hca2 with _ hca3; injection hca3 with _ hca4; injection hca4 with hrt _; subst hrt
          have hty := hp.inferSound hli hleni (evalN_to_eval hbi)
          have hdef := hp.whnfSound hlw hlenw (evalN_to_eval hbw)
          rcases matchN_con_inv hmw with ⟨_, sargs, rfl, rfl, hslen, hb4⟩ | ⟨_, _, _, hmdef⟩
          · rcases sargs with _ | ⟨l, _ | _⟩ <;> try (cases hslen)
            rcases evalN_matchE_inv hb4 with ⟨_, vck, rfl, hvck, hmck⟩
            rcases evalN_global_inv hvck with ⟨_, vsck, dck, _, hvsck, hlck, _, hbck⟩
            rw [hp.l_constant_kind] at hlck; injection hlck with hdck; subst hdck
            rcases evalListN_1 hvsck with ⟨_, vc3, _, rfl, hvc3⟩; obtain rfl := evalN_var_eq hvc3 rfl
            rcases eval_constant_kind_inv (evalN_to_eval hbck) with ⟨_, ck', _, _, _, _, _, _, _, hc'', rfl⟩
            rw [hc] at hc''; injection hc'' with _ hca'; injection hca' with _ hca2'; injection hca2' with hck' _; subst hck'
            rcases matchN_con_inv hmck with ⟨_, kargs, rfl, rfl, hklen, hb5⟩ | ⟨_, _, _, hnil3⟩
            · rcases kargs with _ | ⟨induct, _ | ⟨np, _ | ⟨ni, _ | ⟨nmot, _ | ⟨nmin, _ | ⟨rules, _ | ⟨k, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hklen)
              rcases evalN_matchE_inv hb5 with ⟨_, vrt, rfl, hvrt, hmrt⟩
              rcases matchN_bool_inv hmrt with ⟨_, _, ⟨rfl, hT⟩ | ⟨rfl, hab⟩⟩
              · rcases evalN_global_inv hvrt with ⟨mrt, vsrt, drt, _, hvsrt, hlrt, _, hbrt⟩
                rw [hp.l_rules_typed_p] at hlrt; injection hlrt with hdrt; subst hdrt
                rcases evalListN_3 hvsrt with ⟨_, _, _, rt1, rt2, rt3, _, _, _, rfl, hrt1, hrt2, hrt3⟩
                obtain rfl := evalN_var_eq hrt1 rfl; obtain rfl := evalN_var_eq hrt2 rfl; obtain rfl := evalN_var_eq hrt3 rfl
                have hrtok := evalN_rules_typed_true hp mrt hbrt
                rcases evalN_global_inv hT with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                rw [hp.l_self_check] at hlg; injection hlg with hdg; subst hdg
                rcases evalListN_2 hvsg with ⟨_, _, g1, g2, _, _, rfl, hg1, hg2⟩
                obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
                exact SelfCheckOk.cons c cn induct np ni nmot nmin rules k s2 rtype v ht hint ax ok rts rest w2 l
                  hc hty hdef hrtok (ih mg (by omega) hbg)
              · exact False.elim (evalN_abort_val_false hab)
            · cases hnil3
          · rcases matchN_default_inv hmdef with ⟨_, _, hab⟩
            exact False.elim (evalN_abort_val_false hab)
        · cases hnil2
      · cases hnil

/-- Structural shape of generated recursors (`gen-recs` / `generate-recursors`, O-IND-4):
    one `GenRec` per type `I_j`, with `I_j.rec`, `RecK`, `rec-us`, and `axioms`. -/
inductive GenRecsShape (np nmot nmin recUs k axioms : Val) : Val → Val → Prop where
  | nil : GenRecsShape np nmot nmin recUs k axioms (Val.con "Nil" []) (Val.con "Nil" [])
  | cons (n ty tele nidx cs restT rules rtype rts restG : Val) :
      GenRecsShape np nmot nmin recUs k axioms restT restG →
      GenRecsShape np nmot nmin recUs k axioms
        (Val.con "Cons" [Val.con "TypeInfo" [n, ty, tele, nidx, cs], restT])
        (Val.con "Cons"
          [Val.con "GenRec"
            [Val.con "Constant"
              [Val.con "Str" [n, Val.con "Cons" [Val.int 114, Val.con "Cons" [Val.int 101, Val.con "Cons" [Val.int 99, Val.con "Nil" []]]]],
               Val.con "RecK" [n, np, nidx, nmot, nmin, rules, k],
               recUs, rtype, Val.con "None" [], Val.int 0, Val.con "NoHint" [], axioms, Val.con "False" []],
             rts],
           restG])

private theorem eval_rec_name_inv {p : Prog} {n r : Val}
    (h : Eval p [("n", n)] fn_rec_name.body (Result.val r)) :
    r = Val.con "Str" [n, Val.con "Cons" [Val.int 114, Val.con "Cons" [Val.int 101, Val.con "Cons" [Val.int 99, Val.con "Nil" []]]]] := by
  rcases eval_con_inv h with ⟨vs, hvs, rfl⟩
  rcases evalList_2 hvs with ⟨a1, a2, rfl, ha1, ha2⟩
  obtain rfl := eval_var_eq ha1 rfl
  rcases eval_con_inv ha2 with ⟨v1, hv1, rfl⟩; rcases evalList_2 hv1 with ⟨c1, t1, rfl, hc1, ht1⟩; obtain rfl := eval_int_inv hc1
  rcases eval_con_inv ht1 with ⟨v2, hv2, rfl⟩; rcases evalList_2 hv2 with ⟨c2, t2, rfl, hc2, ht2⟩; obtain rfl := eval_int_inv hc2
  rcases eval_con_inv ht2 with ⟨v3, hv3, rfl⟩; rcases evalList_2 hv3 with ⟨c3, t3, rfl, hc3, ht3⟩; obtain rfl := eval_int_inv hc3
  rcases eval_con_inv ht3 with ⟨v4, hv4, rfl⟩; obtain rfl := evalList_0 hv4
  rfl

private theorem evalN_gen_recs_for_shape {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {sn us np names pctx lvl : Val} {tsL csL : List Val} {types j recUs k withRules axioms r : Val},
    EvalN p n [("sn", sn),
               ("blk", Val.con "Block" [us, np, names, pctx, lvl, encodeList tsL, encodeList csL]),
               ("types", types), ("j", j), ("rec-us", recUs), ("k", k), ("with-rules", withRules), ("axioms", axioms)]
      fn_gen_recs_for.body (Result.val r) →
    GenRecsShape np (Val.int tsL.length) (Val.int csL.length) recUs k axioms types r := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro sn us np names pctx lvl tsL csL types j recUs k withRules axioms r h
    rcases evalN_matchE_inv h with ⟨_, vt, rfl, hvt, hm⟩
    obtain rfl := evalN_var_eq hvt rfl
    rcases matchN_con_inv hm with ⟨_, a0, rfl, rfl, hl0, hb0⟩ | ⟨_, rfl, _, hm2⟩
    · rcases a0 with _ | _
      · rcases evalN_con_inv hb0 with ⟨_, vsn, _, hvsn, rfl⟩; obtain rfl := evalListN_0 hvsn
        exact GenRecsShape.nil
      · cases hl0
    · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil⟩
      · rcases a1 with _ | ⟨t, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
        rcases evalN_con_inv hb1 with ⟨_, vsc, _, hvsc, rfl⟩
        rcases evalListN_2 hvsc with ⟨_, _, g1, g2, _, _, rfl, hg1, hg2⟩
        -- Inspect `gen-rec-for`
        have hgr_eval := evalN_to_eval hg1
        rcases eval_global_inv hgr_eval with ⟨vsgr', dgr', hvsgr', hlgr', _, hbgr'⟩
        rw [hp.l_gen_rec_for] at hlgr'; injection hlgr' with hdgr'; subst hdgr'
        rcases evalList_8 hvsgr' with ⟨r1, r2, r3, r4, r5, r6, r7, r8, rfl, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8⟩
        obtain rfl := eval_var_eq hr1 rfl; obtain rfl := eval_var_eq hr2 rfl
        obtain rfl := eval_var_eq hr3 rfl; obtain rfl := eval_var_eq hr4 rfl
        obtain rfl := eval_var_eq hr5 rfl; obtain rfl := eval_var_eq hr6 rfl
        obtain rfl := eval_var_eq hr7 rfl; obtain rfl := eval_var_eq hr8 rfl
        -- Unpack `gen-rec-for`
        rcases eval_matchE_inv hbgr' with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
        rcases match_con_inv hmb with ⟨bargs, hbv, _, hgb1⟩ | ⟨hne, _⟩
        · injection hbv with _ hba; subst hba
          rcases eval_matchE_inv hgb1 with ⟨vt2, hvt2, hmt2⟩; obtain rfl := eval_var_eq hvt2 rfl
          rcases match_con_inv hmt2 with ⟨targs, rfl, htlen, hgb2⟩ | ⟨_, hnil2⟩
          · rcases targs with _ | ⟨tn, _ | ⟨tty, _ | ⟨tele, _ | ⟨nidx, _ | ⟨cs, _ | _⟩⟩⟩⟩⟩ <;> try (cases htlen)
            rcases eval_letE_inv hgb2 with ⟨_, _, hgb3⟩
            rcases eval_matchE_inv hgb3 with ⟨_, _, hmop⟩
            rcases match_con_inv hmop with ⟨opargs, rfl, hoplen, hgb4⟩ | ⟨_, hnil3⟩
            · rcases opargs with _ | ⟨si, _ | ⟨body, _ | _⟩⟩ <;> try (cases hoplen)
              rcases eval_letE_inv hgb4 with ⟨_, _, hgb5⟩
              rcases eval_letE_inv hgb5 with ⟨rtype, _, hgb6⟩
              rcases eval_letE_inv hgb6 with ⟨mine, _, hgb7⟩
              rcases eval_con_inv hgb7 with ⟨vsgen, hvsgen, rfl⟩
              rcases evalList_2 hvsgen with ⟨vc, vrts, rfl, hvc, _⟩
              rcases eval_con_inv hvc with ⟨vscon, hvscon, rfl⟩
              rcases evalList_9 hvscon with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, rfl,
                hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩
              obtain rfl := eval_var_eq hc3 rfl; obtain rfl := eval_var_eq hc4 rfl
              rcases eval_con_inv hc5 with ⟨vn5, hvn5, rfl⟩; obtain rfl := evalList_0 hvn5
              obtain rfl := eval_int_inv hc6
              rcases eval_con_inv hc7 with ⟨vn7, hvn7, rfl⟩; obtain rfl := evalList_0 hvn7
              obtain rfl := eval_var_eq hc8 rfl
              rcases eval_con_inv hc9 with ⟨vn9, hvn9, rfl⟩; obtain rfl := evalList_0 hvn9
              rcases eval_global_inv hc1 with ⟨vsrn, drn, hvsrn, hlrn, _, hbrn⟩
              rw [hp.l_rec_name] at hlrn; injection hlrn with hdrn; subst hdrn
              rcases evalList_1 hvsrn with ⟨rn1, rfl, hrn1⟩; obtain rfl := eval_var_eq hrn1 rfl
              have hrn := eval_rec_name_inv hbrn; subst hrn
              rcases eval_con_inv hc2 with ⟨vsrk, hvsrk, rfl⟩
              rcases evalList_7 hvsrk with ⟨k1, k2, k3, k4, k5, k6, k7, rfl, hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩
              obtain rfl := eval_var_eq hk1 rfl; obtain rfl := eval_var_eq hk2 rfl
              obtain rfl := eval_var_eq hk3 rfl; obtain rfl := eval_var_eq hk7 rfl
              rcases eval_global_inv hk4 with ⟨vsl1, dl1, hvsl1, hll1, _, hbl1⟩
              rw [hp.l_length] at hll1; injection hll1 with hdl1; subst hdl1
              rcases evalList_1 hvsl1 with ⟨vl1, rfl, hvl1⟩; obtain rfl := eval_var_eq hvl1 rfl
              rcases eval_to_evalN hbl1 with ⟨nl1, hbl1N⟩
              rcases evalN_length_inv hp nl1 hbl1N with ⟨tsL', htsL', rfl⟩
              have hts_eq := encodeList_inj htsL'; subst hts_eq
              rcases eval_global_inv hk5 with ⟨vsl2, dl2, hvsl2, hll2, _, hbl2⟩
              rw [hp.l_length] at hll2; injection hll2 with hdl2; subst hdl2
              rcases evalList_1 hvsl2 with ⟨vl2, rfl, hvl2⟩; obtain rfl := eval_var_eq hvl2 rfl
              rcases eval_to_evalN hbl2 with ⟨nl2, hbl2N⟩
              rcases evalN_length_inv hp nl2 hbl2N with ⟨csL', hcsL', rfl⟩
              have hcs_eq := encodeList_inj hcsL'; subst hcs_eq
              -- Recursive call `gen-recs-for`
              rcases evalN_global_inv hg2 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
              rw [hp.l_gen_recs_for] at hlg; injection hlg with hdg; subst hdg
              rcases evalListN_8 hvsg with ⟨_, _, _, _, _, _, _, _, s1, s2, s3, s4, s5, s6, s7, s8, _, _, _, _, _, _, _, _, rfl, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩
              obtain rfl := evalN_var_eq hs1 rfl; obtain rfl := evalN_var_eq hs2 rfl
              obtain rfl := evalN_var_eq hs3 rfl; obtain rfl := evalN_var_eq hs5 rfl
              obtain rfl := evalN_var_eq hs6 rfl; obtain rfl := evalN_var_eq hs7 rfl; obtain rfl := evalN_var_eq hs8 rfl
              exact GenRecsShape.cons tn tty tele nidx cs rest k6 rtype vrts g2 (ih mg (by omega) hbg)
            · cases hnil3
          · cases hnil2
        · exact absurd rfl (hne [us, np, names, pctx, lvl, encodeList tsL, encodeList csL] rfl)
      · cases hnil

private theorem eval_generate_recursors_for_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E2 us np names pctx lvl : Val} {tsL csL : List Val} {elim k withRules axioms gens : Val}
    (h : Eval p [("env2", E2),
                 ("blk", Val.con "Block" [us, np, names, pctx, lvl, encodeList tsL, encodeList csL]),
                 ("elim", elim), ("k", k), ("with-rules", withRules), ("axioms", axioms)]
      fn_generate_recursors_for.body (Result.val gens)) :
    ∃ recUs,
      ((∃ u, elim = Val.con "Some" [u] ∧ recUs = Val.con "Cons" [u, us]) ∨
       (elim = Val.con "None" [] ∧ recUs = us)) ∧
      GenRecsShape np (Val.int tsL.length) (Val.int csL.length) recUs k axioms (encodeList tsL) gens := by
  rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
  rcases match_con_inv hmb with ⟨bargs, hv, _, hb1⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    rcases eval_letE_inv hb1 with ⟨recUs, hrecUs, hb2⟩
    have hru : (∃ u, elim = Val.con "Some" [u] ∧ recUs = Val.con "Cons" [u, us]) ∨
               (elim = Val.con "None" [] ∧ recUs = us) := by
      rcases eval_matchE_inv hrecUs with ⟨ve, hve, hme⟩; obtain rfl := eval_var_eq hve rfl
      rcases match_con_inv hme with ⟨a0, rfl, hl0, hbs⟩ | ⟨_, hme2⟩
      · rcases a0 with _ | ⟨u, _ | _⟩ <;> try (cases hl0)
        rcases eval_con_inv hbs with ⟨vc, hvc, rfl⟩
        rcases evalList_2 hvc with ⟨c1, c2, rfl, hc1, hc2⟩
        obtain rfl := eval_var_eq hc1 rfl; obtain rfl := eval_var_eq hc2 rfl
        exact Or.inl ⟨u, rfl, rfl⟩
      · rcases match_con_inv hme2 with ⟨a1, rfl, hl1, hbn⟩ | ⟨_, hnil⟩
        · rcases a1 with _ | _ <;> try (cases hl1)
          obtain rfl := eval_var_eq hbn rfl; exact Or.inr ⟨rfl, rfl⟩
        · cases hnil
    rcases eval_letE_inv hb2 with ⟨_, _, hb3⟩
    rcases eval_letE_inv hb3 with ⟨_, _, hb4⟩
    rcases eval_letE_inv hb4 with ⟨_, _, hb5⟩
    rcases eval_letE_inv hb5 with ⟨_, _, hb6⟩
    rcases eval_global_inv hb6 with ⟨vs, d, hvs, hl, _, hb7⟩
    rw [hp.l_gen_recs_for] at hl; injection hl with hd; subst hd
    rcases evalList_8 hvs with ⟨a1, a2, a3, a4, a5, a6, a7, a8, rfl, _, ha2, ha3, _, ha5, ha6, ha7, ha8⟩
    obtain rfl := eval_var_eq ha2 rfl; obtain rfl := eval_var_eq ha3 rfl
    obtain rfl := eval_var_eq ha5 rfl; obtain rfl := eval_var_eq ha6 rfl
    obtain rfl := eval_var_eq ha7 rfl; obtain rfl := eval_var_eq ha8 rfl
    rcases eval_to_evalN hb7 with ⟨n, hn⟩
    exact ⟨recUs, hru, evalN_gen_recs_for_shape hp n hn⟩
  · exact absurd rfl (hne [us, np, names, pctx, lvl, encodeList tsL, encodeList csL] rfl)

/-- **O-IND-4 (Theorem 4.1):** Soundness of `generate-recursors` and `self-check` (I-REC). -/
theorem O_IND_4_generate_recursors_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    (∀ {E2 us np names pctx lvl : Val} {tsL csL : List Val} {elim k axioms gens : Val},
      Eval p [("env2", E2),
              ("blk", Val.con "Block" [us, np, names, pctx, lvl, encodeList tsL, encodeList csL]),
              ("elim", elim), ("k", k), ("axioms", axioms)]
        fn_generate_recursors.body (Result.val gens) →
      ∃ recUs,
        ((∃ u, elim = Val.con "Some" [u] ∧ recUs = Val.con "Cons" [u, us]) ∨
         (elim = Val.con "None" [] ∧ recUs = us)) ∧
        GenRecsShape np (Val.int tsL.length) (Val.int csL.length) recUs k axioms (encodeList tsL) gens) ∧
    (∀ {E3 gens : Val},
      Eval p [("env3", E3), ("gens", gens)] fn_self_check.body (Result.val (Val.con "True" [])) →
      SelfCheckOk p S E3 gens) := by
  constructor
  · intro E2 us np names pctx lvl tsL csL elim k axioms gens h
    rcases eval_global_inv h with ⟨vs, d, hvs, hl, _, hb⟩
    rw [hp.l_generate_recursors_for] at hl; injection hl with hd; subst hd
    rcases evalList_6 hvs with ⟨a1, a2, a3, a4, a5, a6, rfl, ha1, ha2, ha3, ha4, ha5, ha6⟩
    obtain rfl := eval_var_eq ha1 rfl; obtain rfl := eval_var_eq ha2 rfl
    obtain rfl := eval_var_eq ha3 rfl; obtain rfl := eval_var_eq ha4 rfl
    obtain rfl := eval_var_eq ha6 rfl
    exact eval_generate_recursors_for_sound hp hb
  · intro E3 gens h
    rcases eval_to_evalN h with ⟨n, hn⟩
    exact evalN_self_check_sound hp n hn

/-! ### 10. Obligation O-IND-5: Staging, I-EXPORT Claims, and Top-Level `check-inductive` -/

/-- Staging preserves `S.EnvOk` (ENC-5) when every inserted name satisfies `S.IsName`. -/
private theorem evalN_stage_type_list_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E us np names lvl isRec isRefl axioms E' : Val} {tsL : List Val},
    S.EnvOk E →
    (∀ t ∈ tsL, ∀ tn ty tele nidx cs, t = Val.con "TypeInfo" [tn, ty, tele, nidx, cs] → S.IsName tn) →
    EvalN p n [("env", E), ("us", us), ("p", np), ("names", names), ("lvl", lvl),
               ("types", encodeList tsL), ("is-rec", isRec), ("is-refl", isRefl), ("axioms", axioms)]
      fn_stage_type_list.body (Result.val E') →
    S.EnvOk E' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E us np names lvl isRec isRefl axioms E' tsL hok hnames h
    rcases evalN_matchE_inv h with ⟨_, vt, rfl, hvt, hm⟩
    obtain rfl := evalN_var_eq hvt rfl
    cases tsL with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, a0, rfl, _, hl0, hb0⟩ | ⟨_, _, hne, _⟩
      · rcases a0 with _ | _
        · obtain rfl := evalN_var_eq hb0 rfl; exact hok
        · cases hl0
      · exact absurd rfl (hne [] rfl)
    | cons t rest =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv0, _, _⟩ | ⟨_, rfl, _, hm2⟩
      · simp [encodeList] at hv0
      · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, hv1, _, hb1⟩ | ⟨_, _, hne1, _⟩
        · injection hv1 with _ ha1; subst ha1
          rcases evalN_matchE_inv hb1 with ⟨_, vt2, rfl, hvt2, hmt2⟩
          obtain rfl := evalN_var_eq hvt2 rfl
          rcases matchN_con_inv hmt2 with ⟨_, targs, rfl, rfl, htlen, hb2⟩ | ⟨_, _, _, hnil2⟩
          · rcases targs with _ | ⟨tn, _ | ⟨tty, _ | ⟨tele, _ | ⟨nidx, _ | ⟨cs, _ | _⟩⟩⟩⟩⟩ <;> try (cases htlen)
            rcases evalN_letE_inv hb2 with ⟨_, thisRefl, rfl, _, hb2a⟩
            rcases evalN_letE_inv hb2a with ⟨_, nextRefl, rfl, _, hb2b⟩
            rcases evalN_global_inv hb2b with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_stage_type_list] at hlg; injection hlg with hdg; subst hdg
            cases hvsg with
            | cons _ _ _ _ _ _ he1 hr1 =>
              cases hr1 with
              | cons _ _ _ _ _ _ _ hr2 =>
                cases hr2 with
                | cons _ _ _ _ _ _ _ hr3 =>
                  cases hr3 with
                  | cons _ _ _ _ _ _ _ hr4 =>
                    cases hr4 with
                    | cons _ _ _ _ _ _ _ hr5 =>
                      cases hr5 with
                      | cons _ _ _ _ _ _ he6 hr6 =>
                        cases hr6 with
                        | cons _ _ _ _ _ _ _ hr7 =>
                          cases hr7 with
                          | cons _ _ _ _ _ _ _ hr8 =>
                            cases hr8 with
                            | cons _ _ _ _ _ _ _ hr9 =>
                              cases hr9 with
                              | nil =>
                                obtain rfl := evalN_var_eq he6 rfl
                                rcases evalN_global_inv he1 with ⟨_, vsi, di, _, hvsi, hli, _, hbi⟩
                                rw [hp.l_env_insert] at hli; injection hli with hdi; subst hdi
                                rcases evalListN_3 hvsi with ⟨_, _, _, i1, i2, i3, _, _, _, rfl, hi1, hi2, _⟩
                                obtain rfl := evalN_var_eq hi1 rfl
                                obtain rfl := evalN_var_eq hi2 rfl
                                have htn : S.IsName tn := hnames _ List.mem_cons_self tn tty tele nidx cs rfl
                                have hok1 := (S.envInsertSound hok htn (evalN_to_eval hbi)).1
                                exact ih _ (by omega) hok1 (fun t' ht' => hnames t' (List.mem_cons_of_mem _ ht')) hbg
          · cases hnil2
        · exact absurd rfl (hne1 [t, encodeList rest] rfl)

private theorem evalN_stage_ctor_list_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E us np names axioms E' : Val} {csL : List Val},
    S.EnvOk E →
    (∀ c ∈ csL, ∀ cn ty o ci ct nf lv po idx,
      c = Val.con "CtorInfo" [cn, ty, o, ci, ct, nf, lv, po, idx] → S.IsName cn) →
    EvalN p n [("env", E), ("us", us), ("p", np), ("names", names), ("ctors", encodeList csL), ("axioms", axioms)]
      fn_stage_ctor_list.body (Result.val E') →
    S.EnvOk E' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E us np names axioms E' csL hok hnames h
    rcases evalN_matchE_inv h with ⟨_, vc, rfl, hvc, hm⟩
    obtain rfl := evalN_var_eq hvc rfl
    cases csL with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, a0, rfl, _, hl0, hb0⟩ | ⟨_, _, hne, _⟩
      · rcases a0 with _ | _
        · obtain rfl := evalN_var_eq hb0 rfl; exact hok
        · cases hl0
      · exact absurd rfl (hne [] rfl)
    | cons c rest =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv0, _, _⟩ | ⟨_, rfl, _, hm2⟩
      · simp [encodeList] at hv0
      · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, hv1, _, hb1⟩ | ⟨_, _, hne1, _⟩
        · injection hv1 with _ ha1; subst ha1
          rcases evalN_matchE_inv hb1 with ⟨_, vc2, rfl, hvc2, hmc2⟩
          obtain rfl := evalN_var_eq hvc2 rfl
          rcases matchN_con_inv hmc2 with ⟨_, cargs, rfl, rfl, hclen, hb2⟩ | ⟨_, _, _, hnil2⟩
          · rcases cargs with _ | ⟨cn, _ | ⟨cty, _ | ⟨ow, _ | ⟨ci, _ | ⟨ct, _ | ⟨nf, _ | ⟨lv, _ | ⟨po, _ | ⟨idx, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hclen)
            rcases evalN_global_inv hb2 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_stage_ctor_list] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_6 hvsg with ⟨_, _, _, _, _, _, e1, e2, e3, e4, e5, e6, _, _, _, _, _, _, rfl, he1, _, _, _, he5, _⟩
            obtain rfl := evalN_var_eq he5 rfl
            rcases evalN_global_inv he1 with ⟨_, vsi, di, _, hvsi, hli, _, hbi⟩
            rw [hp.l_env_insert] at hli; injection hli with hdi; subst hdi
            rcases evalListN_3 hvsi with ⟨_, _, _, i1, i2, i3, _, _, _, rfl, hi1, hi2, _⟩
            obtain rfl := evalN_var_eq hi1 rfl
            obtain rfl := evalN_var_eq hi2 rfl
            have hcn : S.IsName cn := hnames _ List.mem_cons_self cn cty ow ci ct nf lv po idx rfl
            have hok1 := (S.envInsertSound hok hcn (evalN_to_eval hbi)).1
            exact ih mg (by omega) hok1 (fun c' hc' => hnames c' (List.mem_cons_of_mem _ hc')) hbg
          · cases hnil2
        · exact absurd rfl (hne1 [c, encodeList rest] rfl)

private theorem evalN_stage_recs_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E E' : Val} {gensL : List Val},
    S.EnvOk E →
    (∀ g ∈ gensL, ∀ c rts rn k us ty v ht hint ax ok,
      g = Val.con "GenRec" [c, rts] →
      c = Val.con "Constant" [rn, k, us, ty, v, ht, hint, ax, ok] → S.IsName rn) →
    EvalN p n [("env", E), ("gens", encodeList gensL)] fn_stage_recs.body (Result.val E') →
    S.EnvOk E' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E E' gensL hok hnames h
    rcases evalN_matchE_inv h with ⟨_, vg, rfl, hvg, hm⟩
    obtain rfl := evalN_var_eq hvg rfl
    cases gensL with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, a0, rfl, _, hl0, hb0⟩ | ⟨_, _, hne, _⟩
      · rcases a0 with _ | _
        · obtain rfl := evalN_var_eq hb0 rfl; exact hok
        · cases hl0
      · exact absurd rfl (hne [] rfl)
    | cons g rest =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv0, _, _⟩ | ⟨_, rfl, _, hm2⟩
      · simp [encodeList] at hv0
      · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, hv1, _, hb1⟩ | ⟨_, _, hne1, _⟩
        · injection hv1 with _ ha1; subst ha1
          rcases evalN_matchE_inv hb1 with ⟨_, vg2, rfl, hvg2, hmg2⟩
          obtain rfl := evalN_var_eq hvg2 rfl
          rcases matchN_con_inv hmg2 with ⟨_, gargs, rfl, rfl, hglen, hb2⟩ | ⟨_, _, _, hnil2⟩
          · rcases gargs with _ | ⟨c, _ | ⟨rts, _ | _⟩⟩ <;> try (cases hglen)
            rcases evalN_global_inv hb2 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_stage_recs] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_2 hvsg with ⟨_, _, e1, e2, _, _, rfl, he1, he2⟩
            obtain rfl := evalN_var_eq he2 rfl
            rcases evalN_global_inv he1 with ⟨_, vsi, di, _, hvsi, hli, _, hbi⟩
            rw [hp.l_env_insert] at hli; injection hli with hdi; subst hdi
            rcases evalListN_3 hvsi with ⟨_, _, _, i1, i2, i3, _, _, _, rfl, hi1, hi2, _⟩
            obtain rfl := evalN_var_eq hi1 rfl
            rcases evalN_global_inv hi2 with ⟨_, vscn, dcn, _, hvscn, hlcn, _, hbcn⟩
            rw [hp.l_constant_name] at hlcn; injection hlcn with hdcn; subst hdcn
            rcases evalListN_1 hvscn with ⟨_, c0, _, rfl, hc0⟩; obtain rfl := evalN_var_eq hc0 rfl
            rcases eval_constant_name_inv (evalN_to_eval hbcn) with ⟨rn, k, us, ty, v, ht, hint, ax, ok, hceq, hi2_eq⟩
            rw [hi2_eq] at hbi
            have hrn : S.IsName rn := hnames _ List.mem_cons_self c rts rn k us ty v ht hint ax ok rfl hceq
            have hok1 := (S.envInsertSound hok hrn (evalN_to_eval hbi)).1
            exact ih mg (by omega) hok1 (fun g' hg' => hnames g' (List.mem_cons_of_mem _ hg')) hbg
          · cases hnil2
        · exact absurd rfl (hne1 [g, encodeList rest] rfl)

/-- **O-IND-5 (Staging, ENC-5):** `stage-types`, `stage-ctors`, and `stage-recs` preserve `S.EnvOk`
    when every staged constant name satisfies `S.IsName`. -/
theorem O_IND_5_stage_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    (∀ {E us np names pctx lvl types ctors isRec isRefl axioms E' : Val},
      S.EnvOk E → TypeInfosNamesOk S types →
      Eval p [("env", E), ("blk", Val.con "Block" [us, np, names, pctx, lvl, types, ctors]),
              ("is-rec", isRec), ("is-refl", isRefl), ("axioms", axioms)]
        fn_stage_types.body (Result.val E') → S.EnvOk E') ∧
    (∀ {E us np names pctx lvl types ctors axioms E' : Val},
      S.EnvOk E → CtorInfosNamesOk S ctors →
      Eval p [("env", E), ("blk", Val.con "Block" [us, np, names, pctx, lvl, types, ctors]),
              ("axioms", axioms)]
        fn_stage_ctors.body (Result.val E') → S.EnvOk E') ∧
    (∀ {E gens E' : Val},
      S.EnvOk E → GensNamesOk S gens →
      Eval p [("env", E), ("gens", gens)]
        fn_stage_recs.body (Result.val E') → S.EnvOk E') := by
  refine ⟨?_, ?_, ?_⟩
  · intro E us np names pctx lvl types ctors isRec isRefl axioms E' hok htn h
    rcases htn with ⟨tsL, rfl, hnames⟩
    rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
    rcases match_con_inv hmb with ⟨bargs, hv, _, hb⟩ | ⟨hne, _⟩
    · injection hv with _ hba; subst hba
      rcases eval_global_inv hb with ⟨vs, d, hvs, hl, _, hb2⟩
      rw [hp.l_stage_type_list] at hl; injection hl with hd; subst hd
      rcases evalList_9 hvs with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl, ha1, _, _, _, _, ha6, _, _, _⟩
      obtain rfl := eval_var_eq ha1 rfl; obtain rfl := eval_var_eq ha6 rfl
      rcases eval_to_evalN hb2 with ⟨n, hn⟩
      exact evalN_stage_type_list_sound hp n hok hnames hn
    · exact absurd rfl (hne [us, np, names, pctx, lvl, encodeList tsL, ctors] rfl)
  · intro E us np names pctx lvl types ctors axioms E' hok hcn h
    rcases hcn with ⟨csL, rfl, hnames⟩
    rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
    rcases match_con_inv hmb with ⟨bargs, hv, _, hb⟩ | ⟨hne, _⟩
    · injection hv with _ hba; subst hba
      rcases eval_global_inv hb with ⟨vs, d, hvs, hl, _, hb2⟩
      rw [hp.l_stage_ctor_list] at hl; injection hl with hd; subst hd
      rcases evalList_6 hvs with ⟨a1, a2, a3, a4, a5, a6, rfl, ha1, _, _, _, ha5, _⟩
      obtain rfl := eval_var_eq ha1 rfl; obtain rfl := eval_var_eq ha5 rfl
      rcases eval_to_evalN hb2 with ⟨n, hn⟩
      exact evalN_stage_ctor_list_sound hp n hok hnames hn
    · exact absurd rfl (hne [us, np, names, pctx, lvl, types, encodeList csL] rfl)
  · intro E gens E' hok hgn h
    rcases hgn with ⟨gensL, rfl, hnames⟩
    rcases eval_to_evalN h with ⟨n, hn⟩
    exact evalN_stage_recs_sound hp n hok hnames hn

/-- Postcondition of `claimed-expr=` (O-IND-5, I-EXPORT, R-IND-1):
    either `claimed = generated` syntactically, OR `claimed` is closed, well-typed
    in `s` (preventing proof-irrelevance from equating an ill-typed claim), and `DefEq` to `generated`. -/
def ClaimedExprEqOk (S : IndSem p) (E Δ Γ claimed generated rt : Val) : Prop :=
  claimed = generated ∨
  (S.Closed claimed ∧
   ((∃ t T, rt = Val.con "Some" [t] ∧ S.HasType E Δ Γ claimed T ∧ S.DefEq E Δ Γ T t) ∨
    (rt = Val.con "None" [] ∧ ∃ T u, S.HasType E Δ Γ claimed T ∧ S.DefEq E Δ Γ T (Val.con "Sort" [u]))) ∧
   S.DefEq E Δ Γ claimed generated)

/-- Declarative type-claim matching (`compare-types`, I-EXPORT):
    every `TypeClaim` matches the corresponding derived `TypeInfo` in order;
    slot 10 (`isRefl`) is matched uniformly when non-`Cons` (format 3.1.0 `Bool`)
    or element-wise when a `Cons` list of `IndFlags` (format 3.2.0). -/
inductive TypeClaimsOk (us np names isRec : Val) : Val → Val → List Val → List Val → Prop where
  | nil (isRefl nnested : Val) : TypeClaimsOk us np names isRec isRefl nnested [] []
  | consBool (isRefl nnested n ty tele nidx cs cctors : Val) (rest more : List Val) :
      (∀ f frest, isRefl ≠ Val.con "Cons" [f, frest]) →
      TypeClaimsOk us np names isRec isRefl nnested rest more →
      TypeClaimsOk us np names isRec isRefl nnested
        (Val.con "TypeClaim" [n, us, ty, np, nidx, names, cctors, nnested, isRec, isRefl] :: rest)
        (Val.con "TypeInfo" [n, ty, tele, nidx, cs] :: more)
  | consFlags (f frest nnested n ty tele nidx cs cctors : Val) (rest more : List Val) :
      TypeClaimsOk us np names isRec frest nnested rest more →
      TypeClaimsOk us np names isRec (Val.con "Cons" [f, frest]) nnested
        (Val.con "TypeClaim" [n, us, ty, np, nidx, names, cctors, nnested, isRec, f] :: rest)
        (Val.con "TypeInfo" [n, ty, tele, nidx, cs] :: more)

/-- Declarative constructor-claim matching (`compare-ctors`, I-EXPORT):
    `ccsL` has the same length as `ctorsL`, distinct constructor names, and every
    `CtorClaim` matches a derived `CtorInfo` in `ctorsL`. -/
def CtorClaimsOk (us np : Val) (ctorsL ccsL : List Val) : Prop :=
  ccsL.length = ctorsL.length ∧
  (∃ cnames : List Val, cnames.length = ccsL.length ∧ cnames.Nodup ∧
    ∀ i (hi : i < ccsL.length), ∃ n us' ty ind ci np' nf,
      ccsL[i] = Val.con "CtorClaim" [n, us', ty, ind, ci, np', nf] ∧
      cnames[i]? = some n) ∧
  ∀ cc ∈ ccsL, ∃ n ty owner cidx ctele nf lvls poss idx indName,
    Val.con "CtorInfo" [n, ty, owner, cidx, ctele, nf, lvls, poss, idx] ∈ ctorsL ∧
    cc = Val.con "CtorClaim" [n, us, ty, indName, cidx, np, nf]

/-- Declarative recursor computation-rule matching (`compare-rules`, I-EXPORT):
    every claimed rule matches the corresponding derived rule's constructor and arity,
    and its RHS satisfies `ClaimedExprEqOk` against the derived RHS at its rule type. -/
inductive RulesMatchOk {p : Prog} (S : IndSem p) (E3 recUs : Val) : List Val → List Val → Val → Prop where
  | nil (rts : Val) : RulesMatchOk S E3 recUs [] [] rts
  | cons (ctor nf crhs rhs rt rtsRest : Val) (rest more : List Val) :
      ClaimedExprEqOk S E3 recUs (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) crhs rhs (Val.con "Some" [rt]) →
      RulesMatchOk S E3 recUs rest more rtsRest →
      RulesMatchOk S E3 recUs
        (Val.con "RuleClaim" [ctor, nf, crhs] :: rest)
        (Val.con "Rule" [ctor, nf, rhs] :: more)
        (Val.con "Cons" [rt, rtsRest])

/-- Declarative recursor-claim matching (`compare-recs`, I-EXPORT):
    `rcsL` has one `RecClaim` per generated recursor, matching all metadata,
    with its type and every computation rule RHS verified via `ClaimedExprEqOk`. -/
def RecClaimsOk {p : Prog} (S : IndSem p) (E3 np names : Val) (rcsL gensL : List Val) : Prop :=
  rcsL.length = gensL.length ∧
  ∀ g ∈ gensL, ∃ c rts rn induct np0 recUs rty v ht hint ax ok ni nmot nmin rulesL kflag rc cty crulesL,
    g = Val.con "GenRec" [c, rts] ∧
    c = Val.con "Constant"
      [rn, Val.con "RecK" [induct, np0, ni, nmot, nmin, encodeList rulesL, kflag],
       recUs, rty, v, ht, hint, ax, ok] ∧
    rc ∈ rcsL ∧
    rc = Val.con "RecClaim" [rn, recUs, cty, names, np, ni, nmot, nmin, encodeList crulesL, kflag] ∧
    ClaimedExprEqOk S E3 recUs (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) cty rty (Val.con "None" []) ∧
    RulesMatchOk S E3 recUs crulesL rulesL rts

/-- Declarative claim-verification postcondition (`compare-claims`, I-EXPORT / R-IND-1). -/
def CompareClaimsOk {p : Prog} (S : IndSem p) (E3 us np names : Val)
    (typesL ctorsL gensL : List Val) (isRec isRefl nnested claims : Val) : Prop :=
  claims = Val.con "NoClaims" [] ∨
  ∃ tcsL ccsL rcsL,
    claims = Val.con "Claims" [encodeList tcsL, encodeList ccsL, encodeList rcsL] ∧
    TypeClaimsOk us np names isRec isRefl nnested tcsL typesL ∧
    CtorClaimsOk us np ctorsL ccsL ∧
    RecClaimsOk S E3 np names rcsL gensL

private theorem eval_claim_eq_inv {p : Prog} {what claimed derived r : Val}
    (h : Eval p [("what", what), ("claimed", claimed), ("derived", derived)]
      fn_claim_eq.body (Result.val r)) :
    claimed = derived := by
  rcases eval_matchE_inv h with ⟨ve, hve, hme⟩
  rcases match_bool_inv hme with ⟨rfl, _⟩ | ⟨rfl, hab⟩
  · rcases eval_prim_inv hve with ⟨vs, hvs, hp⟩
    rcases evalList_2 hvs with ⟨a1, a2, rfl, ha1, ha2⟩
    obtain rfl := eval_var_eq ha1 rfl; obtain rfl := eval_var_eq ha2 rfl
    exact eval_prim_eq_true hp
  · exact False.elim (eval_abort_val_false hab)

private theorem evalN_compare_type_list_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {us np names pctx lvl allTypes ctors isRec isRefl nnested r : Val} {tcsL typesL : List Val},
    tcsL.length = typesL.length →
    EvalN p n
      [("blk", Val.con "Block" [us, np, names, pctx, lvl, allTypes, ctors]),
       ("tcs", encodeList tcsL), ("types", encodeList typesL),
       ("is-rec", isRec), ("is-refl", isRefl), ("nnested", nnested)]
      fn_compare_type_list.body (Result.val r) →
    TypeClaimsOk us np names isRec isRefl nnested tcsL typesL := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro us np names pctx lvl allTypes ctors isRec isRefl nnested r tcsL typesL hlen h
    rcases evalN_matchE_inv h with ⟨_, vb, rfl, hvb, hmb⟩; obtain rfl := evalN_var_eq hvb rfl
    rcases matchN_con_inv hmb with ⟨_, bargs, rfl, hv, _, hb1⟩ | ⟨_, _, hne, _⟩
    · injection hv with _ hba; subst hba
      rcases evalN_matchE_inv hb1 with ⟨_, vtcs, rfl, hvtcs, hmtcs⟩; obtain rfl := evalN_var_eq hvtcs rfl
      cases tcsL with
      | nil =>
        cases typesL with
        | nil => exact TypeClaimsOk.nil isRefl nnested
        | cons _ _ => simp at hlen
      | cons tc rest =>
        cases typesL with
        | nil => simp at hlen
        | cons t more =>
          rcases matchN_con_inv hmtcs with ⟨_, _, _, hv0, _, _⟩ | ⟨_, rfl, _, hmtcs2⟩
          · simp [encodeList] at hv0
          · rcases matchN_con_inv hmtcs2 with ⟨_, tca, rfl, hv1, _, hb2⟩ | ⟨_, _, hne1, _⟩
            · injection hv1 with _ htca; subst htca
              rcases evalN_matchE_inv hb2 with ⟨_, vts, rfl, hvts, hmts⟩; obtain rfl := evalN_var_eq hvts rfl
              rcases matchN_con_inv hmts with ⟨_, tsa, rfl, hv2, _, hb3⟩ | ⟨_, _, hne2, _⟩
              · injection hv2 with _ htsa; subst htsa
                rcases evalN_matchE_inv hb3 with ⟨_, vt, rfl, hvt, hmt⟩; obtain rfl := evalN_var_eq hvt rfl
                rcases matchN_con_inv hmt with ⟨_, tia, rfl, rfl, htilen, hb4⟩ | ⟨_, _, _, hnil⟩
                · rcases tia with _ | ⟨tn, _ | ⟨tty, _ | ⟨tele, _ | ⟨nidx, _ | ⟨cs, _ | _⟩⟩⟩⟩⟩ <;> try (cases htilen)
                  rcases evalN_matchE_inv hb4 with ⟨_, vtc, rfl, hvtc, hmtc⟩; obtain rfl := evalN_var_eq hvtc rfl
                  rcases matchN_con_inv hmtc with ⟨_, cla, rfl, rfl, hcllen, hb5⟩ | ⟨_, _, _, hnil2⟩
                  · rcases cla with _ | ⟨cn, _ | ⟨cus, _ | ⟨cty, _ | ⟨cnp, _ | ⟨cni, _ | ⟨clall, _ | ⟨cctors, _ | ⟨cnest, _ | ⟨crec, _ | ⟨crefl, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hcllen)
                    rcases evalN_letE_inv hb5 with ⟨_, thisRefl, rfl, hthis, hb5a⟩
                    rcases evalN_letE_inv hb5a with ⟨_, nextRefl, rfl, hnext, hb5b⟩
                    have hrefl_split :
                        (∃ f frest, isRefl = Val.con "Cons" [f, frest] ∧ thisRefl = f ∧ nextRefl = frest) ∨
                        ((∀ f frest, isRefl ≠ Val.con "Cons" [f, frest]) ∧ thisRefl = isRefl ∧ nextRefl = isRefl) := by
                      rcases evalN_matchE_inv hthis with ⟨_, vr1, _, hvr1, hmr1⟩
                      obtain rfl := evalN_var_eq hvr1 rfl
                      rcases evalN_matchE_inv hnext with ⟨_, vr2, _, hvr2, hmr2⟩
                      obtain rfl := evalN_var_eq hvr2 rfl
                      rcases matchN_con_inv hmr1 with ⟨_, fa1, _, hr1_eq, hfl1, hbt1⟩ | ⟨_, _, hne1', hmd1⟩
                      · rcases fa1 with _ | ⟨f, _ | ⟨frest, _ | _⟩⟩ <;> try (cases hfl1)
                        obtain rfl := evalN_var_eq hbt1 rfl
                        rcases matchN_con_inv hmr2 with ⟨_, fa2, _, hr2_eq, hfl2, hbt2⟩ | ⟨_, _, hne2', _⟩
                        · rcases fa2 with _ | ⟨f', _ | ⟨frest', _ | _⟩⟩ <;> try (cases hfl2)
                          rw [hr1_eq] at hr2_eq; injection hr2_eq with _ hfa; injection hfa with hf' hfa2; injection hfa2 with hfrest' _
                          subst hf'; subst hfrest'
                          obtain rfl := evalN_var_eq hbt2 rfl
                          exact Or.inl ⟨f, frest, hr1_eq, rfl, rfl⟩
                        · exact absurd rfl (hne2' [f, frest] hr1_eq)
                      · rcases matchN_default_inv hmd1 with ⟨_, _, hbd1⟩
                        obtain rfl := evalN_var_eq hbd1 rfl
                        rcases matchN_con_inv hmr2 with ⟨_, fa2, _, hr2_eq, hfl2, _⟩ | ⟨_, _, _, hmd2⟩
                        · rcases fa2 with _ | ⟨f', _ | ⟨frest', _ | _⟩⟩ <;> try (cases hfl2)
                          exact absurd rfl (hne1' [f', frest'] hr2_eq)
                        · rcases matchN_default_inv hmd2 with ⟨_, _, hbd2⟩
                          obtain rfl := evalN_var_eq hbd2 rfl
                          exact Or.inr ⟨fun f frest heq => absurd rfl (hne1' [f, frest] heq), rfl, rfl⟩
                    rcases evalN_seq_inv hp hb5b with ⟨_, _, _, _, _, hchk, hrec⟩
                    rcases evalN_global_inv hchk with ⟨_, vschk, dchk, _, hvschk, hlchk, _, _⟩
                    rw [hp.l_checks] at hlchk; injection hlchk with hdchk; subst hdchk
                    rcases evalListN_1 hvschk with ⟨_, _, _, rfl, hl0⟩
                    -- Unpack the 10-element list of `claim=` calls
                    rcases evalN_con_inv hl0 with ⟨_, l1, _, hl1, _⟩; rcases evalListN_2 hl1 with ⟨_, _, _, _, _, _, rfl, hc1, hr1⟩
                    rcases evalN_con_inv hr1 with ⟨_, l2, _, hl2, _⟩; rcases evalListN_2 hl2 with ⟨_, _, _, _, _, _, rfl, hc2, hr2⟩
                    rcases evalN_con_inv hr2 with ⟨_, l3, _, hl3, _⟩; rcases evalListN_2 hl3 with ⟨_, _, _, _, _, _, rfl, hc3, hr3⟩
                    rcases evalN_con_inv hr3 with ⟨_, l4, _, hl4, _⟩; rcases evalListN_2 hl4 with ⟨_, _, _, _, _, _, rfl, hc4, hr4⟩
                    rcases evalN_con_inv hr4 with ⟨_, l5, _, hl5, _⟩; rcases evalListN_2 hl5 with ⟨_, _, _, _, _, _, rfl, hc5, hr5⟩
                    rcases evalN_con_inv hr5 with ⟨_, l6, _, hl6, _⟩; rcases evalListN_2 hl6 with ⟨_, _, _, _, _, _, rfl, hc6, hr6⟩
                    rcases evalN_con_inv hr6 with ⟨_, l7, _, hl7, _⟩; rcases evalListN_2 hl7 with ⟨_, _, _, _, _, _, rfl, _, hr7⟩
                    rcases evalN_con_inv hr7 with ⟨_, l8, _, hl8, _⟩; rcases evalListN_2 hl8 with ⟨_, _, _, _, _, _, rfl, hc8, hr8⟩
                    rcases evalN_con_inv hr8 with ⟨_, l9, _, hl9, _⟩; rcases evalListN_2 hl9 with ⟨_, _, _, _, _, _, rfl, hc9, hr9⟩
                    rcases evalN_con_inv hr9 with ⟨_, l10, _, hl10, _⟩; rcases evalListN_2 hl10 with ⟨_, _, _, _, _, _, rfl, hc10, _⟩
                    have h1 : cn = tn := by
                      rcases evalN_global_inv hc1 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h2 : cus = us := by
                      rcases evalN_global_inv hc2 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h3 : cty = tty := by
                      rcases evalN_global_inv hc3 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h4 : cnp = np := by
                      rcases evalN_global_inv hc4 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h5 : cni = nidx := by
                      rcases evalN_global_inv hc5 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h6 : clall = names := by
                      rcases evalN_global_inv hc6 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h8 : cnest = nnested := by
                      rcases evalN_global_inv hc8 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h9 : crec = isRec := by
                      rcases evalN_global_inv hc9 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h10 : crefl = thisRefl := by
                      rcases evalN_global_inv hc10 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h8; subst h9; subst h10
                    rcases evalN_global_inv hrec with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                    rw [hp.l_compare_type_list] at hlg; injection hlg with hdg; subst hdg
                    rcases evalListN_6 hvsg with ⟨_, _, _, _, _, _, g1, g2, g3, g4, g5, g6, _, _, _, _, _, _, rfl, hg1, hg2, hg3, hg4, hg5, hg6⟩
                    obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl; obtain rfl := evalN_var_eq hg3 rfl
                    obtain rfl := evalN_var_eq hg4 rfl; obtain rfl := evalN_var_eq hg5 rfl; obtain rfl := evalN_var_eq hg6 rfl
                    have hrest := ih mg (by omega) (Nat.succ.inj hlen) hbg
                    rcases hrefl_split with ⟨f, frest, hr1, hr2, hr3⟩ | ⟨hneR, hr1, hr2⟩
                    · rw [hr1, hr2]; rw [hr3] at hrest
                      exact TypeClaimsOk.consFlags f frest cnest cn cty tele cni cs cctors rest more hrest
                    · rw [hr1]; rw [hr2] at hrest
                      exact TypeClaimsOk.consBool isRefl cnest cn cty tele cni cs cctors rest more hneR hrest
                  · cases hnil2
                · cases hnil
              · exact absurd rfl (hne2 [t, encodeList more] rfl)
            · exact absurd rfl (hne1 [tc, encodeList rest] rfl)
    · exact absurd rfl (hne [us, np, names, pctx, lvl, allTypes, ctors] rfl)

private theorem eval_compare_types_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {us np names pctx lvl ctors isRec isRefl nnested tcs r : Val} {typesL : List Val}
    (h : Eval p [("blk", Val.con "Block" [us, np, names, pctx, lvl, encodeList typesL, ctors]),
                 ("tcs", tcs), ("is-rec", isRec), ("is-refl", isRefl), ("nnested", nnested)]
      fn_compare_types.body (Result.val r)) :
    ∃ tcsL, tcs = encodeList tcsL ∧ TypeClaimsOk us np names isRec isRefl nnested tcsL typesL := by
  rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
  rcases match_con_inv hmb with ⟨bargs, hv, _, hb1⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    rcases eval_matchE_inv hb1 with ⟨vand, hvand, hmand⟩
    rcases match_bool_inv hmand with ⟨rfl, hT⟩ | ⟨rfl, hab⟩
    · rcases eval_matchE_inv hvand with ⟨vlp, hvlp, hmlp⟩
      rcases match_bool_inv hmlp with ⟨rfl, heq_e⟩ | ⟨rfl, hf⟩
      · rcases eval_global_inv hvlp with ⟨vsl, dl, hvsl, hll, _, hbl⟩
        rw [hp.l_list_p] at hll; injection hll with hdl; subst hdl
        rcases evalList_1 hvsl with ⟨v1, rfl, hv1⟩; obtain rfl := eval_var_eq hv1 rfl
        rcases eval_list_p_true hp hbl with ⟨tcsL, rfl⟩
        rcases eval_prim_inv heq_e with ⟨vse, hvse, hpe⟩
        rcases evalList_2 hvse with ⟨e1, e2, rfl, he1, he2⟩
        rcases eval_global_inv he1 with ⟨vs1, d1, hvs1, hl1, _, hb1'⟩
        rw [hp.l_length] at hl1; injection hl1 with hd1; subst hd1
        rcases evalList_1 hvs1 with ⟨a1, rfl, ha1⟩; obtain rfl := eval_var_eq ha1 rfl
        rcases eval_to_evalN hb1' with ⟨n1, hn1⟩
        rcases evalN_length_inv hp n1 hn1 with ⟨tcsL', htcs', rfl⟩
        obtain rfl := encodeList_inj htcs'
        rcases eval_global_inv he2 with ⟨vs2, d2, hvs2, hl2, _, hb2'⟩
        rw [hp.l_length] at hl2; injection hl2 with hd2; subst hd2
        rcases evalList_1 hvs2 with ⟨a2, rfl, ha2⟩; obtain rfl := eval_var_eq ha2 rfl
        rcases eval_to_evalN hb2' with ⟨n2, hn2⟩
        rcases evalN_length_inv hp n2 hn2 with ⟨typesL', hts', rfl⟩
        obtain rfl := encodeList_inj hts'
        rcases eval_prim_intEq_inv hpe with ⟨x, y, hx, hy, ⟨_, hxy⟩ | ⟨hbad, _⟩⟩
        · injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
          have hlen : tcsL.length = typesL.length := by omega
          rcases eval_global_inv hT with ⟨vsg, dg, hvsg, hlg, _, hbg⟩
          rw [hp.l_compare_type_list] at hlg; injection hlg with hdg; subst hdg
          rcases evalList_6 hvsg with ⟨g1, g2, g3, g4, g5, g6, rfl, hg1, hg2, hg3, hg4, hg5, hg6⟩
          obtain rfl := eval_var_eq hg1 rfl; obtain rfl := eval_var_eq hg2 rfl; obtain rfl := eval_var_eq hg3 rfl
          obtain rfl := eval_var_eq hg4 rfl; obtain rfl := eval_var_eq hg5 rfl; obtain rfl := eval_var_eq hg6 rfl
          rcases eval_to_evalN hbg with ⟨n3, hn3⟩
          exact ⟨tcsL, rfl, evalN_compare_type_list_sound hp n3 hlen hn3⟩
        · simp at hbad
      · rcases eval_con_inv hf with ⟨_, _, hbad⟩; simp at hbad
    · exact False.elim (eval_abort_val_false hab)
  · exact absurd rfl (hne [us, np, names, pctx, lvl, encodeList typesL, ctors] rfl)

private theorem evalN_find_ctor_info_some {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {cn c : Val} {ctorsL : List Val},
    EvalN p n [("n", cn), ("ctors", encodeList ctorsL)] fn_find_ctor_info.body (Result.val (Val.con "Some" [c])) →
    c ∈ ctorsL ∧ ∃ ty o ci ct nf lv ps idx, c = Val.con "CtorInfo" [cn, ty, o, ci, ct, nf, lv, ps, idx] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cn c ctorsL h
    rcases evalN_matchE_inv h with ⟨_, vc, rfl, hvc, hmc⟩; obtain rfl := evalN_var_eq hvc rfl
    cases ctorsL with
    | nil =>
      rcases matchN_con_inv hmc with ⟨_, _, _, _, _, hnone⟩ | ⟨_, _, hne, _⟩
      · rcases evalN_con_inv hnone with ⟨_, _, _, _, hbad⟩; simp at hbad
      · exact absurd rfl (hne [] rfl)
    | cons ci rest =>
      rcases matchN_con_inv hmc with ⟨_, _, _, hv0, _, _⟩ | ⟨_, rfl, _, hmc2⟩
      · simp [encodeList] at hv0
      · rcases matchN_con_inv hmc2 with ⟨_, a1, rfl, hv1, _, hb1⟩ | ⟨_, _, hne1, _⟩
        · injection hv1 with _ ha1; subst ha1
          rcases evalN_matchE_inv hb1 with ⟨_, vci, rfl, hvci, hmci⟩; obtain rfl := evalN_var_eq hvci rfl
          rcases matchN_con_inv hmci with ⟨_, cia, rfl, rfl, hcilen, hb2⟩ | ⟨_, _, _, hnil⟩
          · rcases cia with _ | ⟨n0, _ | ⟨ty, _ | ⟨o, _ | ⟨cidx, _ | ⟨ct, _ | ⟨nf, _ | ⟨lv, _ | ⟨ps, _ | ⟨idx, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hcilen)
            rcases evalN_matchE_inv hb2 with ⟨_, veq, rfl, hveq, hmeq⟩
            rcases matchN_bool_inv hmeq with ⟨_, _, ⟨rfl, hhit⟩ | ⟨rfl, hrec⟩⟩
            · rcases evalN_prim_inv hveq with ⟨_, vsp, _, hvsp, hpp⟩
              rcases evalListN_2 hvsp with ⟨_, _, p1, p2, _, _, rfl, hp1, hp2⟩
              obtain rfl := evalN_var_eq hp1 rfl; obtain rfl := evalN_var_eq hp2 rfl
              obtain rfl := eval_prim_eq_true hpp
              rcases evalN_con_inv hhit with ⟨_, vss, _, hvss, hseq⟩
              rcases evalListN_1 hvss with ⟨_, s1, _, rfl, hs1⟩; obtain rfl := evalN_var_eq hs1 rfl
              injection hseq with _ hsa; injection hsa with hc _; subst hc
              exact ⟨List.Mem.head _, ty, o, cidx, ct, nf, lv, ps, idx, rfl⟩
            · rcases evalN_global_inv hrec with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
              rw [hp.l_find_ctor_info] at hlg; injection hlg with hdg; subst hdg
              rcases evalListN_2 hvsg with ⟨_, _, g1, g2, _, _, rfl, hg1, hg2⟩
              obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
              rcases ih mg (by omega) hbg with ⟨hmem, hsh⟩
              exact ⟨List.Mem.tail _ hmem, hsh⟩
          · cases hnil
        · exact absurd rfl (hne1 [ci, encodeList rest] rfl)

private theorem evalN_ctor_claim_names_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {ccsL : List Val} {r : Val},
    EvalN p n [("ccs", encodeList ccsL)] fn_ctor_claim_names.body (Result.val r) →
    ∃ cnames : List Val, r = encodeList cnames ∧ cnames.length = ccsL.length ∧
      ∀ i (hi : i < ccsL.length), ∃ n us' ty ind ci np' nf,
        ccsL[i] = Val.con "CtorClaim" [n, us', ty, ind, ci, np', nf] ∧ cnames[i]? = some n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ccsL r h
    rcases evalN_matchE_inv h with ⟨_, vc, rfl, hvc, hmc⟩; obtain rfl := evalN_var_eq hvc rfl
    cases ccsL with
    | nil =>
      rcases matchN_con_inv hmc with ⟨_, _, _, _, _, hnil⟩ | ⟨_, _, hne, _⟩
      · rcases evalN_con_inv hnil with ⟨_, vs, _, hvs, rfl⟩; obtain rfl := evalListN_0 hvs
        exact ⟨[], rfl, rfl, fun i hi => by cases hi⟩
      · exact absurd rfl (hne [] rfl)
    | cons cc rest =>
      rcases matchN_con_inv hmc with ⟨_, _, _, hv0, _, _⟩ | ⟨_, rfl, _, hmc2⟩
      · simp [encodeList] at hv0
      · rcases matchN_con_inv hmc2 with ⟨_, a1, rfl, hv1, _, hb1⟩ | ⟨_, _, hne1, _⟩
        · injection hv1 with _ ha1; subst ha1
          rcases evalN_matchE_inv hb1 with ⟨_, vcc, rfl, hvcc, hmcc⟩; obtain rfl := evalN_var_eq hvcc rfl
          rcases matchN_con_inv hmcc with ⟨_, ca, rfl, rfl, hclen, hb2⟩ | ⟨_, _, _, hnil⟩
          · rcases ca with _ | ⟨cn, _ | ⟨us', _ | ⟨ty, _ | ⟨ind, _ | ⟨ci, _ | ⟨np', _ | ⟨nf, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hclen)
            rcases evalN_con_inv hb2 with ⟨_, vsc, _, hvsc, rfl⟩
            rcases evalListN_2 hvsc with ⟨_, _, c1, c2, _, _, rfl, hc1, hc2⟩
            obtain rfl := evalN_var_eq hc1 rfl
            rcases evalN_global_inv hc2 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_ctor_claim_names] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_1 hvsg with ⟨_, g1, _, rfl, hg1⟩; obtain rfl := evalN_var_eq hg1 rfl
            rcases ih mg (by omega) hbg with ⟨restNames, rfl, hlen, hall⟩
            refine ⟨cn :: restNames, rfl, by simp [hlen], fun i hi => ?_⟩
            cases i with
            | zero => exact ⟨cn, us', ty, ind, ci, np', nf, rfl, rfl⟩
            | succ i' => exact hall i' (Nat.lt_of_succ_lt_succ hi)
          · cases hnil
        · exact absurd rfl (hne1 [cc, encodeList rest] rfl)

private theorem evalN_compare_ctor_list_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {us np names pctx lvl types r : Val} {ctorsL ccsL : List Val},
    EvalN p n
      [("blk", Val.con "Block" [us, np, names, pctx, lvl, types, encodeList ctorsL]),
       ("ccs", encodeList ccsL)]
      fn_compare_ctor_list.body (Result.val r) →
    ∀ cc ∈ ccsL, ∃ n ty owner cidx ctele nf lvls poss idx indName,
      Val.con "CtorInfo" [n, ty, owner, cidx, ctele, nf, lvls, poss, idx] ∈ ctorsL ∧
      cc = Val.con "CtorClaim" [n, us, ty, indName, cidx, np, nf] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro us np names pctx lvl types r ctorsL ccsL h
    rcases evalN_matchE_inv h with ⟨_, vb, rfl, hvb, hmb⟩; obtain rfl := evalN_var_eq hvb rfl
    rcases matchN_con_inv hmb with ⟨_, bargs, rfl, hv, _, hb1⟩ | ⟨_, _, hne, _⟩
    · injection hv with _ hba; subst hba
      rcases evalN_matchE_inv hb1 with ⟨_, vccs, rfl, hvccs, hmccs⟩; obtain rfl := evalN_var_eq hvccs rfl
      cases ccsL with
      | nil => intro _ hm; cases hm
      | cons cc rest =>
        rcases matchN_con_inv hmccs with ⟨_, _, _, hv0, _, _⟩ | ⟨_, rfl, _, hmccs2⟩
        · simp [encodeList] at hv0
        · rcases matchN_con_inv hmccs2 with ⟨_, a1, rfl, hv1, _, hb2⟩ | ⟨_, _, hne1, _⟩
          · injection hv1 with _ ha1; subst ha1
            rcases evalN_matchE_inv hb2 with ⟨_, vcc, rfl, hvcc, hmcc⟩; obtain rfl := evalN_var_eq hvcc rfl
            rcases matchN_con_inv hmcc with ⟨_, ca, rfl, rfl, hclen, hb3⟩ | ⟨_, _, _, hnil⟩
            · rcases ca with _ | ⟨cn, _ | ⟨cus, _ | ⟨cty, _ | ⟨cind, _ | ⟨ccidx, _ | ⟨cnp, _ | ⟨cnf, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hclen)
              rcases evalN_matchE_inv hb3 with ⟨_, vfi, rfl, hvfi, hmfi⟩
              rcases matchN_con_inv hmfi with ⟨_, _, _, _, _, hab⟩ | ⟨_, rfl, _, hmfi2⟩
              · exact False.elim (evalN_abort_val_false hab)
              · rcases matchN_con_inv hmfi2 with ⟨_, sa, rfl, rfl, hslen, hb4⟩ | ⟨_, _, _, hnil2⟩
                · rcases sa with _ | ⟨c, _ | _⟩ <;> try (cases hslen)
                  rcases evalN_global_inv hvfi with ⟨mf, vsf, df, _, hvsf, hlf, _, hbf⟩
                  rw [hp.l_find_ctor_info] at hlf; injection hlf with hdf; subst hdf
                  rcases evalListN_2 hvsf with ⟨_, _, f1, f2, _, _, rfl, hf1, hf2⟩
                  obtain rfl := evalN_var_eq hf1 rfl; obtain rfl := evalN_var_eq hf2 rfl
                  rcases evalN_find_ctor_info_some hp mf hbf with ⟨hc_mem, ty, o, cidx, ct, nf, lv, ps, idx, rfl⟩
                  rcases evalN_matchE_inv hb4 with ⟨_, vc, rfl, hvc, hmc⟩; obtain rfl := evalN_var_eq hvc rfl
                  rcases matchN_con_inv hmc with ⟨_, cia, rfl, hvci, _, hb5⟩ | ⟨_, _, hne2, _⟩
                  · injection hvci with _ hcia; subst hcia
                    rcases evalN_seq_inv hp hb5 with ⟨_, _, _, _, _, hchk, hrec⟩
                    rcases evalN_global_inv hchk with ⟨_, vschk, dchk, _, hvschk, hlchk, _, _⟩
                    rw [hp.l_checks] at hlchk; injection hlchk with hdchk; subst hdchk
                    rcases evalListN_1 hvschk with ⟨_, _, _, rfl, hl0⟩
                    rcases evalN_con_inv hl0 with ⟨_, l1, _, hl1, _⟩; rcases evalListN_2 hl1 with ⟨_, _, _, _, _, _, rfl, hc1, hr1⟩
                    rcases evalN_con_inv hr1 with ⟨_, l2, _, hl2, _⟩; rcases evalListN_2 hl2 with ⟨_, _, _, _, _, _, rfl, hc2, hr2⟩
                    rcases evalN_con_inv hr2 with ⟨_, l3, _, hl3, _⟩; rcases evalListN_2 hl3 with ⟨_, _, _, _, _, _, rfl, _, hr3⟩
                    rcases evalN_con_inv hr3 with ⟨_, l4, _, hl4, _⟩; rcases evalListN_2 hl4 with ⟨_, _, _, _, _, _, rfl, hc4, hr4⟩
                    rcases evalN_con_inv hr4 with ⟨_, l5, _, hl5, _⟩; rcases evalListN_2 hl5 with ⟨_, _, _, _, _, _, rfl, hc5, hr5⟩
                    rcases evalN_con_inv hr5 with ⟨_, l6, _, hl6, _⟩; rcases evalListN_2 hl6 with ⟨_, _, _, _, _, _, rfl, hc6, _⟩
                    have h1 : cus = us := by
                      rcases evalN_global_inv hc1 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h2 : cty = ty := by
                      rcases evalN_global_inv hc2 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h4 : ccidx = cidx := by
                      rcases evalN_global_inv hc4 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h5 : cnp = np := by
                      rcases evalN_global_inv hc5 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h6 : cnf = nf := by
                      rcases evalN_global_inv hc6 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    rcases h1 with rfl; rcases h2 with rfl; rcases h4 with rfl; rcases h5 with rfl; rcases h6 with rfl
                    rcases evalN_global_inv hrec with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                    rw [hp.l_compare_ctor_list] at hlg; injection hlg with hdg; subst hdg
                    rcases evalListN_2 hvsg with ⟨_, _, g1, g2, _, _, rfl, hg1, hg2⟩
                    obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
                    have hrest := ih mg (by omega) hbg
                    intro cc' hcc'
                    cases hcc' with
                    | head => exact ⟨cn, cty, o, ccidx, ct, cnf, lv, ps, idx, cind, hc_mem, rfl⟩
                    | tail _ ht => exact hrest cc' ht
                  · exact absurd rfl (hne2 [cn, ty, o, cidx, ct, nf, lv, ps, idx] rfl)
                · cases hnil2
            · cases hnil
          · exact absurd rfl (hne1 [cc, encodeList rest] rfl)
    · exact absurd rfl (hne [us, np, names, pctx, lvl, types, encodeList ctorsL] rfl)

private theorem eval_compare_ctors_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {us np names pctx lvl types ccs r : Val} {ctorsL : List Val}
    (h : Eval p [("blk", Val.con "Block" [us, np, names, pctx, lvl, types, encodeList ctorsL]),
                 ("ccs", ccs)]
      fn_compare_ctors.body (Result.val r)) :
    ∃ ccsL, ccs = encodeList ccsL ∧ CtorClaimsOk us np ctorsL ccsL := by
  rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
  rcases match_con_inv hmb with ⟨bargs, hv, _, hb1⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    rcases eval_matchE_inv hb1 with ⟨vnot, hvnot, hmnot⟩
    rcases match_bool_inv hmnot with ⟨rfl, hab⟩ | ⟨rfl, hok⟩
    · exact False.elim (eval_abort_val_false hab)
    · rcases eval_global_inv hvnot with ⟨vsn, dn, hvsn, hln, _, hbn⟩
      rw [hp.l_not] at hln; injection hln with hdn; subst hdn
      rcases evalList_1 hvsn with ⟨vand, rfl, hvand⟩
      rcases eval_not_inv hbn with ⟨rfl, _⟩ | ⟨_, hbad⟩
      · rcases eval_matchE_inv hvand with ⟨vlp, hvlp, hmlp⟩
        rcases match_bool_inv hmlp with ⟨rfl, heq_e⟩ | ⟨rfl, hf⟩
        · rcases eval_global_inv hvlp with ⟨vsl, dl, hvsl, hll, _, hbl⟩
          rw [hp.l_list_p] at hll; injection hll with hdl; subst hdl
          rcases evalList_1 hvsl with ⟨v1, rfl, hv1⟩; obtain rfl := eval_var_eq hv1 rfl
          rcases eval_list_p_true hp hbl with ⟨ccsL, rfl⟩
          rcases eval_prim_inv heq_e with ⟨vse, hvse, hpe⟩
          rcases evalList_2 hvse with ⟨e1, e2, rfl, he1, he2⟩
          rcases eval_global_inv he1 with ⟨vs1, d1, hvs1, hl1, _, hb1'⟩
          rw [hp.l_length] at hl1; injection hl1 with hd1; subst hd1
          rcases evalList_1 hvs1 with ⟨a1, rfl, ha1⟩; obtain rfl := eval_var_eq ha1 rfl
          rcases eval_to_evalN hb1' with ⟨n1, hn1⟩
          rcases evalN_length_inv hp n1 hn1 with ⟨ccsL', hccs', rfl⟩
          obtain rfl := encodeList_inj hccs'
          rcases eval_global_inv he2 with ⟨vs2, d2, hvs2, hl2, _, hb2'⟩
          rw [hp.l_length] at hl2; injection hl2 with hd2; subst hd2
          rcases evalList_1 hvs2 with ⟨a2, rfl, ha2⟩; obtain rfl := eval_var_eq ha2 rfl
          rcases eval_to_evalN hb2' with ⟨n2, hn2⟩
          rcases evalN_length_inv hp n2 hn2 with ⟨ctorsL', hcs', rfl⟩
          obtain rfl := encodeList_inj hcs'
          rcases eval_prim_intEq_inv hpe with ⟨x, y, hx, hy, ⟨_, hxy⟩ | ⟨hbad, _⟩⟩
          · injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
            have hlen : ccsL.length = ctorsL.length := by omega
            rcases eval_seq_inv hp hok with ⟨_, hcl, hdist⟩
            rcases eval_global_inv hcl with ⟨vsg, dg, hvsg, hlg, _, hbg⟩
            rw [hp.l_compare_ctor_list] at hlg; injection hlg with hdg; subst hdg
            rcases evalList_2 hvsg with ⟨g1, g2, rfl, hg1, hg2⟩
            obtain rfl := eval_var_eq hg1 rfl; obtain rfl := eval_var_eq hg2 rfl
            rcases eval_to_evalN hbg with ⟨n3, hn3⟩
            have hall := evalN_compare_ctor_list_sound hp n3 hn3
            rcases eval_matchE_inv hdist with ⟨vd, hvd, hmd⟩
            rcases match_bool_inv hmd with ⟨rfl, _⟩ | ⟨rfl, hab2⟩
            · rcases eval_global_inv hvd with ⟨vsd, dd, hvsd, hld, _, hbd⟩
              rw [hp.l_distinct_p] at hld; injection hld with hdd; subst hdd
              rcases evalList_1 hvsd with ⟨cnv, rfl, hcnv⟩
              rcases eval_global_inv hcnv with ⟨vscn, dcn, hvscn, hlcn, _, hbcn⟩
              rw [hp.l_ctor_claim_names] at hlcn; injection hlcn with hdcn; subst hdcn
              rcases evalList_1 hvscn with ⟨c0, rfl, hc0⟩; obtain rfl := eval_var_eq hc0 rfl
              rcases eval_to_evalN hbcn with ⟨n4, hn4⟩
              rcases evalN_ctor_claim_names_inv hp n4 hn4 with ⟨cnames, rfl, hclen', hcnall⟩
              rcases eval_to_evalN hbd with ⟨n5, hn5⟩
              have hnodup := evalN_distinct_p_true hp n5 hn5
              exact ⟨ccsL, rfl, hlen, ⟨cnames, hclen', hnodup, hcnall⟩, hall⟩
            · exact False.elim (eval_abort_val_false hab2)
          · simp at hbad
        · rcases eval_con_inv hf with ⟨_, _, hbad⟩; simp at hbad
      · simp at hbad
  · exact absurd rfl (hne [us, np, names, pctx, lvl, types, encodeList ctorsL] rfl)

private theorem eval_claimed_expr_eq_sound_aux {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E Δ Γ what claimed generated rt r : Val}
    (h : Eval p [("s", Val.con "Scope" [E, Δ, Γ]), ("what", what), ("claimed", claimed),
                 ("generated", generated), ("rt", rt)]
      fn_claimed_expr_eq.body (Result.val r)) :
    ClaimedExprEqOk S E Δ Γ claimed generated rt := by
  rcases eval_matchE_inv h with ⟨veq, hveq, hmeq⟩
  rcases match_bool_inv hmeq with ⟨rfl, _⟩ | ⟨rfl, hne⟩
  · rcases eval_prim_inv hveq with ⟨vsp, hvsp, hpp⟩
    rcases evalList_2 hvsp with ⟨a1, a2, rfl, ha1, ha2⟩
    obtain rfl := eval_var_eq ha1 rfl; obtain rfl := eval_var_eq ha2 rfl
    exact Or.inl (eval_prim_eq_true hpp)
  · rcases eval_seq_inv hp hne with ⟨v1, hcl, hrest⟩
    rcases eval_global_inv hcl with ⟨vscl, dcl, hvscl, hlcl, hlencl, hbcl⟩
    rcases evalList_1 hvscl with ⟨c1, rfl, hc1⟩; obtain rfl := eval_var_eq hc1 rfl
    have hclosed := hp.checkClosedSound hlcl hlencl hbcl
    rcases eval_seq_inv hp hrest with ⟨v2, hrt, hdeq⟩
    have hty_ok : (∃ t T, rt = Val.con "Some" [t] ∧ S.HasType E Δ Γ claimed T ∧ S.DefEq E Δ Γ T t) ∨
                  (rt = Val.con "None" [] ∧ ∃ T u, S.HasType E Δ Γ claimed T ∧ S.DefEq E Δ Γ T (Val.con "Sort" [u])) := by
      rcases eval_matchE_inv hrt with ⟨vrt, hvrt, hmrt⟩; obtain rfl := eval_var_eq hvrt rfl
      rcases match_con_inv hmrt with ⟨a0, rfl, hl0, hbs⟩ | ⟨_, hmrt2⟩
      · rcases a0 with _ | ⟨t, _ | _⟩ <;> try (cases hl0)
        rcases eval_matchE_inv hbs with ⟨vd, hvd, hmd⟩
        rcases match_bool_inv hmd with ⟨rfl, _⟩ | ⟨rfl, hab⟩
        · rcases eval_global_inv hvd with ⟨vsd, dd, hvsd, hld, hlend, hbd⟩
          rcases evalList_3 hvsd with ⟨d1, d2, d3, rfl, hd1, hd2, hd3⟩
          obtain rfl := eval_var_eq hd1 rfl; obtain rfl := eval_var_eq hd3 rfl
          rcases eval_global_inv hd2 with ⟨vsi, di, hvsi, hli, hleni, hbi⟩
          rcases evalList_2 hvsi with ⟨i1, i2, rfl, hi1, hi2⟩
          obtain rfl := eval_var_eq hi1 rfl; obtain rfl := eval_var_eq hi2 rfl
          exact Or.inl ⟨t, d2, rfl, hp.inferSound hli hleni hbi, hp.defeqSound hld hlend hbd⟩
        · exact False.elim (eval_abort_val_false hab)
      · rcases match_con_inv hmrt2 with ⟨a1, rfl, hl1, hbn⟩ | ⟨_, hnil⟩
        · rcases a1 with _ | _ <;> try (cases hl1)
          rcases eval_global_inv hbn with ⟨vsu, du, hvsu, hlu, hlenu, hbu⟩
          rcases evalList_2 hvsu with ⟨u1, u2, rfl, hu1, hu2⟩
          obtain rfl := eval_var_eq hu1 rfl
          rcases eval_global_inv hu2 with ⟨vsi, di, hvsi, hli, hleni, hbi⟩
          rcases evalList_2 hvsi with ⟨i1, i2, rfl, hi1, hi2⟩
          obtain rfl := eval_var_eq hi1 rfl; obtain rfl := eval_var_eq hi2 rfl
          exact Or.inr ⟨rfl, u2, v2, hp.inferSound hli hleni hbi, hp.ensureSortSound hlu hlenu hbu⟩
        · cases hnil
    rcases eval_matchE_inv hdeq with ⟨vd, hvd, hmd⟩
    rcases match_bool_inv hmd with ⟨rfl, _⟩ | ⟨rfl, hab⟩
    · rcases eval_global_inv hvd with ⟨vsd, dd, hvsd, hld, hlend, hbd⟩
      rcases evalList_3 hvsd with ⟨d1, d2, d3, rfl, hd1, hd2, hd3⟩
      obtain rfl := eval_var_eq hd1 rfl; obtain rfl := eval_var_eq hd2 rfl; obtain rfl := eval_var_eq hd3 rfl
      exact Or.inr ⟨hclosed, hty_ok, hp.defeqSound hld hlend hbd⟩
    · exact False.elim (eval_abort_val_false hab)

private theorem evalN_compare_rules_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E3 recUs r : Val} {crulesL rulesL : List Val} {rts : Val},
    crulesL.length = rulesL.length →
    EvalN p n
      [("s", Val.con "Scope" [E3, recUs, Val.con "Ctx" [Val.int 0, Val.con "Nil" []]]),
       ("crules", encodeList crulesL), ("rules", encodeList rulesL), ("rts", rts)]
      fn_compare_rules.body (Result.val r) →
    RulesMatchOk S E3 recUs crulesL rulesL rts := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E3 recUs r crulesL rulesL rts hlen h
    rcases evalN_matchE_inv h with ⟨_, vcr, rfl, hvcr, hmcr⟩; obtain rfl := evalN_var_eq hvcr rfl
    cases crulesL with
    | nil =>
      cases rulesL with
      | nil => exact RulesMatchOk.nil rts
      | cons _ _ => simp at hlen
    | cons cr rest =>
      cases rulesL with
      | nil => simp at hlen
      | cons r0 more =>
        rcases matchN_con_inv hmcr with ⟨_, _, _, hv0, _, _⟩ | ⟨_, rfl, _, hmcr2⟩
        · simp [encodeList] at hv0
        · rcases matchN_con_inv hmcr2 with ⟨_, a1, rfl, hv1, _, hb1⟩ | ⟨_, _, hne1, _⟩
          · injection hv1 with _ ha1; subst ha1
            rcases evalN_matchE_inv hb1 with ⟨_, vc, rfl, hvc, hmc⟩; obtain rfl := evalN_var_eq hvc rfl
            rcases matchN_con_inv hmc with ⟨_, ca, rfl, rfl, hclen, hb2⟩ | ⟨_, _, _, hnil⟩
            · rcases ca with _ | ⟨cc, _ | ⟨cnf, _ | ⟨crhs, _ | _⟩⟩⟩ <;> try (cases hclen)
              rcases evalN_matchE_inv hb2 with ⟨_, vr, rfl, hvr, hmr⟩; obtain rfl := evalN_var_eq hvr rfl
              rcases matchN_con_inv hmr with ⟨_, ra, rfl, hv2, _, hb3⟩ | ⟨_, _, hne2, _⟩
              · injection hv2 with _ hra; subst hra
                rcases evalN_matchE_inv hb3 with ⟨_, vr0, rfl, hvr0, hmr0⟩; obtain rfl := evalN_var_eq hvr0 rfl
                rcases matchN_con_inv hmr0 with ⟨_, r0a, rfl, rfl, hr0len, hb4⟩ | ⟨_, _, _, hnil2⟩
                · rcases r0a with _ | ⟨ctor, _ | ⟨nf, _ | ⟨rhs, _ | _⟩⟩⟩ <;> try (cases hr0len)
                  rcases evalN_matchE_inv hb4 with ⟨_, vrt, rfl, hvrt, hmrt⟩; obtain rfl := evalN_var_eq hvrt rfl
                  rcases matchN_con_inv hmrt with ⟨_, rta, rfl, rfl, hrtlen, hb5⟩ | ⟨_, _, _, hnil3⟩
                  · rcases rta with _ | ⟨rt, _ | ⟨others, _ | _⟩⟩ <;> try (cases hrtlen)
                    rcases evalN_seq_inv hp hb5 with ⟨_, _, _, _, _, hc1, hb6⟩
                    rcases evalN_seq_inv hp hb6 with ⟨_, _, _, _, _, hc2, hb7⟩
                    rcases evalN_seq_inv hp hb7 with ⟨_, _, _, _, _, hc3, hrec⟩
                    have h1 : cc = ctor := by
                      rcases evalN_global_inv hc1 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    have h2 : cnf = nf := by
                      rcases evalN_global_inv hc2 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_3 hvs with ⟨_, _, _, _, _, _, _, _, _, rfl, _, ha, hb'⟩
                      obtain rfl := evalN_var_eq ha rfl; obtain rfl := evalN_var_eq hb' rfl
                      exact eval_claim_eq_inv (evalN_to_eval hb)
                    rcases h1 with rfl; rcases h2 with rfl
                    have h3 : ClaimedExprEqOk S E3 recUs (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) crhs rhs (Val.con "Some" [rt]) := by
                      rcases evalN_global_inv hc3 with ⟨_, vs, d, _, hvs, hl, _, hb⟩
                      rw [hp.l_claimed_expr_eq] at hl; injection hl with hd; subst hd
                      rcases evalListN_5 hvs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, h1', _, h3', h4', h5'⟩
                      obtain rfl := evalN_var_eq h1' rfl; obtain rfl := evalN_var_eq h3' rfl; obtain rfl := evalN_var_eq h4' rfl
                      rcases evalN_con_inv h5' with ⟨_, vss, _, hvss, rfl⟩
                      rcases evalListN_1 hvss with ⟨_, s1, _, rfl, hs1⟩; obtain rfl := evalN_var_eq hs1 rfl
                      exact eval_claimed_expr_eq_sound_aux hp (evalN_to_eval hb)
                    rcases evalN_global_inv hrec with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                    rw [hp.l_compare_rules] at hlg; injection hlg with hdg; subst hdg
                    rcases evalListN_4 hvsg with ⟨_, _, _, _, g1, g2, g3, g4, _, _, _, _, rfl, hg1, hg2, hg3, hg4⟩
                    obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
                    obtain rfl := evalN_var_eq hg3 rfl; obtain rfl := evalN_var_eq hg4 rfl
                    exact RulesMatchOk.cons cc cnf crhs rhs rt others rest more h3
                      (ih mg (by omega) (Nat.succ.inj hlen) hbg)
                  · cases hnil3
                · cases hnil2
              · exact absurd rfl (hne2 [r0, encodeList more] rfl)
            · cases hnil
          · exact absurd rfl (hne1 [cr, encodeList rest] rfl)

private theorem evalN_rec_claims_named_singleton {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {rn rc : Val} {rcsL : List Val},
    EvalN p n [("n", rn), ("rcs", encodeList rcsL)] fn_rec_claims_named.body
      (Result.val (Val.con "Cons" [rc, Val.con "Nil" []])) →
    rc ∈ rcsL ∧ ∃ lps ty all np ni nmot nmin rules k,
      rc = Val.con "RecClaim" [rn, lps, ty, all, np, ni, nmot, nmin, rules, k] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro rn rc rcsL h
    rcases evalN_matchE_inv h with ⟨_, vr, rfl, hvr, hmr⟩; obtain rfl := evalN_var_eq hvr rfl
    cases rcsL with
    | nil =>
      rcases matchN_con_inv hmr with ⟨_, _, _, _, _, hnil⟩ | ⟨_, _, hne, _⟩
      · rcases evalN_con_inv hnil with ⟨_, _, _, _, hbad⟩; simp at hbad
      · exact absurd rfl (hne [] rfl)
    | cons r0 rest =>
      rcases matchN_con_inv hmr with ⟨_, _, _, hv0, _, _⟩ | ⟨_, rfl, _, hmr2⟩
      · simp [encodeList] at hv0
      · rcases matchN_con_inv hmr2 with ⟨_, a1, rfl, hv1, _, hb1⟩ | ⟨_, _, hne1, _⟩
        · injection hv1 with _ ha1; subst ha1
          rcases evalN_matchE_inv hb1 with ⟨_, vr0, rfl, hvr0, hmr0⟩; obtain rfl := evalN_var_eq hvr0 rfl
          rcases matchN_con_inv hmr0 with ⟨_, ra, rfl, rfl, hrlen, hb2⟩ | ⟨_, _, _, hnil⟩
          · rcases ra with _ | ⟨cn, _ | ⟨lps, _ | ⟨ty, _ | ⟨all, _ | ⟨np, _ | ⟨ni, _ | ⟨nmot, _ | ⟨nmin, _ | ⟨rules, _ | ⟨k, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hrlen)
            rcases evalN_matchE_inv hb2 with ⟨_, veq, rfl, hveq, hmeq⟩
            rcases matchN_bool_inv hmeq with ⟨_, _, ⟨rfl, hhit⟩ | ⟨rfl, hrec⟩⟩
            · rcases evalN_prim_inv hveq with ⟨_, vsp, _, hvsp, hpp⟩
              rcases evalListN_2 hvsp with ⟨_, _, p1, p2, _, _, rfl, hp1, hp2⟩
              obtain rfl := evalN_var_eq hp1 rfl; obtain rfl := evalN_var_eq hp2 rfl
              obtain rfl := eval_prim_eq_true hpp
              rcases evalN_con_inv hhit with ⟨_, vsc, _, hvsc, hceq⟩
              rcases evalListN_2 hvsc with ⟨_, _, c1, _, _, _, rfl, hc1, _⟩
              obtain rfl := evalN_var_eq hc1 rfl
              injection hceq with _ hca; injection hca with hrc _; subst hrc
              exact ⟨List.Mem.head _, lps, ty, all, np, ni, nmot, nmin, rules, k, rfl⟩
            · rcases evalN_global_inv hrec with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
              rw [hp.l_rec_claims_named] at hlg; injection hlg with hdg; subst hdg
              rcases evalListN_2 hvsg with ⟨_, _, g1, g2, _, _, rfl, hg1, hg2⟩
              obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
              rcases ih mg (by omega) hbg with ⟨hmem, hsh⟩
              exact ⟨List.Mem.tail _ hmem, hsh⟩
          · cases hnil
        · exact absurd rfl (hne1 [r0, encodeList rest] rfl)

private theorem eval_compare_rec_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E3 us np names pctx lvl types ctors rc c rts k r : Val}
    (h : Eval p [("env3", E3), ("blk", Val.con "Block" [us, np, names, pctx, lvl, types, ctors]),
                 ("rc", rc), ("c", c), ("rts", rts), ("k", k)]
      fn_compare_rec.body (Result.val r)) :
    ∃ rn induct np0 recUs rty v ht hint ax ok ni nmot nmin rulesL kflag cty crulesL,
      c = Val.con "Constant"
        [rn, Val.con "RecK" [induct, np0, ni, nmot, nmin, encodeList rulesL, kflag],
         recUs, rty, v, ht, hint, ax, ok] ∧
      (∀ cn clps cty0 clall cnp cni cnmot cnmin crules0 ck,
        rc = Val.con "RecClaim" [cn, clps, cty0, clall, cnp, cni, cnmot, cnmin, crules0, ck] →
        clps = recUs ∧ cty0 = cty ∧ clall = names ∧ cnp = np ∧ cni = ni ∧ cnmot = nmot ∧
        cnmin = nmin ∧ crules0 = encodeList crulesL ∧ ck = kflag) ∧
      ClaimedExprEqOk S E3 recUs (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) cty rty (Val.con "None" []) ∧
      RulesMatchOk S E3 recUs crulesL rulesL rts := by
  rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
  rcases match_con_inv hmb with ⟨bargs, hv, _, hb1⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    rcases eval_matchE_inv hb1 with ⟨vrc, hvrc, hmrc⟩; obtain rfl := eval_var_eq hvrc rfl
    rcases match_con_inv hmrc with ⟨ra, rfl, hrlen, hb2⟩ | ⟨_, hnil⟩
    · rcases ra with _ | ⟨cn, _ | ⟨clps, _ | ⟨cty, _ | ⟨clall, _ | ⟨cnp, _ | ⟨cni, _ | ⟨cnmot, _ | ⟨cnmin, _ | ⟨crules, _ | ⟨ck, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hrlen)
      rcases eval_matchE_inv hb2 with ⟨vk, hvk, hmk⟩
      rcases eval_global_inv hvk with ⟨vsk, dk, hvsk, hlk, _, hbk⟩
      rw [hp.l_constant_kind] at hlk; injection hlk with hdk; subst hdk
      rcases evalList_1 hvsk with ⟨k1, rfl, hk1⟩; obtain rfl := eval_var_eq hk1 rfl
      rcases eval_constant_kind_inv hbk with ⟨rn, rk, recUs, rty, v, ht, hint, ax, ok, rfl, rfl⟩
      rcases match_con_inv hmk with ⟨ka, rfl, hklen, hb3⟩ | ⟨_, hnil2⟩
      · rcases ka with _ | ⟨induct, _ | ⟨np0, _ | ⟨ni, _ | ⟨nmot, _ | ⟨nmin, _ | ⟨rules, _ | ⟨kflag, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hklen)
        rcases eval_letE_inv hb3 with ⟨sv, hsv, hb4⟩
        -- Unpack `s = Scope env3 (constant-uparams c) (empty-context)`
        have hsv_eq : sv = Val.con "Scope" [E3, recUs, Val.con "Ctx" [Val.int 0, Val.con "Nil" []]] := by
          rcases eval_con_inv hsv with ⟨vss, hvss, rfl⟩
          rcases evalList_3 hvss with ⟨s1, s2, s3, rfl, hs1, hs2, hs3⟩
          obtain rfl := eval_var_eq hs1 rfl
          rcases eval_global_inv hs2 with ⟨vsu, du, hvsu, hlu, _, hbu⟩
          rw [hp.l_constant_uparams] at hlu; injection hlu with hdu; subst hdu
          rcases evalList_1 hvsu with ⟨u1, rfl, hu1⟩; obtain rfl := eval_var_eq hu1 rfl
          rcases eval_constant_uparams_inv hbu with ⟨_, _, _, _, _, _, _, _, _, hc_eq, rfl⟩
          injection hc_eq with _ hca; injection hca with _ hca2; injection hca2 with _ hca3; injection hca3 with hru _
          subst hru
          rcases eval_global_inv hs3 with ⟨vse, de, hvse, hle, _, hbe⟩
          rw [hp.l_empty_context] at hle; injection hle with hde; subst hde
          obtain rfl := evalList_0 hvse
          rw [eval_empty_context_inv hbe]
        subst hsv_eq
        rcases eval_seq_inv hp hb4 with ⟨_, hchk, hrules_if⟩
        rcases eval_global_inv hchk with ⟨vschk, dchk, hvschk, hlchk, _, _⟩
        rw [hp.l_checks] at hlchk; injection hlchk with hdchk; subst hdchk
        rcases evalList_1 hvschk with ⟨_, rfl, hl0⟩
        rcases eval_con_inv hl0 with ⟨l1, hl1, _⟩; rcases evalList_2 hl1 with ⟨_, _, rfl, hc1, hr1⟩
        rcases eval_con_inv hr1 with ⟨l2, hl2, _⟩; rcases evalList_2 hl2 with ⟨_, _, rfl, hc2, hr2⟩
        rcases eval_con_inv hr2 with ⟨l3, hl3, _⟩; rcases evalList_2 hl3 with ⟨_, _, rfl, hc3, hr3⟩
        rcases eval_con_inv hr3 with ⟨l4, hl4, _⟩; rcases evalList_2 hl4 with ⟨_, _, rfl, hc4, hr4⟩
        rcases eval_con_inv hr4 with ⟨l5, hl5, _⟩; rcases evalList_2 hl5 with ⟨_, _, rfl, hc5, hr5⟩
        rcases eval_con_inv hr5 with ⟨l6, hl6, _⟩; rcases evalList_2 hl6 with ⟨_, _, rfl, hc6, hr6⟩
        rcases eval_con_inv hr6 with ⟨l7, hl7, _⟩; rcases evalList_2 hl7 with ⟨_, _, rfl, hc7, hr7⟩
        rcases eval_con_inv hr7 with ⟨l8, hl8, _⟩; rcases evalList_2 hl8 with ⟨_, _, rfl, hc8, _⟩
        have h1 : clps = recUs := by
          rcases eval_global_inv hc1 with ⟨vs, d, hvs, hl, _, hb⟩
          rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
          rcases evalList_3 hvs with ⟨_, _, _, rfl, _, ha, hb'⟩
          obtain rfl := eval_var_eq ha rfl
          rcases eval_global_inv hb' with ⟨vsu, du, hvsu, hlu, _, hbu⟩
          rw [hp.l_constant_uparams] at hlu; injection hlu with hdu; subst hdu
          rcases evalList_1 hvsu with ⟨u1, rfl, hu1⟩; obtain rfl := eval_var_eq hu1 rfl
          rcases eval_constant_uparams_inv hbu with ⟨_, _, _, _, _, _, _, _, _, hceq, rfl⟩
          injection hceq with _ hca; injection hca with _ hca2; injection hca2 with _ hca3; injection hca3 with hru _
          rw [hru]; exact eval_claim_eq_inv hb
        have h2 : clall = names := by
          rcases eval_global_inv hc2 with ⟨vs, d, hvs, hl, _, hb⟩
          rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
          rcases evalList_3 hvs with ⟨_, _, _, rfl, _, ha, hb'⟩
          obtain rfl := eval_var_eq ha rfl; obtain rfl := eval_var_eq hb' rfl
          exact eval_claim_eq_inv hb
        have h3 : cnp = np := by
          rcases eval_global_inv hc3 with ⟨vs, d, hvs, hl, _, hb⟩
          rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
          rcases evalList_3 hvs with ⟨_, _, _, rfl, _, ha, hb'⟩
          obtain rfl := eval_var_eq ha rfl; obtain rfl := eval_var_eq hb' rfl
          exact eval_claim_eq_inv hb
        have h4 : cni = ni := by
          rcases eval_global_inv hc4 with ⟨vs, d, hvs, hl, _, hb⟩
          rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
          rcases evalList_3 hvs with ⟨_, _, _, rfl, _, ha, hb'⟩
          obtain rfl := eval_var_eq ha rfl; obtain rfl := eval_var_eq hb' rfl
          exact eval_claim_eq_inv hb
        have h5 : cnmot = nmot := by
          rcases eval_global_inv hc5 with ⟨vs, d, hvs, hl, _, hb⟩
          rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
          rcases evalList_3 hvs with ⟨_, _, _, rfl, _, ha, hb'⟩
          obtain rfl := eval_var_eq ha rfl; obtain rfl := eval_var_eq hb' rfl
          exact eval_claim_eq_inv hb
        have h6 : cnmin = nmin := by
          rcases eval_global_inv hc6 with ⟨vs, d, hvs, hl, _, hb⟩
          rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
          rcases evalList_3 hvs with ⟨_, _, _, rfl, _, ha, hb'⟩
          obtain rfl := eval_var_eq ha rfl; obtain rfl := eval_var_eq hb' rfl
          exact eval_claim_eq_inv hb
        have h7 : ck = kflag := by
          rcases eval_global_inv hc7 with ⟨vs, d, hvs, hl, _, hb⟩
          rw [hp.l_claim_eq] at hl; injection hl with hd; subst hd
          rcases evalList_3 hvs with ⟨_, _, _, rfl, _, ha, hb'⟩
          obtain rfl := eval_var_eq ha rfl; obtain rfl := eval_var_eq hb' rfl
          exact eval_claim_eq_inv hb
        have h8 : ClaimedExprEqOk S E3 recUs (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) cty rty (Val.con "None" []) := by
          rcases eval_global_inv hc8 with ⟨vs, d, hvs, hl, _, hb⟩
          rw [hp.l_claimed_expr_eq] at hl; injection hl with hd; subst hd
          rcases evalList_5 hvs with ⟨_, _, _, _, _, rfl, h1', _, h3', h4', h5'⟩
          obtain rfl := eval_var_eq h1' rfl; obtain rfl := eval_var_eq h3' rfl
          rcases eval_global_inv h4' with ⟨vst, dt, hvst, hlt, _, hbt⟩
          rw [hp.l_constant_type] at hlt; injection hlt with hdt; subst hdt
          rcases evalList_1 hvst with ⟨t1, rfl, ht1⟩; obtain rfl := eval_var_eq ht1 rfl
          rcases eval_constant_type_inv hbt with ⟨_, _, _, _, _, _, _, _, _, hceq, rfl⟩
          injection hceq with _ hca; injection hca with _ hca2; injection hca2 with _ hca3; injection hca3 with _ hca4; injection hca4 with hrt' _
          subst hrt'
          rcases eval_con_inv h5' with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
          exact eval_claimed_expr_eq_sound_aux hp hb
        rcases h1 with rfl; rcases h2 with rfl; rcases h3 with rfl; rcases h4 with rfl
        rcases h5 with rfl; rcases h6 with rfl; rcases h7 with rfl
        -- Check `if (and (list? crules) (= (length crules) (length rules))) (compare-rules s crules rules rts) (abort ...)`
        rcases eval_matchE_inv hrules_if with ⟨vand, hvand, hmand⟩
        rcases match_bool_inv hmand with ⟨rfl, hcrules⟩ | ⟨rfl, hab⟩
        · rcases eval_matchE_inv hvand with ⟨vlp, hvlp, hmlp⟩
          rcases match_bool_inv hmlp with ⟨rfl, heq_e⟩ | ⟨rfl, hf⟩
          · rcases eval_global_inv hvlp with ⟨vsl, dl, hvsl, hll, _, hbl⟩
            rw [hp.l_list_p] at hll; injection hll with hdl; subst hdl
            rcases evalList_1 hvsl with ⟨v1, rfl, hv1⟩; obtain rfl := eval_var_eq hv1 rfl
            rcases eval_list_p_true hp hbl with ⟨crulesL, rfl⟩
            rcases eval_prim_inv heq_e with ⟨vse, hvse, hpe⟩
            rcases evalList_2 hvse with ⟨e1, e2, rfl, he1, he2⟩
            rcases eval_global_inv he1 with ⟨vs1, d1, hvs1, hl1, _, hb1'⟩
            rw [hp.l_length] at hl1; injection hl1 with hd1; subst hd1
            rcases evalList_1 hvs1 with ⟨a1, rfl, ha1⟩; obtain rfl := eval_var_eq ha1 rfl
            rcases eval_to_evalN hb1' with ⟨n1, hn1⟩
            rcases evalN_length_inv hp n1 hn1 with ⟨crulesL', hcr', rfl⟩
            obtain rfl := encodeList_inj hcr'
            rcases eval_global_inv he2 with ⟨vs2, d2, hvs2, hl2, _, hb2'⟩
            rw [hp.l_length] at hl2; injection hl2 with hd2; subst hd2
            rcases evalList_1 hvs2 with ⟨a2, rfl, ha2⟩; obtain rfl := eval_var_eq ha2 rfl
            rcases eval_to_evalN hb2' with ⟨n2, hn2⟩
            rcases evalN_length_inv hp n2 hn2 with ⟨rulesL, rfl, rfl⟩
            rcases eval_prim_intEq_inv hpe with ⟨x, y, hx, hy, ⟨_, hxy⟩ | ⟨hbad, _⟩⟩
            · injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
              have hlen : crulesL.length = rulesL.length := by omega
              rcases eval_global_inv hcrules with ⟨vsg, dg, hvsg, hlg, _, hbg⟩
              rw [hp.l_compare_rules] at hlg; injection hlg with hdg; subst hdg
              rcases evalList_4 hvsg with ⟨g1, g2, g3, g4, rfl, hg1, hg2, hg3, hg4⟩
              obtain rfl := eval_var_eq hg1 rfl; obtain rfl := eval_var_eq hg2 rfl
              obtain rfl := eval_var_eq hg3 rfl; obtain rfl := eval_var_eq hg4 rfl
              rcases eval_to_evalN hbg with ⟨n3, hn3⟩
              have hrm := evalN_compare_rules_sound hp n3 hlen hn3
              -- Note: `np0` is the `RecK` numParams; we don't need `np0 = np` here except in `RecClaimsOk`!
              -- Wait: `compare-rec` checks `claim= cnp p` (where `p` is the block's `np`), NOT `np0`!
              -- So `c` has `np0` in `RecK`, and `rc` has `np`! Let's check: in `RecClaimsOk` we can existentially quantify `np0`!
              exact ⟨rn, induct, np0, clps, rty, v, ht, hint, ax, ok, cni, cnmot, cnmin, rulesL, ck, cty, crulesL,
                rfl, fun _ _ _ _ _ _ _ _ _ _ hrc => by injection hrc with _ ha; simp at ha; exact ⟨ha.2.1.symm, ha.2.2.1.symm, ha.2.2.2.1.symm, ha.2.2.2.2.1.symm, ha.2.2.2.2.2.1.symm, ha.2.2.2.2.2.2.1.symm, ha.2.2.2.2.2.2.2.1.symm, ha.2.2.2.2.2.2.2.2.1.symm, ha.2.2.2.2.2.2.2.2.2.symm⟩,
                h8, hrm⟩
            · simp at hbad
          · rcases eval_con_inv hf with ⟨_, _, hbad⟩; simp at hbad
        · exact False.elim (eval_abort_val_false hab)
      · cases hnil2
    · cases hnil
  · exact absurd rfl (hne [us, np, names, pctx, lvl, types, ctors] rfl)

private theorem evalN_compare_gens_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {E3 us np names pctx lvl types ctors k r : Val} {rcsL gensL : List Val},
    EvalN p n
      [("env3", E3), ("blk", Val.con "Block" [us, np, names, pctx, lvl, types, ctors]),
       ("rcs", encodeList rcsL), ("gens", encodeList gensL), ("k", k)]
      fn_compare_gens.body (Result.val r) →
    ∀ g ∈ gensL, ∃ c rts rn induct np0 recUs rty v ht hint ax ok ni nmot nmin rulesL kflag rc cty crulesL,
      g = Val.con "GenRec" [c, rts] ∧
      c = Val.con "Constant"
        [rn, Val.con "RecK" [induct, np0, ni, nmot, nmin, encodeList rulesL, kflag],
         recUs, rty, v, ht, hint, ax, ok] ∧
      rc ∈ rcsL ∧
      rc = Val.con "RecClaim" [rn, recUs, cty, names, np, ni, nmot, nmin, encodeList crulesL, kflag] ∧
      ClaimedExprEqOk S E3 recUs (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) cty rty (Val.con "None" []) ∧
      RulesMatchOk S E3 recUs crulesL rulesL rts := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E3 us np names pctx lvl types ctors k r rcsL gensL h
    rcases evalN_matchE_inv h with ⟨_, vg, rfl, hvg, hmg⟩; obtain rfl := evalN_var_eq hvg rfl
    cases gensL with
    | nil => intro _ hm; cases hm
    | cons g rest =>
      rcases matchN_con_inv hmg with ⟨_, _, _, hv0, _, _⟩ | ⟨_, rfl, _, hmg2⟩
      · simp [encodeList] at hv0
      · rcases matchN_con_inv hmg2 with ⟨_, a1, rfl, hv1, _, hb1⟩ | ⟨_, _, hne1, _⟩
        · injection hv1 with _ ha1; subst ha1
          rcases evalN_matchE_inv hb1 with ⟨_, vg0, rfl, hvg0, hmg0⟩; obtain rfl := evalN_var_eq hvg0 rfl
          rcases matchN_con_inv hmg0 with ⟨_, ga, rfl, rfl, hglen, hb2⟩ | ⟨_, _, _, hnil⟩
          · rcases ga with _ | ⟨c, _ | ⟨rts, _ | _⟩⟩ <;> try (cases hglen)
            rcases evalN_matchE_inv hb2 with ⟨_, vrcn, rfl, hvrcn, hmrcn⟩
            rcases matchN_con_inv hmrcn with ⟨_, ca, rfl, rfl, hclen, hb3⟩ | ⟨_, rfl, _, hmrcn2⟩
            · rcases ca with _ | ⟨rc, _ | ⟨more, _ | _⟩⟩ <;> try (cases hclen)
              rcases evalN_matchE_inv hb3 with ⟨_, veq, rfl, hveq, hmeq⟩
              rcases matchN_bool_inv hmeq with ⟨_, _, ⟨rfl, hseq⟩ | ⟨rfl, hab⟩⟩
              · rcases evalN_prim_inv hveq with ⟨_, vsp, _, hvsp, hpp⟩
                rcases evalListN_2 hvsp with ⟨_, _, p1, p2, _, _, rfl, hp1, hp2⟩
                obtain rfl := evalN_var_eq hp1 rfl
                rcases evalN_con_inv hp2 with ⟨_, vsn, _, hvsn, rfl⟩; obtain rfl := evalListN_0 hvsn
                obtain rfl := eval_prim_eq_true hpp
                rcases evalN_global_inv hvrcn with ⟨mn, vsn', dn, _, hvsn', hln, _, hbn⟩
                rw [hp.l_rec_claims_named] at hln; injection hln with hdn; subst hdn
                rcases evalListN_2 hvsn' with ⟨_, _, n1, n2, _, _, rfl, hn1, hn2⟩
                obtain rfl := evalN_var_eq hn2 rfl
                rcases evalN_global_inv hn1 with ⟨_, vscn, dcn, _, hvscn, hlcn, _, hbcn⟩
                rw [hp.l_constant_name] at hlcn; injection hlcn with hdcn; subst hdcn
                rcases evalListN_1 hvscn with ⟨_, c0, _, rfl, hc0⟩; obtain rfl := evalN_var_eq hc0 rfl
                rcases eval_constant_name_inv (evalN_to_eval hbcn) with ⟨rn0, _, _, _, _, _, _, _, _, hceq0, rfl⟩
                rcases evalN_rec_claims_named_singleton hp mn hbn with ⟨hrc_mem, lps0, ty0, all0, np0', ni0, nmot0, nmin0, rules0, k0, hrc_eq⟩
                rcases evalN_seq_inv hp hseq with ⟨_, _, _, _, _, hcr, hrec⟩
                rcases evalN_global_inv hcr with ⟨_, vscr, dcr, _, hvscr, hlcr, _, hbcr⟩
                rw [hp.l_compare_rec] at hlcr; injection hlcr with hdcr; subst hdcr
                rcases evalListN_6 hvscr with ⟨_, _, _, _, _, _, r1, r2, r3, r4, r5, r6, _, _, _, _, _, _, rfl, hr1, hr2, hr3, hr4, hr5, hr6⟩
                obtain rfl := evalN_var_eq hr1 rfl; obtain rfl := evalN_var_eq hr2 rfl; obtain rfl := evalN_var_eq hr3 rfl
                obtain rfl := evalN_var_eq hr4 rfl; obtain rfl := evalN_var_eq hr5 rfl; obtain rfl := evalN_var_eq hr6 rfl
                rcases eval_compare_rec_sound hp (evalN_to_eval hbcr) with
                  ⟨rn, induct, np0, recUs, rty, v, ht, hint, ax, ok, ni, nmot, nmin, rulesL, kflag, cty, crulesL, hceq1, hrcf, htyok, hrm⟩
                rw [hceq1] at hceq0; injection hceq0 with _ hca0; injection hca0 with hrn_eq _; subst hrn_eq
                rcases hrcf rn lps0 ty0 all0 np0' ni0 nmot0 nmin0 rules0 k0 hrc_eq with
                  ⟨hlps, hty0, hall0, hnp0', hni0, hnmot0, hnmin0, hrules0, hk0⟩
                subst hlps; subst hty0; subst hall0; subst hnp0'; subst hni0; subst hnmot0; subst hnmin0; subst hrules0; subst hk0
                rcases evalN_global_inv hrec with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                rw [hp.l_compare_gens] at hlg; injection hlg with hdg; subst hdg
                rcases evalListN_5 hvsg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hg1, hg2, hg3, hg4, hg5⟩
                obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl; obtain rfl := evalN_var_eq hg3 rfl
                obtain rfl := evalN_var_eq hg4 rfl; obtain rfl := evalN_var_eq hg5 rfl
                have hrest := ih mg (by omega) hbg
                intro g' hg'
                cases hg' with
                | head =>
                  exact ⟨c, rts, rn, induct, np0, lps0, rty, v, ht, hint, ax, ok, ni0, nmot0, nmin0, rulesL, k0, rc, ty0, crulesL,
                    rfl, hceq1, hrc_mem, hrc_eq, htyok, hrm⟩
                | tail _ ht' => exact hrest g' ht'
              · exact False.elim (evalN_abort_val_false hab)
            · rcases matchN_con_inv hmrcn2 with ⟨_, _, _, _, _, hab⟩ | ⟨_, _, _, hnil2⟩
              · exact False.elim (evalN_abort_val_false hab)
              · cases hnil2
          · cases hnil
        · exact absurd rfl (hne1 [g, encodeList rest] rfl)

private theorem eval_compare_recs_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E3 us np names pctx lvl types ctors rcs k r : Val} {gensL : List Val}
    (h : Eval p [("env3", E3), ("blk", Val.con "Block" [us, np, names, pctx, lvl, types, ctors]),
                 ("rcs", rcs), ("gens", encodeList gensL), ("k", k)]
      fn_compare_recs.body (Result.val r)) :
    ∃ rcsL, rcs = encodeList rcsL ∧ RecClaimsOk S E3 np names rcsL gensL := by
  rcases eval_matchE_inv h with ⟨vand, hvand, hmand⟩
  rcases match_bool_inv hmand with ⟨rfl, hT⟩ | ⟨rfl, hab⟩
  · rcases eval_matchE_inv hvand with ⟨vlp, hvlp, hmlp⟩
    rcases match_bool_inv hmlp with ⟨rfl, heq_e⟩ | ⟨rfl, hf⟩
    · rcases eval_global_inv hvlp with ⟨vsl, dl, hvsl, hll, _, hbl⟩
      rw [hp.l_list_p] at hll; injection hll with hdl; subst hdl
      rcases evalList_1 hvsl with ⟨v1, rfl, hv1⟩; obtain rfl := eval_var_eq hv1 rfl
      rcases eval_list_p_true hp hbl with ⟨rcsL, rfl⟩
      rcases eval_prim_inv heq_e with ⟨vse, hvse, hpe⟩
      rcases evalList_2 hvse with ⟨e1, e2, rfl, he1, he2⟩
      rcases eval_global_inv he1 with ⟨vs1, d1, hvs1, hl1, _, hb1'⟩
      rw [hp.l_length] at hl1; injection hl1 with hd1; subst hd1
      rcases evalList_1 hvs1 with ⟨a1, rfl, ha1⟩; obtain rfl := eval_var_eq ha1 rfl
      rcases eval_to_evalN hb1' with ⟨n1, hn1⟩
      rcases evalN_length_inv hp n1 hn1 with ⟨rcsL', hrcs', rfl⟩
      obtain rfl := encodeList_inj hrcs'
      rcases eval_global_inv he2 with ⟨vs2, d2, hvs2, hl2, _, hb2'⟩
      rw [hp.l_length] at hl2; injection hl2 with hd2; subst hd2
      rcases evalList_1 hvs2 with ⟨a2, rfl, ha2⟩; obtain rfl := eval_var_eq ha2 rfl
      rcases eval_to_evalN hb2' with ⟨n2, hn2⟩
      rcases evalN_length_inv hp n2 hn2 with ⟨gensL', hgs', rfl⟩
      obtain rfl := encodeList_inj hgs'
      rcases eval_prim_intEq_inv hpe with ⟨x, y, hx, hy, ⟨_, hxy⟩ | ⟨hbad, _⟩⟩
      · injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
        have hlen : rcsL.length = gensL.length := by omega
        rcases eval_global_inv hT with ⟨vsg, dg, hvsg, hlg, _, hbg⟩
        rw [hp.l_compare_gens] at hlg; injection hlg with hdg; subst hdg
        rcases evalList_5 hvsg with ⟨g1, g2, g3, g4, g5, rfl, hg1, hg2, hg3, hg4, hg5⟩
        obtain rfl := eval_var_eq hg1 rfl; obtain rfl := eval_var_eq hg2 rfl; obtain rfl := eval_var_eq hg3 rfl
        obtain rfl := eval_var_eq hg4 rfl; obtain rfl := eval_var_eq hg5 rfl
        rcases eval_to_evalN hbg with ⟨n3, hn3⟩
        exact ⟨rcsL, rfl, hlen, evalN_compare_gens_sound hp n3 hn3⟩
      · simp at hbad
    · rcases eval_con_inv hf with ⟨_, _, hbad⟩; simp at hbad
  · exact False.elim (eval_abort_val_false hab)

/-- **O-IND-5 (`claimed-expr=` and `compare-claims`, I-EXPORT / R-IND-1):**
    1. `claimed-expr=` enforces syntactic equality or (closed + well-typed + `DefEq`).
    2. `compare-claims` accepts `(NoClaims)`, or `(Claims tcs ccs rcs)` satisfying the
       declarative postcondition `CompareClaimsOk` (pairwise type-claim equality,
       bijective constructor-claim matching, and recursor metadata + type + rule RHS
       verification via `ClaimedExprEqOk`). -/
theorem O_IND_5_compare_claims_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    (∀ {E Δ Γ what claimed generated rt r : Val},
      Eval p [("s", Val.con "Scope" [E, Δ, Γ]), ("what", what), ("claimed", claimed),
              ("generated", generated), ("rt", rt)]
        fn_claimed_expr_eq.body (Result.val r) →
      ClaimedExprEqOk S E Δ Γ claimed generated rt) ∧
    (∀ {E3 us np names pctx lvl : Val} {typesL ctorsL gensL : List Val} {claims isRec isRefl k nnested r : Val},
      Eval p [("env3", E3),
              ("blk", Val.con "Block" [us, np, names, pctx, lvl, encodeList typesL, encodeList ctorsL]),
              ("claims", claims), ("gens", encodeList gensL),
              ("is-rec", isRec), ("is-refl", isRefl), ("k", k), ("nnested", nnested)]
        fn_compare_claims.body (Result.val r) →
      CompareClaimsOk S E3 us np names typesL ctorsL gensL isRec isRefl nnested claims) := by
  constructor
  · intro E Δ Γ what claimed generated rt r h
    exact eval_claimed_expr_eq_sound_aux hp h
  · intro E3 us np names pctx lvl typesL ctorsL gensL claims isRec isRefl k nnested r h
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; obtain rfl := eval_var_eq hvc rfl
    rcases match_con_inv hmc with ⟨a0, rfl, hl0, _⟩ | ⟨_, hmc2⟩
    · rcases a0 with _ | _
      · exact Or.inl rfl
      · cases hl0
    · rcases match_con_inv hmc2 with ⟨a1, rfl, hl1, hb⟩ | ⟨_, hnil⟩
      · rcases a1 with _ | ⟨tcs, _ | ⟨ccs, _ | ⟨rcs, _ | _⟩⟩⟩ <;> try (cases hl1)
        rcases eval_seq_inv hp hb with ⟨v1, hct, hb2⟩
        rcases eval_seq_inv hp hb2 with ⟨v2, hcc, hcr⟩
        rcases eval_global_inv hct with ⟨vs1, d1, hvs1, hl1', _, hb1'⟩
        rw [hp.l_compare_types] at hl1'; injection hl1' with hd1; subst hd1
        rcases evalList_5 hvs1 with ⟨t1, t2, t3, t4, t5, rfl, ht1, ht2, ht3, ht4, ht5⟩
        obtain rfl := eval_var_eq ht1 rfl; obtain rfl := eval_var_eq ht2 rfl
        obtain rfl := eval_var_eq ht3 rfl; obtain rfl := eval_var_eq ht4 rfl; obtain rfl := eval_var_eq ht5 rfl
        rcases eval_global_inv hcc with ⟨vs2, d2, hvs2, hl2', _, hb2'⟩
        rw [hp.l_compare_ctors] at hl2'; injection hl2' with hd2; subst hd2
        rcases evalList_2 hvs2 with ⟨c1, c2, rfl, hc1, hc2⟩
        obtain rfl := eval_var_eq hc1 rfl; obtain rfl := eval_var_eq hc2 rfl
        rcases eval_global_inv hcr with ⟨vs3, d3, hvs3, hl3', _, hb3'⟩
        rw [hp.l_compare_recs] at hl3'; injection hl3' with hd3; subst hd3
        rcases evalList_5 hvs3 with ⟨r1, r2, r3, r4, r5, rfl, hr1, hr2, hr3, hr4, hr5⟩
        obtain rfl := eval_var_eq hr1 rfl; obtain rfl := eval_var_eq hr2 rfl
        obtain rfl := eval_var_eq hr3 rfl; obtain rfl := eval_var_eq hr4 rfl; obtain rfl := eval_var_eq hr5 rfl
        rcases eval_compare_types_sound hp hb1' with ⟨tcsL, rfl, htcok⟩
        rcases eval_compare_ctors_sound hp hb2' with ⟨ccsL, rfl, hccok⟩
        rcases eval_compare_recs_sound hp hb3' with ⟨rcsL, rfl, hrcok⟩
        exact Or.inr ⟨tcsL, ccsL, rcsL, rfl, htcok, hccok, hrcok⟩
      · cases hnil

private theorem eval_check_block_fresh_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E types : Val} {allNames : List Val} {r : Val}
    (h : Eval p [("env", E), ("types", types), ("all-names", encodeList allNames)]
      fn_check_block_fresh.body (Result.val r)) :
    types ≠ Val.con "Nil" [] ∧
    (∀ n ∈ allNames, S.EnvLookup E n none) ∧
    allNames.Nodup := by
  rcases eval_matchE_inv h with ⟨v1, hv1, hm1⟩
  rcases match_bool_inv hm1 with ⟨rfl, hab1⟩ | ⟨rfl, hb2⟩
  · exact False.elim (eval_abort_val_false hab1)
  · rcases eval_prim_inv hv1 with ⟨vs1, hvs1, hp1⟩
    rcases evalList_2 hvs1 with ⟨a1, a2, rfl, ha1, ha2⟩
    obtain rfl := eval_var_eq ha1 rfl
    rcases eval_con_inv ha2 with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
    rcases eval_prim_equal_inv hp1 with ⟨hbad, _⟩ | ⟨_, hne_nil⟩
    · simp at hbad
    · rcases eval_matchE_inv hb2 with ⟨v2, hv2, hm2⟩
      rcases match_bool_inv hm2 with ⟨rfl, hab2⟩ | ⟨rfl, hb3⟩
      · exact False.elim (eval_abort_val_false hab2)
      · rcases eval_global_inv hv2 with ⟨vsn2, dn2, hvsn2, hln2, _, hbn2⟩
        rw [hp.l_not] at hln2; injection hln2 with hdn2; subst hdn2
        rcases evalList_1 hvsn2 with ⟨val2, rfl, hval2⟩
        rcases eval_not_inv hbn2 with ⟨rfl, _⟩ | ⟨_, hbad2⟩
        · rcases eval_global_inv hval2 with ⟨vsa, da, hvsa, hla, _, hba⟩
          rw [hp.l_all_p] at hla; injection hla with hda; subst hda
          rcases evalList_2 hvsa with ⟨fn1, an1, rfl, hfn1, han1⟩
          have hlam := eval_lam_inv hfn1; subst hlam
          obtain rfl := eval_var_eq han1 rfl
          rcases eval_to_evalN hba with ⟨nA, hbaN⟩
          rcases evalN_all_p_inv hp nA hbaN with ⟨_, hall⟩ | ⟨hbad3, _⟩
          · have hfresh : ∀ n ∈ allNames, S.EnvLookup E n none := by
              intro n hn
              have hc := hall n hn
              rcases eval_call_inv hc with ⟨ps, bd, ce, vsx, hfnx, hvsx, _, hbx⟩
              have hfeq := eval_var_eq hfnx rfl; injection hfeq with hps hbd hce; subst hps; subst hbd; subst hce
              rcases evalList_1 hvsx with ⟨vx, rfl, hvx⟩; obtain rfl := eval_var_eq hvx rfl
              rcases eval_matchE_inv hbx with ⟨vl, hvl, hml⟩
              rcases match_con_inv hml with ⟨a0, rfl, hl0, _⟩ | ⟨_, hml2⟩
              · rcases a0 with _ | _ <;> try (cases hl0)
                rcases eval_global_inv hvl with ⟨vsl, dl, hvsl, hll, _, hbl⟩
                rw [hp.l_env_lookup] at hll; injection hll with hdl; subst hdl
                rcases evalList_2 hvsl with ⟨l1, l2, rfl, hl1, hl2⟩
                obtain rfl := eval_var_eq hl1 rfl; obtain rfl := eval_var_eq hl2 rfl
                exact S.envLookupNone hbl
              · rcases match_con_inv hml2 with ⟨a1, rfl, hl1, hbf⟩ | ⟨_, hnil⟩
                · rcases eval_con_inv hbf with ⟨_, _, hbad4⟩; simp at hbad4
                · cases hnil
            rcases eval_matchE_inv hb3 with ⟨v3, hv3, hm3⟩
            rcases match_bool_inv hm3 with ⟨rfl, hab3⟩ | ⟨rfl, _⟩
            · exact False.elim (eval_abort_val_false hab3)
            · rcases eval_global_inv hv3 with ⟨vsn3, dn3, hvsn3, hln3, _, hbn3⟩
              rw [hp.l_not] at hln3; injection hln3 with hdn3; subst hdn3
              rcases evalList_1 hvsn3 with ⟨vd3, rfl, hvd3⟩
              rcases eval_not_inv hbn3 with ⟨rfl, _⟩ | ⟨_, hbad4⟩
              · rcases eval_global_inv hvd3 with ⟨vsd, dd, hvsd, hld, _, hbd⟩
                rw [hp.l_distinct_p] at hld; injection hld with hdd; subst hdd
                rcases evalList_1 hvsd with ⟨an2, rfl, han2⟩; obtain rfl := eval_var_eq han2 rfl
                rcases eval_to_evalN hbd with ⟨nD, hbdN⟩
                exact ⟨hne_nil, hfresh, evalN_distinct_p_true hp nD hbdN⟩
              · simp at hbad4
          · simp at hbad3
        · simp at hbad2

private theorem eval_check_num_params_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {npv r : Val}
    (h : Eval p [("p", npv)] fn_check_num_params.body (Result.val r)) :
    ∃ np : Int, npv = Val.int np ∧ 0 ≤ np := by
  rcases eval_matchE_inv h with ⟨vand, hvand, hmand⟩
  rcases match_bool_inv hmand with ⟨rfl, _⟩ | ⟨rfl, hab⟩
  · rcases eval_matchE_inv hvand with ⟨vi, hvi, hmi⟩
    rcases match_bool_inv hmi with ⟨rfl, hiT⟩ | ⟨rfl, hiF⟩
    · rcases eval_prim_inv hvi with ⟨vsp, hvsp, hpp⟩
      rcases evalList_1 hvsp with ⟨a1, rfl, ha1⟩; obtain rfl := eval_var_eq ha1 rfl
      rcases eval_prim_intp_inv hpp with ⟨_, np, rfl⟩ | ⟨hbad, _⟩
      · rcases eval_global_inv hiT with ⟨vsn, dn, hvsn, hln, _, hbn⟩
        rw [hp.l_not] at hln; injection hln with hdn; subst hdn
        rcases evalList_1 hvsn with ⟨vlt, rfl, hvlt⟩
        rcases eval_not_inv hbn with ⟨_, hbad2⟩ | ⟨rfl, _⟩
        · simp at hbad2
        · rcases eval_prim_inv hvlt with ⟨vsl, hvsl, hpl⟩
          rcases evalList_2 hvsl with ⟨l1, l2, rfl, hl1, hl2⟩
          obtain rfl := eval_var_eq hl1 rfl; obtain rfl := eval_int_inv hl2
          rcases eval_prim_intLt_inv hpl with ⟨x, y, hx, hy, ⟨hbad3, _⟩ | ⟨_, hge⟩⟩
          · simp at hbad3
          · injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
            exact ⟨np, rfl, by omega⟩
      · simp at hbad
    · rcases eval_con_inv hiF with ⟨_, _, hbad⟩; simp at hbad
  · exact False.elim (eval_abort_val_false hab)

private theorem evalN_check_ctors_closed_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {csL : List Val} {r : Val},
    EvalN p n [("ctors", encodeList csL)] fn_check_ctors_closed.body (Result.val r) →
    ∀ c ∈ csL, ∃ cn cty, c = Val.con "IndCtor" [cn, cty] ∧ S.Closed cty := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro csL r h
    rcases evalN_matchE_inv h with ⟨_, vc, rfl, hvc, hm⟩
    obtain rfl := evalN_var_eq hvc rfl
    cases csL with
    | nil => intro _ hm'; cases hm'
    | cons c rest =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨_, rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, hv, _, hb1⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          rcases evalN_matchE_inv hb1 with ⟨_, vc2, rfl, hvc2, hmc2⟩
          obtain rfl := evalN_var_eq hvc2 rfl
          rcases matchN_con_inv hmc2 with ⟨_, cargs, rfl, rfl, hclen, hb2⟩ | ⟨_, _, _, hnil⟩
          · rcases cargs with _ | ⟨cn, _ | ⟨cty, _ | _⟩⟩ <;> try (cases hclen)
            rcases evalN_seq_inv hp hb2 with ⟨_, m2, _, _, hm2, hcl, hrest⟩
            rcases evalN_global_inv hcl with ⟨_, vscl, dcl, _, hvscl, hlcl, hlencl, hbcl⟩
            rcases evalListN_1 hvscl with ⟨_, vty, _, rfl, hvty⟩; obtain rfl := evalN_var_eq hvty rfl
            have hcty := hp.checkClosedSound hlcl hlencl (evalN_to_eval hbcl)
            rcases evalN_global_inv hrest with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_check_ctors_closed] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_1 hvsg with ⟨_, vr, _, rfl, hvr⟩; obtain rfl := evalN_var_eq hvr rfl
            have hall := ih mg (by omega) hbg
            intro c' hc'
            cases hc' with
            | head => exact ⟨cn, cty, rfl, hcty⟩
            | tail _ ht => exact hall c' ht
          · cases hnil
        · exact absurd rfl (hne [c, encodeList rest] rfl)

private theorem evalN_check_block_closed_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {tsL : List Val} {r : Val},
    EvalN p n [("types", encodeList tsL)] fn_check_block_closed.body (Result.val r) →
    ∀ t ∈ tsL, ∃ tn tty csL,
      t = Val.con "IndType" [tn, tty, encodeList csL] ∧ S.Closed tty ∧
      ∀ c ∈ csL, ∃ cn cty, c = Val.con "IndCtor" [cn, cty] ∧ S.Closed cty := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro tsL r h
    rcases evalN_matchE_inv h with ⟨_, vt, rfl, hvt, hm⟩
    obtain rfl := evalN_var_eq hvt rfl
    cases tsL with
    | nil => intro _ hm'; cases hm'
    | cons t rest =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨_, rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, hv, _, hb1⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ hargs; subst hargs
          rcases evalN_matchE_inv hb1 with ⟨_, vt2, rfl, hvt2, hmt2⟩
          obtain rfl := evalN_var_eq hvt2 rfl
          rcases matchN_con_inv hmt2 with ⟨_, targs, rfl, rfl, htlen, hb2⟩ | ⟨_, _, _, hnil⟩
          · rcases targs with _ | ⟨tn, _ | ⟨tty, _ | ⟨cs, _ | _⟩⟩⟩ <;> try (cases htlen)
            rcases evalN_seq_inv hp hb2 with ⟨_, m2, _, _, hm2, hcl1, hb3⟩
            rcases evalN_global_inv hcl1 with ⟨_, vscl, dcl, _, hvscl, hlcl, hlencl, hbcl⟩
            rcases evalListN_1 hvscl with ⟨_, vty, _, rfl, hvty⟩; obtain rfl := evalN_var_eq hvty rfl
            have htty := hp.checkClosedSound hlcl hlencl (evalN_to_eval hbcl)
            rcases evalN_seq_inv hp hb3 with ⟨m3, m4, _, hm3, hm4, hcl2, hrest⟩
            rcases evalN_global_inv hcl2 with ⟨mcl, vscl2, dcl2, _, hvscl2, hlcl2, _, hbcl2⟩
            rw [hp.l_check_ctors_closed] at hlcl2; injection hlcl2 with hdcl2; subst hdcl2
            rcases evalListN_1 hvscl2 with ⟨_, vcs, _, rfl, hvcs⟩; obtain rfl := evalN_var_eq hvcs rfl
            -- Extract `cs = encodeList csL` from `hbcl2`
            have hcsL : ∃ csL, cs = encodeList csL := by
              have aux : ∀ m0 {cs' r' : Val},
                  EvalN p m0 [("ctors", cs')] fn_check_ctors_closed.body (Result.val r') →
                  ∃ csL, cs' = encodeList csL := by
                intro m0; induction m0 using Nat.strongRecOn with
                | ind m0 ihm =>
                  intro cs' r' h0
                  rcases evalN_matchE_inv h0 with ⟨_, v0, rfl, hv0, hm0⟩
                  obtain rfl := evalN_var_eq hv0 rfl
                  rcases matchN_con_inv hm0 with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hm0'⟩
                  · rcases a0 with _ | _
                    · exact ⟨[], rfl⟩
                    · cases hl0
                  · rcases matchN_con_inv hm0' with ⟨_, a1, rfl, rfl, hl1, hb0⟩ | ⟨_, _, _, hnil0⟩
                    · rcases a1 with _ | ⟨cc, _ | ⟨cr, _ | _⟩⟩ <;> try (cases hl1)
                      rcases evalN_matchE_inv hb0 with ⟨_, vc0, rfl, hvc0, hmc0⟩
                      obtain rfl := evalN_var_eq hvc0 rfl
                      rcases matchN_con_inv hmc0 with ⟨_, ca0, rfl, rfl, hcl0, hbs0⟩ | ⟨_, _, _, hnil1⟩
                      · rcases ca0 with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> try (cases hcl0)
                        rcases evalN_seq_inv hp hbs0 with ⟨_, _, _, _, hm2', _, hrr⟩
                        rcases evalN_global_inv hrr with ⟨mg0, vsg0, dg0, rfl, hvsg0, hlg0, _, hbg0⟩
                        rw [hp.l_check_ctors_closed] at hlg0; injection hlg0 with hdg0; subst hdg0
                        rcases evalListN_1 hvsg0 with ⟨_, vr0, _, rfl, hvr0⟩; obtain rfl := evalN_var_eq hvr0 rfl
                        rcases ihm mg0 (by omega) hbg0 with ⟨restL, rfl⟩
                        exact ⟨Val.con "IndCtor" [ca1, ca2] :: restL, rfl⟩
                      · cases hnil1
                    · cases hnil0
              exact aux mcl hbcl2
            rcases hcsL with ⟨csL, rfl⟩
            have hcs_ok := evalN_check_ctors_closed_sound hp mcl hbcl2
            rcases evalN_global_inv hrest with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_check_block_closed] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_1 hvsg with ⟨_, vr, _, rfl, hvr⟩; obtain rfl := evalN_var_eq hvr rfl
            have hall := ih mg (by omega) hbg
            intro t' ht'
            cases ht' with
            | head => exact ⟨tn, tty, csL, rfl, htty, hcs_ok⟩
            | tail _ ht => exact hall t' ht
          · cases hnil
        · exact absurd rfl (hne [t, encodeList rest] rfl)

private theorem eval_check_more_types_is_list {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {s0 p0 sp l ts r : Val},
    EvalN p n [("s0", s0), ("p", p0), ("sp", sp), ("l", l), ("types", ts)]
      fn_check_more_types.body (Result.val r) →
    ∃ tsL, ts = encodeList tsL := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s0 p0 sp l ts r h
    rcases evalN_matchE_inv h with ⟨_, vt, rfl, hvt, hmt⟩; obtain rfl := evalN_var_eq hvt rfl
    rcases matchN_con_inv hmt with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hmt2⟩
    · rcases a0 with _ | _
      · exact ⟨[], rfl⟩
      · cases hl0
    · rcases matchN_con_inv hmt2 with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil⟩
      · rcases a1 with _ | ⟨t, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
        rcases evalN_matchE_inv hb1 with ⟨_, _, rfl, _, hmtc⟩
        rcases matchN_con_inv hmtc with ⟨_, ta, rfl, rfl, htlen, hb2⟩ | ⟨_, _, _, hnil2⟩
        · rcases ta with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try (cases htlen)
          rcases evalN_matchE_inv hb2 with ⟨_, _, rfl, _, hml⟩
          rcases matchN_bool_inv hml with ⟨_, _, ⟨rfl, hcons⟩ | ⟨rfl, hab⟩⟩
          · rcases evalN_con_inv hcons with ⟨_, vsc, _, hvsc, _⟩
            rcases evalListN_2 hvsc with ⟨_, _, _, _, _, _, rfl, _, hrec⟩
            rcases evalN_global_inv hrec with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_check_more_types] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_5 hvsg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _, _, _, _, hg5⟩
            obtain rfl := evalN_var_eq hg5 rfl
            rcases ih mg (by omega) hbg with ⟨restL, rfl⟩
            exact ⟨t :: restL, rfl⟩
          · exact False.elim (evalN_abort_val_false hab)
        · cases hnil2
      · cases hnil

private theorem eval_check_types_is_list {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {s0 us np names types r : Val}
    (h : Eval p [("s0", s0), ("us", us), ("p", np), ("names", names), ("types", types)]
      fn_check_types.body (Result.val r)) :
    ∃ tsL, types = encodeList tsL := by
  rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩; obtain rfl := eval_var_eq hvt rfl
  rcases match_con_inv hmt with ⟨a0, rfl, hl0, hb1⟩ | ⟨_, hnil⟩
  · rcases a0 with _ | ⟨t0, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl0)
    rcases eval_matchE_inv hb1 with ⟨_, _, hmtc⟩
    rcases match_con_inv hmtc with ⟨ta, rfl, htlen, hb2⟩ | ⟨_, hnil2⟩
    · rcases ta with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try (cases htlen)
      rcases eval_con_inv hb2 with ⟨vsb, hvsb, _⟩
      rcases evalList_7 hvsb with ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, _, hinfos, _⟩
      rcases eval_con_inv hinfos with ⟨vsc, hvsc, _⟩
      rcases evalList_2 hvsc with ⟨_, _, rfl, _, hmore⟩
      rcases eval_global_inv hmore with ⟨vsm, dm, hvsm, hlm, _, hbm⟩
      rw [hp.l_check_more_types] at hlm; injection hlm with hdm; subst hdm
      rcases evalList_5 hvsm with ⟨_, _, _, _, _, rfl, _, _, _, _, hm5⟩
      obtain rfl := eval_var_eq hm5 rfl
      rcases eval_to_evalN hbm with ⟨nm, hnm⟩
      rcases eval_check_more_types_is_list hp nm hnm with ⟨restL, rfl⟩
      exact ⟨t0 :: restL, rfl⟩
    · cases hnil2
  · cases hnil

private theorem eval_with_ctors_inv {p : Prog} {us np names pctx lvl types ctors0 ctors r : Val}
    (h : Eval p [("blk", Val.con "Block" [us, np, names, pctx, lvl, types, ctors0]), ("ctors", ctors)]
      fn_with_ctors.body (Result.val r)) :
    r = Val.con "Block" [us, np, names, pctx, lvl, types, ctors] := by
  rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
  rcases match_con_inv hmb with ⟨bargs, hv, _, hb⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    rcases eval_con_inv hb with ⟨vs, hvs, rfl⟩
    rcases evalList_7 hvs with ⟨a1, a2, a3, a4, a5, a6, a7, rfl, h1, h2, h3, h4, h5, h6, h7⟩
    obtain rfl := eval_var_eq h1 rfl; obtain rfl := eval_var_eq h2 rfl; obtain rfl := eval_var_eq h3 rfl
    obtain rfl := eval_var_eq h4 rfl; obtain rfl := eval_var_eq h5 rfl; obtain rfl := eval_var_eq h6 rfl
    obtain rfl := eval_var_eq h7 rfl; rfl
  · exact absurd rfl (hne [us, np, names, pctx, lvl, types, ctors0] rfl)

private theorem genRecsShape_is_list {np ntypes nctors recUs k axioms ts gens : Val}
    (h : GenRecsShape np ntypes nctors recUs k axioms ts gens) :
    ∃ gensL, gens = encodeList gensL := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨restL, rfl⟩
    exact ⟨_ :: restL, rfl⟩

private theorem genRecsShape_names_ok {p : Prog} {S : IndSem p}
    {np ntypes nctors recUs k axioms ts gens : Val}
    (h : GenRecsShape np ntypes nctors recUs k axioms ts gens)
    (hts : TypeInfosNamesOk S ts) :
    GensNamesOk S gens := by
  induction h with
  | nil => exact ⟨[], rfl, fun _ hm => by cases hm⟩
  | cons n ty tele nidx cs restT rules rtype rts restG _ ih =>
    rcases hts with ⟨tsL, hts_eq, hts_ok⟩
    cases tsL with
    | nil => simp [encodeList] at hts_eq
    | cons t0 restL =>
      injection hts_eq with _ ha; injection ha with ht0 hrest; injection hrest with hrest' _
      have hn : S.IsName n := hts_ok t0 List.mem_cons_self n ty tele nidx cs ht0.symm
      rcases ih ⟨restL, hrest', fun t' ht' => hts_ok t' (List.mem_cons_of_mem _ ht')⟩ with ⟨gensL, hgens_eq, hgens_ok⟩
      refine ⟨_ :: gensL, by rw [hgens_eq]; rfl, fun g hg => ?_⟩
      cases hg with
      | head =>
        intro c rts' rn k' us' ty' v ht' hint ax ok hg_eq hc_eq
        injection hg_eq with _ hga; injection hga with hc_eq' _; subst hc_eq'
        injection hc_eq with _ hca; injection hca with hrn _; subst hrn
        exact S.recNameIsName hn
      | tail _ hg' => exact hgens_ok g hg'

private theorem eval_block_level_inv {p : Prog} {us np names pctx lvl types ctors r : Val}
    (h : Eval p [("blk", Val.con "Block" [us, np, names, pctx, lvl, types, ctors])]
      fn_block_level.body (Result.val r)) : r = lvl := by
  rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
  rcases match_con_inv hmb with ⟨bargs, hv, _, hb⟩ | ⟨hne, _⟩
  · injection hv with _ hba; subst hba
    exact (eval_var_eq hb rfl).symm
  · exact absurd rfl (hne [us, np, names, pctx, lvl, types, ctors] rfl)

private theorem eval_block_impredicative32_inv {p : Prog} {fls r : Val}
    (h : Eval p [("fls", fls)] fn_block_impredicative32_p.body (Result.val r)) :
    ∃ imp ik proj eta large rest,
      fls = Val.con "Cons" [Val.con "IndFlags" [imp, ik, proj, eta, large], rest] ∧ r = imp := by
  rcases eval_matchE_inv h with ⟨vf, hvf, hmf⟩; obtain rfl := eval_var_eq hvf rfl
  rcases match_con_inv hmf with ⟨a1, rfl, hl1, hb1⟩ | ⟨_, hnil⟩
  · rcases a1 with _ | ⟨f, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
    rcases eval_matchE_inv hb1 with ⟨vf2, hvf2, hmf2⟩; obtain rfl := eval_var_eq hvf2 rfl
    rcases match_con_inv hmf2 with ⟨a2, rfl, hl2, hb2⟩ | ⟨_, hnil2⟩
    · rcases a2 with _ | ⟨imp, _ | ⟨ik, _ | ⟨proj, _ | ⟨eta, _ | ⟨large, _ | _⟩⟩⟩⟩⟩ <;> try (cases hl2)
      exact ⟨imp, ik, proj, eta, large, rest, rfl, (eval_var_eq hb2 rfl).symm⟩
    · cases hnil2
  · cases hnil

private theorem eval_block_large32_inv {p : Prog} {fls r : Val}
    (h : Eval p [("fls", fls)] fn_block_large32_p.body (Result.val r)) :
    ∃ imp ik proj eta large rest,
      fls = Val.con "Cons" [Val.con "IndFlags" [imp, ik, proj, eta, large], rest] ∧ r = large := by
  rcases eval_matchE_inv h with ⟨vf, hvf, hmf⟩; obtain rfl := eval_var_eq hvf rfl
  rcases match_con_inv hmf with ⟨a1, rfl, hl1, hb1⟩ | ⟨_, hnil⟩
  · rcases a1 with _ | ⟨f, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
    rcases eval_matchE_inv hb1 with ⟨vf2, hvf2, hmf2⟩; obtain rfl := eval_var_eq hvf2 rfl
    rcases match_con_inv hmf2 with ⟨a2, rfl, hl2, hb2⟩ | ⟨_, hnil2⟩
    · rcases a2 with _ | ⟨imp, _ | ⟨ik, _ | ⟨proj, _ | ⟨eta, _ | ⟨large, _ | _⟩⟩⟩⟩⟩ <;> try (cases hl2)
      exact ⟨imp, ik, proj, eta, large, rest, rfl, (eval_var_eq hb2 rfl).symm⟩
    · cases hnil2
  · cases hnil

private theorem eval_block_k32_inv {p : Prog} {fls r : Val}
    (h : Eval p [("fls", fls)] fn_block_k32_p.body (Result.val r)) :
    ∃ imp ik proj eta large rest,
      fls = Val.con "Cons" [Val.con "IndFlags" [imp, ik, proj, eta, large], rest] ∧ r = ik := by
  rcases eval_matchE_inv h with ⟨vf, hvf, hmf⟩; obtain rfl := eval_var_eq hvf rfl
  rcases match_con_inv hmf with ⟨a1, rfl, hl1, hb1⟩ | ⟨_, hnil⟩
  · rcases a1 with _ | ⟨f, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
    rcases eval_matchE_inv hb1 with ⟨vf2, hvf2, hmf2⟩; obtain rfl := eval_var_eq hvf2 rfl
    rcases match_con_inv hmf2 with ⟨a2, rfl, hl2, hb2⟩ | ⟨_, hnil2⟩
    · rcases a2 with _ | ⟨imp, _ | ⟨ik, _ | ⟨proj, _ | ⟨eta, _ | ⟨large, _ | _⟩⟩⟩⟩⟩ <;> try (cases hl2)
      exact ⟨imp, ik, proj, eta, large, rest, rfl, (eval_var_eq hb2 rfl).symm⟩
    · cases hnil2
  · cases hnil

private theorem evalN_nth_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {xs : List Val} {i : Int} {r : Val},
    0 ≤ i →
    EvalN p n [("xs", encodeList xs), ("i", Val.int i)] fn_nth.body (Result.val r) →
    ∃ (hi : i.toNat < xs.length), r = xs[i.toNat] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs i r hi0 h
    rcases evalN_matchE_inv h with ⟨_, vxs, rfl, hvxs, hm⟩
    obtain rfl := evalN_var_eq hvxs rfl
    cases xs with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨_, _, _, hnil⟩
      · simp [encodeList] at hv
      · cases hnil
    | cons hd tl =>
      rcases matchN_con_inv hm with ⟨_, a1, rfl, hv, _, hb⟩ | ⟨_, _, hne, _⟩
      · injection hv with _ hargs; subst hargs
        rcases evalN_matchE_inv hb with ⟨_, veq, rfl, hveq, hmeq⟩
        rcases evalN_prim_inv hveq with ⟨_, vsp, _, hvsp, hpp⟩
        rcases evalListN_2 hvsp with ⟨_, _, p1, p2, _, _, rfl, hp1, hp2⟩
        obtain rfl := evalN_var_eq hp1 rfl; obtain rfl := evalN_int_inv hp2
        rcases eval_prim_intEq_inv hpp with ⟨ix, iy, hix, hiy, heq⟩
        injection hix with hix'; injection hiy with hiy'; subst hix'; subst hiy'
        rcases matchN_bool_inv hmeq with ⟨_, _, ⟨rfl, hT⟩ | ⟨rfl, hF⟩⟩
        · rcases heq with ⟨_, rfl⟩ | ⟨hbad, _⟩
          · obtain rfl := evalN_var_eq hT rfl
            exact ⟨by simp, rfl⟩
          · simp at hbad
        · rcases heq with ⟨hbad, _⟩ | ⟨_, hne0⟩
          · simp at hbad
          · rcases evalN_global_inv hF with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_nth] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_2 hvsg with ⟨_, _, g1, g2, _, _, rfl, hg1, hg2⟩
            obtain rfl := evalN_var_eq hg1 rfl
            rcases evalN_prim_inv hg2 with ⟨_, vsub, _, hvsub, hpsub⟩
            rcases evalListN_2 hvsub with ⟨_, _, s1, s2, _, _, rfl, hs1, hs2⟩
            obtain rfl := evalN_var_eq hs1 rfl; obtain rfl := evalN_int_inv hs2
            rcases eval_prim_sub_inv hpsub with ⟨sx, sy, hsx, hsy, rfl⟩
            injection hsx with hsx'; injection hsy with hsy'; subst hsx'; subst hsy'
            have hi1 : 0 ≤ i - 1 := by omega
            rcases ih mg (by omega) hi1 hbg with ⟨hsub, hr⟩
            have hto : i.toNat = (i - 1).toNat + 1 := by omega
            have hlt : i.toNat < (hd :: tl).length := by simp only [List.length_cons]; omega
            refine ⟨hlt, ?_⟩
            rw [hr]
            generalize i.toNat = k at hlt hto ⊢
            subst hto
            rfl
      · exact absurd rfl (hne [hd, encodeList tl] rfl)

private theorem evalN_ctors_of_inv {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {csL : List Val} {j i : Int} {r : Val},
    EvalN p n [("ctors", encodeList csL), ("j", Val.int j), ("i", Val.int i)]
      fn_ctors_of.body (Result.val r) →
    ∃ mineL, r = encodeList mineL ∧
      ∀ ic ∈ mineL, ∃ (ci : Int) (c : Val), ic = Val.con "MkPair" [Val.int ci, c] ∧ c ∈ csL := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro csL j i r h
    rcases evalN_matchE_inv h with ⟨_, vcs, rfl, hvcs, hm⟩
    obtain rfl := evalN_var_eq hvcs rfl
    cases csL with
    | nil =>
      rcases matchN_con_inv hm with ⟨_, a0, rfl, _, hl0, hb0⟩ | ⟨_, _, hne, _⟩
      · rcases a0 with _ | _
        · rcases evalN_con_inv hb0 with ⟨_, vsn, _, hvsn, rfl⟩; obtain rfl := evalListN_0 hvsn
          exact ⟨[], rfl, fun _ hm' => by cases hm'⟩
        · cases hl0
      · exact absurd rfl (hne [] rfl)
    | cons c rest =>
      rcases matchN_con_inv hm with ⟨_, _, _, hv, _, _⟩ | ⟨_, rfl, _, hm2⟩
      · simp [encodeList] at hv
      · rcases matchN_con_inv hm2 with ⟨_, a1, rfl, hv, _, hb1⟩ | ⟨_, _, hne, _⟩
        · injection hv with _ ha1; subst ha1
          rcases evalN_matchE_inv hb1 with ⟨_, vc, rfl, hvc, hmc⟩
          obtain rfl := evalN_var_eq hvc rfl
          rcases matchN_con_inv hmc with ⟨_, ca, rfl, rfl, hclen, hb2⟩ | ⟨_, _, _, hnil⟩
          · rcases ca with _ | ⟨cn, _ | ⟨cty, _ | ⟨ow, _ | ⟨cidx, _ | ⟨ct, _ | ⟨nf, _ | ⟨lv, _ | ⟨po, _ | ⟨idx, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hclen)
            rcases evalN_matchE_inv hb2 with ⟨_, veq, rfl, _, hmeq⟩
            rcases matchN_bool_inv hmeq with ⟨_, _, ⟨rfl, hT⟩ | ⟨rfl, hF⟩⟩
            · rcases evalN_con_inv hT with ⟨_, vsc, _, hvsc, rfl⟩
              rcases evalListN_2 hvsc with ⟨_, _, c1, c2, _, _, rfl, hc1, hc2⟩
              rcases evalN_con_inv hc1 with ⟨_, vsp, _, hvsp, rfl⟩
              rcases evalListN_2 hvsp with ⟨_, _, p1, p2, _, _, rfl, hp1, hp2⟩
              obtain rfl := evalN_var_eq hp1 rfl; obtain rfl := evalN_var_eq hp2 rfl
              rcases evalN_global_inv hc2 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
              rw [hp.l_ctors_of] at hlg; injection hlg with hdg; subst hdg
              rcases evalListN_3 hvsg with ⟨_, _, _, g1, g2, g3, _, _, _, rfl, hg1, hg2, hg3⟩
              obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
              rcases evalN_prim_inv hg3 with ⟨_, vsa, _, hvsa, hpa⟩
              rcases evalListN_2 hvsa with ⟨_, _, a1', a2', _, _, rfl, ha1', ha2'⟩
              obtain rfl := evalN_var_eq ha1' rfl; obtain rfl := evalN_int_inv ha2'
              rcases eval_prim_add_inv hpa with ⟨x, y, hx, hy, rfl⟩
              injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
              rcases ih mg (by omega) hbg with ⟨restL, rfl, hrest⟩
              refine ⟨_ :: restL, rfl, fun ic hic => ?_⟩
              cases hic with
              | head => exact ⟨i, _, rfl, List.mem_cons_self⟩
              | tail _ ht =>
                rcases hrest ic ht with ⟨ci', c', rfl, hc'⟩
                exact ⟨ci', c', rfl, List.mem_cons_of_mem _ hc'⟩
            · rcases evalN_global_inv hF with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
              rw [hp.l_ctors_of] at hlg; injection hlg with hdg; subst hdg
              rcases evalListN_3 hvsg with ⟨_, _, _, g1, g2, g3, _, _, _, rfl, hg1, hg2, hg3⟩
              obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
              rcases evalN_prim_inv hg3 with ⟨_, vsa, _, hvsa, hpa⟩
              rcases evalListN_2 hvsa with ⟨_, _, a1', a2', _, _, rfl, ha1', ha2'⟩
              obtain rfl := evalN_var_eq ha1' rfl; obtain rfl := evalN_int_inv ha2'
              rcases eval_prim_add_inv hpa with ⟨x, y, hx, hy, rfl⟩
              injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
              rcases ih mg (by omega) hbg with ⟨restL, rfl, hrest⟩
              refine ⟨restL, rfl, fun ic hic => ?_⟩
              rcases hrest ic hic with ⟨ci', c', rfl, hc'⟩
              exact ⟨ci', c', rfl, List.mem_cons_of_mem _ hc'⟩
          · cases hnil
        · exact absurd rfl (hne [c, encodeList rest] rfl)

/-- Declarative postcondition of `validate-flags32` (format 3.2.0, Lean PR #16595):
    every `IndFlags` entry in `fls` (starting at block position `j`) satisfies the
    projection, eta, K-like, and large-elimination soundness conditions. -/
inductive ValidateFlags32Ok {p : Prog} (S : IndSem p) (typesL ctorsL : List Val) (lvl isRec : Val) :
    Val → Int → Prop where
  | nil (j : Int) : ValidateFlags32Ok S typesL ctorsL lvl isRec (Val.con "Nil" []) j
  | cons (j : Int) (hj : j.toNat < typesL.length)
      (n ty tele nidx cs imp ik proj eta large rest : Val) (mineL : List Val) :
      typesL[j.toNat] = Val.con "TypeInfo" [n, ty, tele, nidx, cs] →
      (∀ ic ∈ mineL, ∃ (ci : Int) (c : Val), ic = Val.con "MkPair" [Val.int ci, c] ∧ c ∈ ctorsL) →
      (proj = Val.con "True" [] → mineL.length = 1 ∧ nidx = Val.int 0 ∧ imp = Val.con "False" []) →
      (eta = Val.con "True" [] → proj = Val.con "True" [] ∧ isRec = Val.con "False" []) →
      (ik = Val.con "True" [] →
        typesL.length = 1 ∧ S.LevelEquiv lvl (Val.con "Zero" []) ∧
        ∃ ci cn cty co ccidx cct clv cposs cidx,
          mineL = [Val.con "MkPair" [ci, Val.con "CtorInfo" [cn, cty, co, ccidx, cct, Val.int 0, clv, cposs, cidx]]]) →
      (large = Val.con "True" [] →
        imp = Val.con "False" [] ∧
        (S.LevelLeq (Val.con "Succ" [Val.con "Zero" []]) lvl ∨
         (typesL.length = 1 ∧
          (mineL.length = 0 ∨ (mineL.length = 1 ∧ (eta = Val.con "True" [] ∨ ik = Val.con "True" [])))))) →
      ValidateFlags32Ok S typesL ctorsL lvl isRec rest (j + 1) →
      ValidateFlags32Ok S typesL ctorsL lvl isRec
        (Val.con "Cons" [Val.con "IndFlags" [imp, ik, proj, eta, large], rest]) j

private theorem evalN_validate_flags32_sound {p : Prog} {S : IndSem p} (hp : IndProg p S) :
    ∀ n {us np names pctx lvl isRec fls r : Val} {typesL ctorsL : List Val} {j : Int},
    0 ≤ j →
    EvalN p n
      [("blk", Val.con "Block" [us, np, names, pctx, lvl, encodeList typesL, encodeList ctorsL]),
       ("is-rec", isRec), ("fls", fls), ("j", Val.int j)]
      fn_validate_flags32.body (Result.val r) →
    ValidateFlags32Ok S typesL ctorsL lvl isRec fls j := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro us np names pctx lvl isRec fls r typesL ctorsL j hj0 h
    rcases evalN_matchE_inv h with ⟨_, vfls, rfl, hvfls, hmfls⟩
    obtain rfl := evalN_var_eq hvfls rfl
    rcases matchN_con_inv hmfls with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hmfls2⟩
    · rcases a0 with _ | _
      · exact ValidateFlags32Ok.nil j
      · cases hl0
    · rcases matchN_con_inv hmfls2 with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil⟩
      · rcases a1 with _ | ⟨f, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
        rcases evalN_matchE_inv hb1 with ⟨_, vblk, rfl, hvblk, hmblk⟩
        obtain rfl := evalN_var_eq hvblk rfl
        rcases matchN_con_inv hmblk with ⟨_, bargs, rfl, hbv, _, hb2⟩ | ⟨_, _, hneB, _⟩
        · injection hbv with _ hba; subst hba
          rcases evalN_matchE_inv hb2 with ⟨_, vnth, rfl, hvnth, hmnth⟩
          rcases evalN_global_inv hvnth with ⟨mn, vsn, dn, _, hvsn, hln, _, hbn⟩
          rw [hp.l_nth] at hln; injection hln with hdn; subst hdn
          rcases evalListN_2 hvsn with ⟨_, _, n1, n2, _, _, rfl, hn1, hn2⟩
          obtain rfl := evalN_var_eq hn1 rfl; obtain rfl := evalN_var_eq hn2 rfl
          rcases evalN_nth_inv hp mn hj0 hbn with ⟨hj, hnth_eq⟩
          rcases matchN_con_inv hmnth with ⟨_, ta, rfl, hti, htlen, hb3⟩ | ⟨_, _, _, hnil2⟩
          · rcases ta with _ | ⟨tn, _ | ⟨tty, _ | ⟨tele, _ | ⟨nidx, _ | ⟨cs, _ | _⟩⟩⟩⟩⟩ <;> try (cases htlen)
            have htype_j : typesL[j.toNat] = Val.con "TypeInfo" [tn, tty, tele, nidx, cs] := by
              rw [← hnth_eq, hti]
            rcases evalN_matchE_inv hb3 with ⟨_, vf, rfl, hvf, hmf⟩
            obtain rfl := evalN_var_eq hvf rfl
            rcases matchN_con_inv hmf with ⟨_, fa, rfl, rfl, hflen, hb4⟩ | ⟨_, _, _, hnil3⟩
            · rcases fa with _ | ⟨imp, _ | ⟨ik, _ | ⟨proj, _ | ⟨eta, _ | ⟨large, _ | _⟩⟩⟩⟩⟩ <;> try (cases hflen)
              -- let ntypes = length types
              rcases evalN_letE_inv hb4 with ⟨_, ntypes, rfl, hntypes, hb5⟩
              rcases evalN_global_inv hntypes with ⟨mnt, vsnt, dnt, _, hvsnt, hlnt, _, hbnt⟩
              rw [hp.l_length] at hlnt; injection hlnt with hdnt; subst hdnt
              rcases evalListN_1 hvsnt with ⟨_, vt1, _, rfl, hvt1⟩; obtain rfl := evalN_var_eq hvt1 rfl
              rcases evalN_length_inv hp mnt hbnt with ⟨typesL', hts', rfl⟩
              obtain rfl := encodeList_inj hts'
              -- let mine = ctors-of ctors j 0
              rcases evalN_letE_inv hb5 with ⟨_, mine, rfl, hmine, hb6⟩
              rcases evalN_global_inv hmine with ⟨mco, vsco, dco, _, hvsco, hlco, _, hbco⟩
              rw [hp.l_ctors_of] at hlco; injection hlco with hdco; subst hdco
              rcases evalListN_3 hvsco with ⟨_, _, _, co1, co2, co3, _, _, _, rfl, hco1, hco2, hco3⟩
              obtain rfl := evalN_var_eq hco1 rfl; obtain rfl := evalN_var_eq hco2 rfl
              obtain rfl := evalN_int_inv hco3
              rcases evalN_ctors_of_inv hp mco hbco with ⟨mineL, rfl, hmineL⟩
              -- let m = length mine
              rcases evalN_letE_inv hb6 with ⟨_, mv, rfl, hmv, hb7⟩
              rcases evalN_global_inv hmv with ⟨mlm, vslm, dlm, _, hvslm, hllm, _, hblm⟩
              rw [hp.l_length] at hllm; injection hllm with hdlm; subst hdlm
              rcases evalListN_1 hvslm with ⟨_, vm1, _, rfl, hvm1⟩; obtain rfl := evalN_var_eq hvm1 rfl
              rcases evalN_length_inv hp mlm hblm with ⟨mineL', hm', rfl⟩
              obtain rfl := encodeList_inj hm'
              -- Guard 1: proj
              rcases evalN_matchE_inv hb7 with ⟨_, vg1, rfl, hvg1, hmg1⟩
              rcases matchN_bool_inv hmg1 with ⟨_, _, ⟨rfl, hab1⟩ | ⟨rfl, hb8⟩⟩
              · exact False.elim (evalN_abort_val_false hab1)
              · have hproj_ok : proj = Val.con "True" [] →
                    mineL.length = 1 ∧ nidx = Val.int 0 ∧ imp = Val.con "False" [] := by
                  intro hprojT
                  rcases evalN_matchE_inv hvg1 with ⟨_, vp1, _, hvp1, hmp1⟩
                  have hp1eq := evalN_var_eq hvp1 rfl; rw [hprojT] at hp1eq; subst hp1eq
                  rcases matchN_bool_inv hmp1 with ⟨_, _, ⟨_, hnot1⟩ | ⟨hbad, _⟩⟩
                  · rcases evalN_global_inv hnot1 with ⟨_, vsn1, dn1, _, hvsn1, hln1, _, hbn1⟩
                    rw [hp.l_not] at hln1; injection hln1 with hdn1; subst hdn1
                    rcases evalListN_1 hvsn1 with ⟨_, vn1, _, rfl, hvn1⟩
                    rcases evalN_not_inv hbn1 with ⟨rfl, _⟩ | ⟨_, hbad2⟩
                    · rcases evalN_matchE_inv hvn1 with ⟨_, vm1', _, hvm1', hmm1'⟩
                      rcases matchN_bool_inv hmm1' with ⟨_, _, ⟨rfl, hm1T⟩ | ⟨rfl, hm1F⟩⟩
                      · rcases evalN_prim_inv hvm1' with ⟨_, vsp1, _, hvsp1, hpp1⟩
                        rcases evalListN_2 hvsp1 with ⟨_, _, a1', a2', _, _, rfl, ha1', ha2'⟩
                        obtain rfl := evalN_var_eq ha1' rfl; obtain rfl := evalN_int_inv ha2'
                        rcases eval_prim_intEq_inv hpp1 with ⟨mx, my, hmx, hmy, ⟨_, hm1eq⟩ | ⟨hbad3, _⟩⟩
                        · injection hmx with hmx'; injection hmy with hmy'; subst hmx'; subst hmy'
                          have hmLen1 : mineL.length = 1 := by omega
                          rcases evalN_matchE_inv hm1T with ⟨_, vn0, _, hvn0, hmn0⟩
                          rcases matchN_bool_inv hmn0 with ⟨_, _, ⟨rfl, hn0T⟩ | ⟨rfl, hn0F⟩⟩
                          · rcases evalN_prim_inv hvn0 with ⟨_, vsp2, _, hvsp2, hpp2⟩
                            rcases evalListN_2 hvsp2 with ⟨_, _, b1', b2', _, _, rfl, hb1', hb2'⟩
                            obtain rfl := evalN_var_eq hb1' rfl; obtain rfl := evalN_int_inv hb2'
                            rcases eval_prim_intEq_inv hpp2 with ⟨nx, ny, hnx, hny, ⟨_, hn0eq⟩ | ⟨hbad4, _⟩⟩
                            · injection hny with hny'; subst hny'; subst hn0eq
                              rcases evalN_global_inv hn0T with ⟨_, vsn2, dn2, _, hvsn2, hln2, _, hbn2⟩
                              rw [hp.l_not] at hln2; injection hln2 with hdn2; subst hdn2
                              rcases evalListN_1 hvsn2 with ⟨_, vi2, _, rfl, hvi2⟩
                              obtain rfl := evalN_var_eq hvi2 rfl
                              rcases evalN_not_inv hbn2 with ⟨_, hbad5⟩ | ⟨himpF, _⟩
                              · simp at hbad5
                              · exact ⟨hmLen1, hnx, himpF⟩
                            · simp at hbad4
                          · rcases evalN_con_inv hn0F with ⟨_, _, _, _, hbad4⟩; simp at hbad4
                        · simp at hbad3
                      · rcases evalN_con_inv hm1F with ⟨_, _, _, _, hbad3⟩; simp at hbad3
                    · simp at hbad2
                  · simp at hbad
                -- Guard 2: eta
                rcases evalN_matchE_inv hb8 with ⟨_, vg2, rfl, hvg2, hmg2⟩
                rcases matchN_bool_inv hmg2 with ⟨_, _, ⟨rfl, hab2⟩ | ⟨rfl, hb9⟩⟩
                · exact False.elim (evalN_abort_val_false hab2)
                · have heta_ok : eta = Val.con "True" [] →
                      proj = Val.con "True" [] ∧ isRec = Val.con "False" [] := by
                    intro hetaT
                    rcases evalN_matchE_inv hvg2 with ⟨_, ve1, _, hve1, hme1⟩
                    have he1eq := evalN_var_eq hve1 rfl; rw [hetaT] at he1eq; subst he1eq
                    rcases matchN_bool_inv hme1 with ⟨_, _, ⟨_, hnot2⟩ | ⟨hbad, _⟩⟩
                    · rcases evalN_global_inv hnot2 with ⟨_, vsn1, dn1, _, hvsn1, hln1, _, hbn1⟩
                      rw [hp.l_not] at hln1; injection hln1 with hdn1; subst hdn1
                      rcases evalListN_1 hvsn1 with ⟨_, vn1, _, rfl, hvn1⟩
                      rcases evalN_not_inv hbn1 with ⟨rfl, _⟩ | ⟨_, hbad2⟩
                      · rcases evalN_matchE_inv hvn1 with ⟨_, vp2, _, hvp2, hmp2⟩
                        have hp2eq := evalN_var_eq hvp2 rfl
                        rcases matchN_bool_inv hmp2 with ⟨_, _, ⟨hvp2T, hp2T⟩ | ⟨_, hp2F⟩⟩
                        · rcases evalN_global_inv hp2T with ⟨_, vsn2, dn2, _, hvsn2, hln2, _, hbn2⟩
                          rw [hp.l_not] at hln2; injection hln2 with hdn2; subst hdn2
                          rcases evalListN_1 hvsn2 with ⟨_, vr2, _, rfl, hvr2⟩
                          obtain rfl := evalN_var_eq hvr2 rfl
                          rcases evalN_not_inv hbn2 with ⟨_, hbad3⟩ | ⟨hisRecF, _⟩
                          · simp at hbad3
                          · exact ⟨hp2eq.trans hvp2T, hisRecF⟩
                        · rcases evalN_con_inv hp2F with ⟨_, _, _, _, hbad3⟩; simp at hbad3
                      · simp at hbad2
                    · simp at hbad
                  -- Guard 3: ik
                  rcases evalN_matchE_inv hb9 with ⟨_, vg3, rfl, hvg3, hmg3⟩
                  rcases matchN_bool_inv hmg3 with ⟨_, _, ⟨rfl, hab3⟩ | ⟨rfl, hb10⟩⟩
                  · exact False.elim (evalN_abort_val_false hab3)
                  · have hik_ok : ik = Val.con "True" [] →
                        typesL.length = 1 ∧ S.LevelEquiv lvl (Val.con "Zero" []) ∧
                        ∃ ci cn cty co ccidx cct clv cposs cidx,
                          mineL = [Val.con "MkPair" [ci, Val.con "CtorInfo" [cn, cty, co, ccidx, cct, Val.int 0, clv, cposs, cidx]]] := by
                      intro hikT
                      rcases evalN_matchE_inv hvg3 with ⟨_, vk1, _, hvk1, hmk1⟩
                      have hk1eq := evalN_var_eq hvk1 rfl; rw [hikT] at hk1eq; subst hk1eq
                      rcases matchN_bool_inv hmk1 with ⟨_, _, ⟨_, hnot3⟩ | ⟨hbad, _⟩⟩
                      · rcases evalN_global_inv hnot3 with ⟨_, vsn1, dn1, _, hvsn1, hln1, _, hbn1⟩
                        rw [hp.l_not] at hln1; injection hln1 with hdn1; subst hdn1
                        rcases evalListN_1 hvsn1 with ⟨_, vn1, _, rfl, hvn1⟩
                        rcases evalN_not_inv hbn1 with ⟨rfl, _⟩ | ⟨_, hbad2⟩
                        · rcases evalN_matchE_inv hvn1 with ⟨_, vnt1, _, hvnt1, hmnt1⟩
                          rcases matchN_bool_inv hmnt1 with ⟨_, _, ⟨rfl, hnt1T⟩ | ⟨rfl, hnt1F⟩⟩
                          · rcases evalN_prim_inv hvnt1 with ⟨_, vsp1, _, hvsp1, hpp1⟩
                            rcases evalListN_2 hvsp1 with ⟨_, _, a1', a2', _, _, rfl, ha1', ha2'⟩
                            obtain rfl := evalN_var_eq ha1' rfl; obtain rfl := evalN_int_inv ha2'
                            rcases eval_prim_intEq_inv hpp1 with ⟨tx, ty', htx, hty', ⟨_, ht1eq⟩ | ⟨hbad3, _⟩⟩
                            · injection htx with htx'; injection hty' with hty''; subst htx'; subst hty''
                              have hntLen1 : typesL.length = 1 := by omega
                              rcases evalN_matchE_inv hnt1T with ⟨_, vle, _, hvle, hmle⟩
                              rcases matchN_bool_inv hmle with ⟨_, _, ⟨rfl, hleT⟩ | ⟨rfl, hleF⟩⟩
                              · rcases evalN_global_inv hvle with ⟨_, vsle, dle, _, hvsle, hlle, _, hble⟩
                                rw [hp.l_level_equiv] at hlle; injection hlle with hdle; subst hdle
                                rcases evalListN_2 hvsle with ⟨_, _, l1, l2, _, _, rfl, hl1, hl2⟩
                                obtain rfl := evalN_var_eq hl1 rfl
                                rcases evalN_con_inv hl2 with ⟨_, vsz, _, hvsz, rfl⟩; obtain rfl := evalListN_0 hvsz
                                have hprop := S.levelEquivSound (evalN_to_eval hble)
                                rcases evalN_matchE_inv hleT with ⟨_, vmi, _, hvmi, hmmi⟩
                                obtain rfl := evalN_var_eq hvmi rfl
                                cases mineL with
                                | nil =>
                                  rcases matchN_con_inv hmmi with ⟨_, _, _, hv0, _, _⟩ | ⟨_, _, _, hmmi2⟩
                                  · simp [encodeList] at hv0
                                  · rcases matchN_con_inv hmmi2 with ⟨_, _, _, _, _, hmf0⟩ | ⟨_, _, _, hnil4⟩
                                    · rcases evalN_con_inv hmf0 with ⟨_, _, _, _, hbad4⟩; simp at hbad4
                                    · cases hnil4
                                | cons ic more =>
                                  rcases matchN_con_inv hmmi with ⟨_, ma1, _, hvm1, _, hbm1⟩ | ⟨_, _, hneM, _⟩
                                  · injection hvm1 with _ hma1; subst hma1
                                    rcases evalN_matchE_inv hbm1 with ⟨_, vmore, _, hvmore, hmmore⟩
                                    rcases matchN_bool_inv hmmore with ⟨_, _, ⟨rfl, hmoreT⟩ | ⟨rfl, hmoreF⟩⟩
                                    · rcases evalN_prim_inv hvmore with ⟨_, vspm, _, hvspm, hppm⟩
                                      rcases evalListN_2 hvspm with ⟨_, _, m1', m2', _, _, rfl, hm1', hm2'⟩
                                      obtain rfl := evalN_var_eq hm1' rfl
                                      rcases evalN_con_inv hm2' with ⟨_, vsnm, _, hvsnm, rfl⟩; obtain rfl := evalListN_0 hvsnm
                                      have hmoreNil := eval_prim_eq_true hppm
                                      have hmore_eq : more = [] := by
                                        cases more with | nil => rfl | cons _ _ => simp [encodeList] at hmoreNil
                                      subst hmore_eq
                                      rcases evalN_matchE_inv hmoreT with ⟨_, vic, _, hvic, hmic⟩
                                      obtain rfl := evalN_var_eq hvic rfl
                                      rcases matchN_con_inv hmic with ⟨_, pa, _, hvic_eq, hplen, hbp⟩ | ⟨_, _, _, hnil5⟩
                                      · rcases pa with _ | ⟨ci, _ | ⟨c0, _ | _⟩⟩ <;> try (cases hplen)
                                        rcases evalN_matchE_inv hbp with ⟨_, vc0, _, hvc0, hmc0⟩
                                        obtain rfl := evalN_var_eq hvc0 rfl
                                        rcases matchN_con_inv hmc0 with ⟨_, cia, _, hvc0_eq, hcilen, hbci⟩ | ⟨_, _, _, hnil6⟩
                                        · rcases cia with _ | ⟨cn, _ | ⟨cty, _ | ⟨co, _ | ⟨ccidx, _ | ⟨cct, _ | ⟨cnf, _ | ⟨clv, _ | ⟨cposs, _ | ⟨cidx, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hcilen)
                                          rcases evalN_prim_inv hbci with ⟨_, vsnf, _, hvsnf, hpnf⟩
                                          rcases evalListN_2 hvsnf with ⟨_, _, f1', f2', _, _, rfl, hf1', hf2'⟩
                                          obtain rfl := evalN_var_eq hf1' rfl; obtain rfl := evalN_int_inv hf2'
                                          rcases eval_prim_intEq_inv hpnf with ⟨fx, fy, hfx, hfy, ⟨_, hfx0⟩ | ⟨hbad5, _⟩⟩
                                          · injection hfy with hfy'; subst hfy'; subst hfx0; subst hfx
                                            exact ⟨hntLen1, hprop, ci, cn, cty, co, ccidx, cct, clv, cposs, cidx,
                                              by rw [hvic_eq, hvc0_eq]⟩
                                          · simp at hbad5
                                        · cases hnil6
                                      · cases hnil5
                                    · rcases evalN_con_inv hmoreF with ⟨_, _, _, _, hbad4⟩; simp at hbad4
                                  · exact absurd rfl (hneM [ic, encodeList more] rfl)
                              · rcases evalN_con_inv hleF with ⟨_, _, _, _, hbad4⟩; simp at hbad4
                            · simp at hbad3
                          · rcases evalN_con_inv hnt1F with ⟨_, _, _, _, hbad3⟩; simp at hbad3
                        · simp at hbad2
                      · simp at hbad
                    -- Guard 4: large
                    rcases evalN_matchE_inv hb10 with ⟨_, vg4, rfl, hvg4, hmg4⟩
                    rcases matchN_bool_inv hmg4 with ⟨_, _, ⟨rfl, hab4⟩ | ⟨rfl, hb11⟩⟩
                    · exact False.elim (evalN_abort_val_false hab4)
                    · have hlarge_ok : large = Val.con "True" [] →
                          imp = Val.con "False" [] ∧
                          (S.LevelLeq (Val.con "Succ" [Val.con "Zero" []]) lvl ∨
                           (typesL.length = 1 ∧
                            (mineL.length = 0 ∨ (mineL.length = 1 ∧ (eta = Val.con "True" [] ∨ ik = Val.con "True" []))))) := by
                        intro hlargeT
                        rcases evalN_matchE_inv hvg4 with ⟨_, vlg1, _, hvlg1, hmlg1⟩
                        have hlg1eq := evalN_var_eq hvlg1 rfl; rw [hlargeT] at hlg1eq; subst hlg1eq
                        rcases matchN_bool_inv hmlg1 with ⟨_, _, ⟨_, hor1⟩ | ⟨hbad, _⟩⟩
                        · rcases evalN_matchE_inv hor1 with ⟨_, vimp1, _, hvimp1, hmimp1⟩
                          have himp1eq := evalN_var_eq hvimp1 rfl
                          rcases matchN_bool_inv hmimp1 with ⟨_, _, ⟨_, himpT⟩ | ⟨himpF, hnotlq⟩⟩
                          · rcases evalN_con_inv himpT with ⟨_, _, _, _, hbad2⟩; simp at hbad2
                          · refine ⟨himp1eq.trans himpF, ?_⟩
                            rcases evalN_matchE_inv hnotlq with ⟨_, vnlq, _, hvnlq, hmnlq⟩
                            rcases matchN_bool_inv hmnlq with ⟨_, _, ⟨rfl, hnlqT⟩ | ⟨rfl, _⟩⟩
                            · -- `not (and (= ntypes 1) ...)` evaluated to `False`
                              rcases evalN_global_inv hnlqT with ⟨_, vsn1, dn1, _, hvsn1, hln1, _, hbn1⟩
                              rw [hp.l_not] at hln1; injection hln1 with hdn1; subst hdn1
                              rcases evalListN_1 hvsn1 with ⟨_, vand1, _, rfl, hvand1⟩
                              rcases evalN_not_inv hbn1 with ⟨rfl, _⟩ | ⟨_, hbad3⟩
                              · rcases evalN_matchE_inv hvand1 with ⟨_, vnt1, _, hvnt1, hmnt1⟩
                                rcases matchN_bool_inv hmnt1 with ⟨_, _, ⟨rfl, hnt1T⟩ | ⟨rfl, hnt1F⟩⟩
                                · rcases evalN_prim_inv hvnt1 with ⟨_, vsp1, _, hvsp1, hpp1⟩
                                  rcases evalListN_2 hvsp1 with ⟨_, _, a1', a2', _, _, rfl, ha1', ha2'⟩
                                  obtain rfl := evalN_var_eq ha1' rfl; obtain rfl := evalN_int_inv ha2'
                                  rcases eval_prim_intEq_inv hpp1 with ⟨tx, ty', htx, hty', ⟨_, ht1eq⟩ | ⟨hbad4, _⟩⟩
                                  · injection htx with htx'; injection hty' with hty''; subst htx'; subst hty''
                                    have hntLen1 : typesL.length = 1 := by omega
                                    refine Or.inr ⟨hntLen1, ?_⟩
                                    rcases evalN_matchE_inv hnt1T with ⟨_, vm0, _, hvm0, hmm0⟩
                                    rcases matchN_bool_inv hmm0 with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, hm0F⟩⟩
                                    · rcases evalN_prim_inv hvm0 with ⟨_, vsp2, _, hvsp2, hpp2⟩
                                      rcases evalListN_2 hvsp2 with ⟨_, _, b1', b2', _, _, rfl, hb1', hb2'⟩
                                      obtain rfl := evalN_var_eq hb1' rfl; obtain rfl := evalN_int_inv hb2'
                                      rcases eval_prim_intEq_inv hpp2 with ⟨mx, my, hmx, hmy, ⟨_, hm0eq⟩ | ⟨hbad5, _⟩⟩
                                      · injection hmx with hmx'; injection hmy with hmy'; subst hmx'; subst hmy'
                                        exact Or.inl (by omega)
                                      · simp at hbad5
                                    · rcases evalN_matchE_inv hm0F with ⟨_, vm1', _, hvm1', hmm1'⟩
                                      rcases matchN_bool_inv hmm1' with ⟨_, _, ⟨rfl, hm1T⟩ | ⟨rfl, hm1F⟩⟩
                                      · rcases evalN_prim_inv hvm1' with ⟨_, vsp3, _, hvsp3, hpp3⟩
                                        rcases evalListN_2 hvsp3 with ⟨_, _, c1', c2', _, _, rfl, hc1', hc2'⟩
                                        obtain rfl := evalN_var_eq hc1' rfl; obtain rfl := evalN_int_inv hc2'
                                        rcases eval_prim_intEq_inv hpp3 with ⟨mx, my, hmx, hmy, ⟨_, hm1eq⟩ | ⟨hbad5, _⟩⟩
                                        · injection hmx with hmx'; injection hmy with hmy'; subst hmx'; subst hmy'
                                          refine Or.inr ⟨by omega, ?_⟩
                                          rcases evalN_matchE_inv hm1T with ⟨_, veta2, _, hveta2, hmeta2⟩
                                          have heta2eq := evalN_var_eq hveta2 rfl
                                          rcases matchN_bool_inv hmeta2 with ⟨_, _, ⟨heta2T, _⟩ | ⟨_, hik2⟩⟩
                                          · exact Or.inl (heta2eq.trans heta2T)
                                          · exact Or.inr (evalN_var_eq hik2 rfl)
                                        · simp at hbad5
                                      · rcases evalN_con_inv hm1F with ⟨_, _, _, _, hbad5⟩; simp at hbad5
                                  · simp at hbad4
                                · rcases evalN_con_inv hnt1F with ⟨_, _, _, _, hbad4⟩; simp at hbad4
                              · simp at hbad3
                            · -- `not (level<= (Succ Zero) lvl)` evaluated to `False`
                              rcases evalN_global_inv hvnlq with ⟨_, vsn1, dn1, _, hvsn1, hln1, _, hbn1⟩
                              rw [hp.l_not] at hln1; injection hln1 with hdn1; subst hdn1
                              rcases evalListN_1 hvsn1 with ⟨_, vlq1, _, rfl, hvlq1⟩
                              rcases evalN_not_inv hbn1 with ⟨rfl, _⟩ | ⟨_, hbad3⟩
                              · rcases evalN_global_inv hvlq1 with ⟨_, vslq, dlq, _, hvslq, hllq, _, hblq⟩
                                rw [hp.l_level_lt_eq] at hllq; injection hllq with hdlq; subst hdlq
                                rcases evalListN_2 hvslq with ⟨_, _, lq1, lq2, _, _, rfl, hlq1, hlq2⟩
                                obtain rfl := evalN_var_eq hlq2 rfl
                                rcases evalN_con_inv hlq1 with ⟨_, vss, _, hvss, rfl⟩
                                rcases evalListN_1 hvss with ⟨_, vz, _, rfl, hvz⟩
                                rcases evalN_con_inv hvz with ⟨_, vsz, _, hvsz, rfl⟩; obtain rfl := evalListN_0 hvsz
                                exact Or.inl (S.levelLeqSound (evalN_to_eval hblq))
                              · simp at hbad3
                        · simp at hbad
                      -- Recursive call `validate-flags32 blk is-rec rest (+ j 1)`
                      rcases evalN_global_inv hb11 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                      rw [hp.l_validate_flags32] at hlg; injection hlg with hdg; subst hdg
                      rcases evalListN_4 hvsg with ⟨_, _, _, _, g1, g2, g3, g4, _, _, _, _, rfl, hg1, hg2, hg3, hg4⟩
                      obtain rfl := evalN_var_eq hg1 rfl; obtain rfl := evalN_var_eq hg2 rfl
                      obtain rfl := evalN_var_eq hg3 rfl
                      rcases evalN_prim_inv hg4 with ⟨_, vsa, _, hvsa, hpa⟩
                      rcases evalListN_2 hvsa with ⟨_, _, a1', a2', _, _, rfl, ha1', ha2'⟩
                      obtain rfl := evalN_var_eq ha1' rfl; obtain rfl := evalN_int_inv ha2'
                      rcases eval_prim_add_inv hpa with ⟨jx, jy, hjx, hjy, rfl⟩
                      injection hjx with hjx'; injection hjy with hjy'; subst hjx'; subst hjy'
                      have hrest := ih mg (by omega) (by omega) hbg
                      exact ValidateFlags32Ok.cons j hj tn tty tele nidx cs imp ik proj eta large rest mineL
                        htype_j hmineL hproj_ok heta_ok hik_ok hlarge_ok hrest
            · cases hnil3
          · cases hnil2
        · exact absurd rfl (hneB [us, np, names, pctx, lvl, encodeList typesL, encodeList ctorsL] rfl)
      · cases hnil

/-- Declarative postcondition of `check-block` (O-IND-5, combining O-IND-1 through O-IND-4 and I-EXPORT).
    All operational sub-checks (`check-types`, `check-ctors`/`check-ctors-for`, `with-ctors`,
    `block-rec?`, `block-reflexive?`/`validate-flags32`, `large-elim?`, `k-like?`, `elim-name`,
    `generate-recursors-for`, `compare-claims`) are discharged to their declarative mathematical
    postconditions (covering both format 3.1.0 and format 3.2.0 feature flags). -/
def CheckBlockOk (p : Prog) (S : IndSem p) (E us : Val) (np : Int) (types claims nest env' : Val) : Prop :=
  ∃ (names pctx lvl env1 isRec isRefl axioms large k elim recUs env3 : Val)
    (t0 sp info0 : Val) (rest infRest ctorInfos gensL : List Val),
    let blk0 := Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList (info0 :: infRest), Val.con "Nil" []]
    let blk  := Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList (info0 :: infRest), encodeList ctorInfos]
    -- O-IND-1 (I-TYPE, I-MUTUAL): every type checked with shared params and universe level
    types = encodeList (t0 :: rest) ∧
    TypeCheckedOk p S E us (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) np (Val.con "None" []) t0 sp lvl info0 ∧
    infRest.length = rest.length ∧
    (∀ t ∈ rest, ∃ sp2 l2 info,
      info ∈ infRest ∧
      TypeCheckedOk p S E us (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) np (Val.con "Some" [sp]) t sp2 l2 info ∧
      S.LevelEquiv l2 lvl) ∧
    -- O-IND-2 (I-CTOR, I-UNIV, I-POS, I-RESULT): every constructor checked for typing, universe, positivity, result
    (∀ t ∈ info0 :: infRest, ∃ tn ty tele nidx csL,
      t = Val.con "TypeInfo" [tn, ty, tele, nidx, encodeList csL] ∧
      ∀ c ∈ csL, ∃ (owner ci : Int) (info : Val),
        info ∈ ctorInfos ∧ CtorCheckedOk p S env1 blk0 owner tn (Val.int ci) c info) ∧
    -- O-IND-3 (derived flags: recursiveness, plus format 3.1.0 reflexive/large-elim/k-like OR format 3.2.0 validated IndFlags)
    (isRec = Val.con "True" [] →
      ∃ c ∈ ctorInfos, ∃ n ty o ci ct nf lv poss idx x,
        c = Val.con "CtorInfo" [n, ty, o, ci, ct, nf, lv, poss, idx] ∧
        MemKC x poss ∧ x ≠ Val.con "NotRec" []) ∧
    (((isRefl = Val.con "True" [] →
        ∃ c ∈ ctorInfos, ∃ (n ty o ci ct nf lv poss idx : Val) (nys : Int) (j : Val),
          c = Val.con "CtorInfo" [n, ty, o, ci, ct, nf, lv, poss, idx] ∧
          MemKC (Val.con "Rec" [Val.int nys, j]) poss ∧ nys ≠ 0) ∧
      (large = Val.con "True" [] →
        S.LevelLeq (Val.con "Succ" [Val.con "Zero" []]) lvl ∨
        ((info0 :: infRest).length = 1 ∧ (ctorInfos = [] ∨ ∃ c, ctorInfos = [c] ∧
          ∀ n ty o ci ct nf lvlsL poss idxL,
            c = Val.con "CtorInfo" [n, ty, o, ci, ct, nf, encodeList lvlsL, poss, encodeList idxL] →
            FieldsElimOk S c np))) ∧
      (k = Val.con "True" [] →
        S.LevelEquiv lvl (Val.con "Zero" []) ∧ (info0 :: infRest).length = 1 ∧
        ∃ n ty o ci ct lv poss idx,
          ctorInfos = [Val.con "CtorInfo" [n, ty, o, ci, ct, Val.int 0, lv, poss, idx]])) ∨
     (∃ imp0 ik0 proj0 eta0 restFls,
        isRefl = Val.con "Cons" [Val.con "IndFlags" [imp0, ik0, proj0, eta0, large], restFls] ∧
        k = ik0 ∧
        (imp0 = Val.con "True" [] → S.LevelEquiv lvl (Val.con "Zero" [])) ∧
        ValidateFlags32Ok S (info0 :: infRest) ctorInfos lvl isRec isRefl 0)) ∧
    -- O-IND-4 (I-REC): fresh elimination universe, generated recursor shape, and self-check
    (∀ usL, us = encodeList usL →
      (large = Val.con "True" [] ∧ ∃ u, elim = Val.con "Some" [u] ∧ u ∉ usL) ∨
      (large = Val.con "False" [] ∧ elim = Val.con "None" [])) ∧
    ((∃ u, elim = Val.con "Some" [u] ∧ recUs = Val.con "Cons" [u, us]) ∨
     (elim = Val.con "None" [] ∧ recUs = us)) ∧
    GenRecsShape (Val.int np) (Val.int (info0 :: infRest).length) (Val.int ctorInfos.length)
      recUs k axioms (encodeList (info0 :: infRest)) (encodeList gensL) ∧
    SelfCheckOk p S env3 (encodeList gensL) ∧
    -- O-IND-5 (ENC-5 + I-EXPORT / O-NEST-1): valid environment and verified claims
    S.EnvOk env3 ∧
    ((nest = Val.con "None" [] ∧ env' = env3 ∧
      CompareClaimsOk S env3 us (Val.int np) names (info0 :: infRest) ctorInfos gensL isRec isRefl (Val.int 0) claims) ∨
     (∃ tr, nest = Val.con "Some" [tr] ∧
      S.FinishNested E tr blk (encodeList gensL) isRec isRefl k claims (Val.con "Ok" [env'])))

private theorem eval_check_block_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E us : Val} {np : Int} {types claims nest env' : Val}
    (hok : S.EnvOk E)
    (hnames : ∀ tsL, types = encodeList tsL → BlockNamesOk S tsL)
    (h : Eval p [("env", E), ("us", us), ("p", Val.int np), ("types", types),
                 ("claims", claims), ("nest", nest)]
      fn_check_block.body (Result.val (Val.con "Ok" [env']))) :
    CheckBlockOk p S E us np types claims nest env' := by
  rcases eval_letE_inv h with ⟨names, _, hb0a⟩
  rcases eval_letE_inv hb0a with ⟨origCount, _, hb0b⟩
  rcases eval_letE_inv hb0b with ⟨fopt, _, hb1⟩
  rcases eval_letE_inv hb1 with ⟨blk0, hblk0, hb2a⟩
  rcases eval_global_inv hblk0 with ⟨vsct, dct, hvsct, hlct, _, hbct⟩
  rw [hp.l_check_types] at hlct; injection hlct with hdct; subst hdct
  rcases evalList_5 hvsct with ⟨t1, t2, t3, t4, t5, rfl, ht1, ht2, ht3, ht4, ht5⟩
  obtain rfl := eval_var_eq ht2 rfl; obtain rfl := eval_var_eq ht3 rfl
  obtain rfl := eval_var_eq ht4 rfl; obtain rfl := eval_var_eq ht5 rfl
  rcases eval_con_inv ht1 with ⟨vss0, hvss0, rfl⟩
  rcases evalList_3 hvss0 with ⟨s1, s2, s3, rfl, hs1, hs2, hs3⟩
  obtain rfl := eval_var_eq hs1 rfl; obtain rfl := eval_var_eq hs2 rfl
  rcases eval_global_inv hs3 with ⟨vsec, dec, hvsec, hlec, _, hbec⟩
  rw [hp.l_empty_context] at hlec; injection hlec with hdec; subst hdec
  obtain rfl := evalList_0 hvsec; have hec := eval_empty_context_inv hbec; subst hec
  rcases eval_check_types_is_list hp hbct with ⟨tsL0, rfl⟩
  have hblk_names : BlockNamesOk S tsL0 := hnames tsL0 rfl
  rcases O_IND_1_check_types_sound hp hbct with
    ⟨t0, rest, sp, pctx, lvl, info0, infRest, rfl, rfl, _, htc0, hlenRest, htcRest, htcBack⟩
  have htypeInfos_names : TypeInfosNamesOk S (encodeList (info0 :: infRest)) := by
    refine ⟨info0 :: infRest, rfl, fun t ht tn ty tele nidx cs hteq => ?_⟩
    cases ht with
    | head =>
      rcases htc0 with ⟨name, ty0, ctors0, _, _, _, _, _, _, ht0, _, _, _, _, _, hinfo0⟩
      rw [hteq] at hinfo0; injection hinfo0 with _ ha; injection ha with htn _; subst htn
      exact (hblk_names _ List.mem_cons_self tn ty0 ctors0 ht0).1
    | tail _ hti =>
      rcases htcBack t hti with ⟨origT, horigT, _, _, htc'⟩
      rcases htc' with ⟨name, ty0, ctors0, _, _, _, _, _, _, ht0, _, _, _, _, _, hinfo0⟩
      rw [hteq] at hinfo0; injection hinfo0 with _ ha; injection ha with htn _; subst htn
      exact (hblk_names origT (List.mem_cons_of_mem _ horigT) tn ty0 ctors0 ht0).1
  -- `imp-ok`: splits `fopt` into `(None)` (3.1.0) vs `(Some fls)` (3.2.0) and validates `isImpredicative → lvl == 0`
  rcases eval_letE_inv hb2a with ⟨_, himpok, hb2⟩
  have hfopt : fopt = Val.con "None" [] ∨
      ∃ fls imp0 ik0 proj0 eta0 large0 restFls,
        fopt = Val.con "Some" [fls] ∧
        fls = Val.con "Cons" [Val.con "IndFlags" [imp0, ik0, proj0, eta0, large0], restFls] ∧
        (imp0 = Val.con "True" [] → S.LevelEquiv lvl (Val.con "Zero" [])) := by
    rcases eval_matchE_inv himpok with ⟨vf, hvf, hmf⟩
    obtain rfl := eval_var_eq hvf rfl
    rcases match_con_inv hmf with ⟨a0, rfl, hl0, _⟩ | ⟨_, hmf2⟩
    · rcases a0 with _ | _
      · exact Or.inl rfl
      · cases hl0
    · rcases match_con_inv hmf2 with ⟨a1, rfl, hl1, hbimp⟩ | ⟨_, hnil⟩
      · rcases a1 with _ | ⟨fls, _ | _⟩ <;> try (cases hl1)
        rcases eval_matchE_inv hbimp with ⟨vand, hvand, hmand⟩
        rcases match_bool_inv hmand with ⟨rfl, hab⟩ | ⟨rfl, _⟩
        · exact False.elim (eval_abort_val_false hab)
        · rcases eval_matchE_inv hvand with ⟨vimp, hvimp, hmimp⟩
          rcases eval_global_inv hvimp with ⟨vsi, di, hvsi, hli, _, hbi⟩
          rw [hp.l_block_impredicative32_p] at hli; injection hli with hdi; subst hdi
          rcases evalList_1 hvsi with ⟨vf1, rfl, hvf1⟩; obtain rfl := eval_var_eq hvf1 rfl
          rcases eval_block_impredicative32_inv hbi with ⟨imp0, ik0, proj0, eta0, large0, restFls, hfls_eq, himp_eq⟩
          rw [himp_eq] at hmimp
          refine Or.inr ⟨fls, imp0, ik0, proj0, eta0, large0, restFls, rfl, hfls_eq, fun himpT => ?_⟩
          rcases match_bool_inv hmimp with ⟨_, hnot⟩ | ⟨himpF, _⟩
          · rcases eval_global_inv hnot with ⟨vsn, dn, hvsn, hln, _, hbn⟩
            rw [hp.l_not] at hln; injection hln with hdn; subst hdn
            rcases evalList_1 hvsn with ⟨vle, rfl, hvle⟩
            rcases eval_not_inv hbn with ⟨rfl, _⟩ | ⟨_, hbad⟩
            · rcases eval_global_inv hvle with ⟨vsle, dle, hvsle, hlle, _, hble⟩
              rw [hp.l_level_equiv] at hlle; injection hlle with hdle; subst hdle
              rcases evalList_2 hvsle with ⟨l1, l2, rfl, hl1', hl2'⟩
              rcases eval_global_inv hl1' with ⟨vsbl, dbl, hvsbl, hlbl, _, hbbl⟩
              rw [hp.l_block_level] at hlbl; injection hlbl with hdbl; subst hdbl
              rcases evalList_1 hvsbl with ⟨vb1, rfl, hvb1⟩; obtain rfl := eval_var_eq hvb1 rfl
              have hbl_eq := eval_block_level_inv hbbl; subst hbl_eq
              rcases eval_con_inv hl2' with ⟨vsz, hvsz, rfl⟩; obtain rfl := evalList_0 hvsz
              exact S.levelEquivSound hble
            · simp at hbad
          · rw [himpT] at himpF; simp at himpF
      · cases hnil
  rcases eval_letE_inv hb2 with ⟨env1, _, hb3⟩
  rcases eval_letE_inv hb3 with ⟨blk, hblk, hb4⟩
  rcases eval_global_inv hblk with ⟨vswc, dwc, hvswc, hlwc, _, hbwc⟩
  rw [hp.l_with_ctors] at hlwc; injection hlwc with hdwc; subst hdwc
  rcases evalList_2 hvswc with ⟨w1, ctors, rfl, hw1, hctors⟩
  obtain rfl := eval_var_eq hw1 rfl
  have hctors_res :
      ∃ ctorInfos, ctors = encodeList ctorInfos ∧
        (∀ t ∈ info0 :: infRest, ∃ tn ty tele nidx csL,
          t = Val.con "TypeInfo" [tn, ty, tele, nidx, encodeList csL] ∧
          ∀ c ∈ csL, ∃ (owner ci : Int) (info : Val),
            info ∈ ctorInfos ∧ CtorCheckedOk p S env1
              (Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList (info0 :: infRest), Val.con "Nil" []])
              owner tn (Val.int ci) c info) ∧
        (∀ info ∈ ctorInfos, ∃ t ∈ info0 :: infRest, ∃ tn ty tele nidx csL c,
          t = Val.con "TypeInfo" [tn, ty, tele, nidx, encodeList csL] ∧ c ∈ csL ∧
          ∃ (owner ci : Int), CtorCheckedOk p S env1
            (Val.con "Block" [us, Val.int np, names, pctx, lvl, encodeList (info0 :: infRest), Val.con "Nil" []])
            owner tn (Val.int ci) c info) := by
    rcases eval_matchE_inv hctors with ⟨vf, hvf, hmf⟩
    obtain rfl := eval_var_eq hvf rfl
    rcases hfopt with hf_none | ⟨fls, imp0, ik0, proj0, eta0, large0, restFls, hf_some, hfls_eq, himp0⟩
    · rcases match_con_inv hmf with ⟨a0, _, hl0, hbn⟩ | ⟨hne, _⟩
      · rcases a0 with _ | _ <;> try (cases hl0)
        rcases eval_global_inv hbn with ⟨vscc, dcc, hvscc, hlcc, _, hbcc⟩
        rw [hp.l_check_ctors] at hlcc; injection hlcc with hdcc; subst hdcc
        rcases evalList_2 hvscc with ⟨c1, c2, rfl, hc1, hc2⟩
        obtain rfl := eval_var_eq hc1 rfl; obtain rfl := eval_var_eq hc2 rfl
        exact O_IND_2_check_ctors_sound hp hbcc
      · exact absurd rfl (hne [] hf_none)
    · rcases match_con_inv hmf with ⟨_, hbad, _, _⟩ | ⟨_, hmf2⟩
      · rw [hf_some] at hbad; simp at hbad
      · rcases match_con_inv hmf2 with ⟨a1, hv1, _, hbs⟩ | ⟨hne, _⟩
        · rw [hf_some] at hv1; injection hv1 with _ ha1; subst ha1
          rcases eval_global_inv hbs with ⟨vscc, dcc, hvscc, hlcc, _, hbcc⟩
          rw [hp.l_check_ctors_for] at hlcc; injection hlcc with hdcc; subst hdcc
          rcases evalList_3 hvscc with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
          obtain rfl := eval_var_eq hc1 rfl; obtain rfl := eval_var_eq hc2 rfl
          rcases eval_global_inv hc3 with ⟨vsi, di, hvsi, hli, _, hbi⟩
          rw [hp.l_block_impredicative32_p] at hli; injection hli with hdi; subst hdi
          rcases evalList_1 hvsi with ⟨vf1, rfl, hvf1⟩; obtain rfl := eval_var_eq hvf1 rfl
          rcases eval_block_impredicative32_inv hbi with ⟨imp', _, _, _, _, _, hfls2, rfl⟩
          rw [hfls_eq] at hfls2
          injection hfls2 with _ hca; injection hca with hif _
          injection hif with _ hfa; injection hfa with himp_eq _; subst himp_eq
          exact eval_check_ctors_for_sound hp himp0 hbcc
        · exact absurd rfl (hne [fls] hf_some)
  rcases hctors_res with ⟨ctorInfos, rfl, hctors_ok, hctors_back⟩
  have hblk_eq := eval_with_ctors_inv hbwc; subst hblk_eq
  have hctorInfos_names : CtorInfosNamesOk S (encodeList ctorInfos) := by
    refine ⟨ctorInfos, rfl, fun c hc cn ty o ci ct nf lv po idx hceq => ?_⟩
    rcases hctors_back c hc with ⟨t', ht', tn', ty', tele', nidx', csL', cc, hteq', hcc, ow, cidx, hcok⟩
    rcases hcok with ⟨_, _, _, _, _, _, _, cname, cty, _, _, _, _, _, _, _, _, _, _, hcc_eq, _, _, _, _, _, _, hci_eq⟩
    rw [hceq] at hci_eq; injection hci_eq with _ ha; injection ha with hcn _; subst hcn
    cases ht' with
    | head =>
      rcases htc0 with ⟨name, ty0, ctors0, _, _, _, _, _, _, ht0, _, _, _, _, _, hinfo0⟩
      rw [hteq'] at hinfo0; injection hinfo0 with _ ha1; injection ha1 with _ ha2; injection ha2 with _ ha3
      injection ha3 with _ ha4; injection ha4 with _ ha5; injection ha5 with hcs0 _; subst hcs0
      exact (hblk_names _ List.mem_cons_self name ty0 (encodeList csL') ht0).2 csL' rfl cc hcc cn cty hcc_eq
    | tail _ hti =>
      rcases htcBack t' hti with ⟨origT, horigT, _, _, htc'⟩
      rcases htc' with ⟨name, ty0, ctors0, _, _, _, _, _, _, ht0, _, _, _, _, _, hinfo0⟩
      rw [hteq'] at hinfo0; injection hinfo0 with _ ha1; injection ha1 with _ ha2; injection ha2 with _ ha3
      injection ha3 with _ ha4; injection ha4 with _ ha5; injection ha5 with hcs0 _; subst hcs0
      exact (hblk_names origT (List.mem_cons_of_mem _ horigT) name ty0 (encodeList csL') ht0).2 csL' rfl cc hcc cn cty hcc_eq
  rcases eval_letE_inv hb4 with ⟨isRec, hisRec, hb4b⟩
  rcases eval_global_inv hisRec with ⟨vsr, dr, hvsr, hlr, _, hbr⟩
  rw [hp.l_block_rec_p] at hlr; injection hlr with hdr; subst hdr
  rcases evalList_1 hvsr with ⟨r1, rfl, hr1⟩; obtain rfl := eval_var_eq hr1 rfl
  rcases eval_letE_inv hb4b with ⟨_, hflagsOk, hb5⟩
  rcases eval_letE_inv hb5 with ⟨isRefl, hisRefl, hb6⟩
  rcases eval_letE_inv hb6 with ⟨axioms, _, hb7⟩
  rcases eval_letE_inv hb7 with ⟨env2, henv2, hb8⟩
  -- `env2 = stage-ctors (stage-types env blk is-rec refl-or-flags axioms) blk axioms` preserves `S.EnvOk`
  have hok2 : S.EnvOk env2 := by
    rcases eval_global_inv henv2 with ⟨vsc, dc, hvsc, hlc, _, hbc⟩
    rw [hp.l_stage_ctors] at hlc; injection hlc with hdc; subst hdc
    rcases evalList_3 hvsc with ⟨st1, st2, st3, rfl, hst1, hst2, _⟩
    obtain rfl := eval_var_eq hst2 rfl
    rcases eval_global_inv hst1 with ⟨vst, dt, hvst, hlt, _, hbt⟩
    rw [hp.l_stage_types] at hlt; injection hlt with hdt; subst hdt
    rcases evalList_5 hvst with ⟨e1, e2, _, _, _, rfl, he1, he2, _, _, _⟩
    obtain rfl := eval_var_eq he1 rfl; obtain rfl := eval_var_eq he2 rfl
    exact (O_IND_5_stage_sound hp).2.1 ((O_IND_5_stage_sound hp).1 hok htypeInfos_names hbt) hctorInfos_names hbc
  rcases eval_letE_inv hb8 with ⟨large, hlarge, hb9⟩
  rcases eval_letE_inv hb9 with ⟨k, hk, hb10a⟩
  rcases eval_letE_inv hb10a with ⟨withRules, _, hb10⟩
  rcases eval_letE_inv hb10 with ⟨elim, helim, hb11⟩
  rcases eval_global_inv helim with ⟨vsel, del, hvsel, hlel, _, hbel⟩
  rw [hp.l_elim_name] at hlel; injection hlel with hdel; subst hdel
  rcases evalList_3 hvsel with ⟨el1, el2, el3, rfl, hel1, hel2, hel3⟩
  obtain rfl := eval_var_eq hel1 rfl; obtain rfl := eval_var_eq hel2 rfl; obtain rfl := eval_var_eq hel3 rfl
  rcases eval_letE_inv hb11 with ⟨gens, hgens, hb12⟩
  rcases eval_global_inv hgens with ⟨vsgr, dgr, hvsgr, hlgr, _, hbgr⟩
  rw [hp.l_generate_recursors_for] at hlgr; injection hlgr with hdgr; subst hdgr
  rcases evalList_6 hvsgr with ⟨g1, g2, g3, g4, g5, g6, rfl, hg1, hg2, hg3, hg4, hg5, hg6⟩
  obtain rfl := eval_var_eq hg1 rfl; obtain rfl := eval_var_eq hg2 rfl
  obtain rfl := eval_var_eq hg3 rfl; obtain rfl := eval_var_eq hg4 rfl
  obtain rfl := eval_var_eq hg5 rfl; obtain rfl := eval_var_eq hg6 rfl
  rcases eval_generate_recursors_for_sound hp hbgr with ⟨recUs, hrecUs, hgens_shape⟩
  rcases genRecsShape_is_list hgens_shape with ⟨gensL, rfl⟩
  have hgens_names : GensNamesOk S (encodeList gensL) := genRecsShape_names_ok hgens_shape htypeInfos_names
  rcases eval_letE_inv hb12 with ⟨env3, henv3, hb13⟩
  have hok3 : S.EnvOk env3 := by
    rcases eval_global_inv henv3 with ⟨vsr3, dr3, hvsr3, hlr3, _, hbr3⟩
    rw [hp.l_stage_recs] at hlr3; injection hlr3 with hdr3; subst hdr3
    rcases evalList_2 hvsr3 with ⟨sr1, sr2, rfl, hsr1, hsr2⟩
    obtain rfl := eval_var_eq hsr1 rfl; obtain rfl := eval_var_eq hsr2 rfl
    exact (O_IND_5_stage_sound hp).2.2 hok2 hgens_names hbr3
  rcases eval_letE_inv hb13 with ⟨sane, hsane, hb14⟩
  have hsc_ok : SelfCheckOk p S env3 (encodeList gensL) := by
    rcases eval_global_inv hsane with ⟨vssc, dsc, hvssc, hlsc, _, hbsc⟩
    rw [hp.l_self_check] at hlsc; injection hlsc with hdsc; subst hdsc
    rcases evalList_2 hvssc with ⟨sc1, sc2, rfl, hsc1, hsc2⟩
    obtain rfl := eval_var_eq hsc1 rfl; obtain rfl := eval_var_eq hsc2 rfl
    -- `self-check` only returns `(True)` (otherwise aborts)
    have hsane_true : sane = Val.con "True" [] := by
      have aux : ∀ n0 {E' g' v' : Val}, EvalN p n0 [("env3", E'), ("gens", g')] fn_self_check.body (Result.val v') → v' = Val.con "True" [] := by
        intro n0; induction n0 using Nat.strongRecOn with
        | ind n0 ih0 =>
          intro E' g' v' h0
          rcases evalN_matchE_inv h0 with ⟨_, vg0, rfl, hvg0, hm0⟩
          obtain rfl := evalN_var_eq hvg0 rfl
          rcases matchN_con_inv hm0 with ⟨_, a0, rfl, rfl, hl0, hb0⟩ | ⟨_, rfl, _, hm0'⟩
          · rcases a0 with _ | _
            · rcases evalN_con_inv hb0 with ⟨_, vsc0, _, hvsc0, rfl⟩; obtain rfl := evalListN_0 hvsc0; rfl
            · cases hl0
          · rcases matchN_con_inv hm0' with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil⟩
            · rcases a1 with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try (cases hl1)
              rcases evalN_matchE_inv hb1 with ⟨_, _, rfl, _, hm1⟩
              rcases matchN_con_inv hm1 with ⟨_, ga, rfl, rfl, hgl, hb2⟩ | ⟨_, _, _, hnil2⟩
              · rcases ga with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try (cases hgl)
                rcases evalN_letE_inv hb2 with ⟨_, _, rfl, _, hb3⟩
                rcases evalN_matchE_inv hb3 with ⟨_, _, rfl, _, hm3⟩
                rcases matchN_con_inv hm3 with ⟨_, sa, rfl, rfl, hsl, hb4⟩ | ⟨_, _, _, hmdef⟩
                · rcases sa with _ | ⟨_, _ | _⟩ <;> try (cases hsl)
                  rcases evalN_matchE_inv hb4 with ⟨_, _, rfl, _, hm4⟩
                  rcases matchN_con_inv hm4 with ⟨_, ka, rfl, rfl, hkl, hb5⟩ | ⟨_, _, _, hnil3⟩
                  · rcases ka with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hkl)
                    rcases evalN_matchE_inv hb5 with ⟨_, _, rfl, _, hm5⟩
                    rcases matchN_bool_inv hm5 with ⟨_, _, ⟨rfl, hT⟩ | ⟨rfl, hab⟩⟩
                    · rcases evalN_global_inv hT with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                      rw [hp.l_self_check] at hlg; injection hlg with hdg; subst hdg
                      rcases evalListN_2 hvsg with ⟨_, _, _, _, _, _, rfl, _, _⟩
                      exact ih0 mg (by omega) hbg
                    · exact False.elim (evalN_abort_val_false hab)
                  · cases hnil3
                · rcases matchN_default_inv hmdef with ⟨_, _, hab⟩; exact False.elim (evalN_abort_val_false hab)
              · cases hnil2
            · cases hnil
      rcases eval_to_evalN hbsc with ⟨n0, hn0⟩
      exact aux n0 hn0
    subst hsane_true
    exact (O_IND_4_generate_recursors_sound hp).2 hbsc
  -- Apply O-IND-3..4 soundness theorems to eliminate remaining operational Eval conjuncts
  have hrec_ok : isRec = Val.con "True" [] →
      ∃ c ∈ ctorInfos, ∃ n ty o ci ct nf lv poss idx x,
        c = Val.con "CtorInfo" [n, ty, o, ci, ct, nf, lv, poss, idx] ∧
        MemKC x poss ∧ x ≠ Val.con "NotRec" [] := fun hT => by
    subst hT; exact (O_IND_3_block_flags_sound hp).1 hbr
  have hflags_ok :
      ((isRefl = Val.con "True" [] →
          ∃ c ∈ ctorInfos, ∃ (n ty o ci ct nf lv poss idx : Val) (nys : Int) (j : Val),
            c = Val.con "CtorInfo" [n, ty, o, ci, ct, nf, lv, poss, idx] ∧
            MemKC (Val.con "Rec" [Val.int nys, j]) poss ∧ nys ≠ 0) ∧
        (large = Val.con "True" [] →
          S.LevelLeq (Val.con "Succ" [Val.con "Zero" []]) lvl ∨
          ((info0 :: infRest).length = 1 ∧ (ctorInfos = [] ∨ ∃ c, ctorInfos = [c] ∧
            ∀ n ty o ci ct nf lvlsL poss idxL,
              c = Val.con "CtorInfo" [n, ty, o, ci, ct, nf, encodeList lvlsL, poss, encodeList idxL] →
              FieldsElimOk S c np))) ∧
        (k = Val.con "True" [] →
          S.LevelEquiv lvl (Val.con "Zero" []) ∧ (info0 :: infRest).length = 1 ∧
          ∃ n ty o ci ct lv poss idx,
            ctorInfos = [Val.con "CtorInfo" [n, ty, o, ci, ct, Val.int 0, lv, poss, idx]])) ∨
      (∃ imp0 ik0 proj0 eta0 restFls,
        isRefl = Val.con "Cons" [Val.con "IndFlags" [imp0, ik0, proj0, eta0, large], restFls] ∧
        k = ik0 ∧
        (imp0 = Val.con "True" [] → S.LevelEquiv lvl (Val.con "Zero" [])) ∧
        ValidateFlags32Ok S (info0 :: infRest) ctorInfos lvl isRec isRefl 0) := by
    rcases hfopt with hf_none | ⟨fls, imp0, ik0, proj0, eta0, large0, restFls, hf_some, hfls_eq, himp0⟩
    · left
      refine ⟨?_, ?_, ?_⟩
      · intro hT
        rcases eval_matchE_inv hisRefl with ⟨vf, hvf, hmf⟩; obtain rfl := eval_var_eq hvf rfl
        rcases match_con_inv hmf with ⟨a0, _, hl0, hbn⟩ | ⟨hne, _⟩
        · rcases a0 with _ | _ <;> try (cases hl0)
          rcases eval_global_inv hbn with ⟨vsrf, drf, hvsrf, hlrf, _, hbrf⟩
          rw [hp.l_block_reflexive_p] at hlrf; injection hlrf with hdrf; subst hdrf
          rcases evalList_1 hvsrf with ⟨rf1, rfl, hrf1⟩; obtain rfl := eval_var_eq hrf1 rfl
          subst hT; exact (O_IND_3_block_flags_sound hp).2 hbrf
        · exact absurd rfl (hne [] hf_none)
      · intro hT
        rcases eval_matchE_inv hlarge with ⟨vf, hvf, hmf⟩; obtain rfl := eval_var_eq hvf rfl
        rcases match_con_inv hmf with ⟨a0, _, hl0, hbn⟩ | ⟨hne, _⟩
        · rcases a0 with _ | _ <;> try (cases hl0)
          rcases eval_global_inv hbn with ⟨vslg, dlg, hvslg, hllg, _, hblg⟩
          rw [hp.l_large_elim_p] at hllg; injection hllg with hdlg; subst hdlg
          rcases evalList_1 hvslg with ⟨lg1, rfl, hlg1⟩; obtain rfl := eval_var_eq hlg1 rfl
          subst hT; exact O_IND_3_large_elim_sound hp hblg
        · exact absurd rfl (hne [] hf_none)
      · intro hT
        rcases eval_matchE_inv hk with ⟨vf, hvf, hmf⟩; obtain rfl := eval_var_eq hvf rfl
        rcases match_con_inv hmf with ⟨a0, _, hl0, hbn⟩ | ⟨hne, _⟩
        · rcases a0 with _ | _ <;> try (cases hl0)
          rcases eval_global_inv hbn with ⟨vsk, dk, hvsk, hlk, _, hbk⟩
          rw [hp.l_k_like_p] at hlk; injection hlk with hdk; subst hdk
          rcases evalList_1 hvsk with ⟨k1, rfl, hk1⟩; obtain rfl := eval_var_eq hk1 rfl
          subst hT; exact O_IND_3_k_like_sound hp hbk
        · exact absurd rfl (hne [] hf_none)
    · right
      have hisRefl_eq : isRefl = fls := by
        rcases eval_matchE_inv hisRefl with ⟨vf, hvf, hmf⟩; obtain rfl := eval_var_eq hvf rfl
        rcases match_con_inv hmf with ⟨_, hbad, _, _⟩ | ⟨_, hmf2⟩
        · rw [hf_some] at hbad; simp at hbad
        · rcases match_con_inv hmf2 with ⟨a1, hv1, _, hbs⟩ | ⟨hne, _⟩
          · rw [hf_some] at hv1; injection hv1 with _ ha1; subst ha1
            exact (eval_var_eq hbs rfl).symm
          · exact absurd rfl (hne [fls] hf_some)
      have hlarge_eq : large = large0 := by
        rcases eval_matchE_inv hlarge with ⟨vf, hvf, hmf⟩; obtain rfl := eval_var_eq hvf rfl
        rcases match_con_inv hmf with ⟨_, hbad, _, _⟩ | ⟨_, hmf2⟩
        · rw [hf_some] at hbad; simp at hbad
        · rcases match_con_inv hmf2 with ⟨a1, hv1, _, hbs⟩ | ⟨hne, _⟩
          · rw [hf_some] at hv1; injection hv1 with _ ha1; subst ha1
            rcases eval_global_inv hbs with ⟨vslg, dlg, hvslg, hllg, _, hblg⟩
            rw [hp.l_block_large32_p] at hllg; injection hllg with hdlg; subst hdlg
            rcases evalList_1 hvslg with ⟨vf1, rfl, hvf1⟩; obtain rfl := eval_var_eq hvf1 rfl
            rcases eval_block_large32_inv hblg with ⟨_, _, _, _, large', _, hfls2, hleq⟩
            rw [hfls_eq] at hfls2
            injection hfls2 with _ hca; injection hca with hif _
            injection hif with _ hfa; injection hfa with _ hfa2
            injection hfa2 with _ hfa3; injection hfa3 with _ hfa4
            injection hfa4 with _ hfa5; injection hfa5 with hlg' _
            rw [hleq, ← hlg']
          · exact absurd rfl (hne [fls] hf_some)
      have hk_eq : k = ik0 := by
        rcases eval_matchE_inv hk with ⟨vf, hvf, hmf⟩; obtain rfl := eval_var_eq hvf rfl
        rcases match_con_inv hmf with ⟨_, hbad, _, _⟩ | ⟨_, hmf2⟩
        · rw [hf_some] at hbad; simp at hbad
        · rcases match_con_inv hmf2 with ⟨a1, hv1, _, hbs⟩ | ⟨hne, _⟩
          · rw [hf_some] at hv1; injection hv1 with _ ha1; subst ha1
            rcases eval_global_inv hbs with ⟨vsk, dk, hvsk, hlk, _, hbk⟩
            rw [hp.l_block_k32_p] at hlk; injection hlk with hdk; subst hdk
            rcases evalList_1 hvsk with ⟨vf1, rfl, hvf1⟩; obtain rfl := eval_var_eq hvf1 rfl
            rcases eval_block_k32_inv hbk with ⟨_, ik', _, _, _, _, hfls2, hkeq⟩
            rw [hfls_eq] at hfls2
            injection hfls2 with _ hca; injection hca with hif _
            injection hif with _ hfa; injection hfa with _ hfa2
            injection hfa2 with hik' _
            rw [hkeq, ← hik']
          · exact absurd rfl (hne [fls] hf_some)
      have hval32 : ValidateFlags32Ok S (info0 :: infRest) ctorInfos lvl isRec fls 0 := by
        rcases eval_matchE_inv hflagsOk with ⟨vf, hvf, hmf⟩; obtain rfl := eval_var_eq hvf rfl
        rcases match_con_inv hmf with ⟨_, hbad, _, _⟩ | ⟨_, hmf2⟩
        · rw [hf_some] at hbad; simp at hbad
        · rcases match_con_inv hmf2 with ⟨a1, hv1, _, hbs⟩ | ⟨hne, _⟩
          · rw [hf_some] at hv1; injection hv1 with _ ha1; subst ha1
            rcases eval_global_inv hbs with ⟨vsv, dv, hvsv, hlv, _, hbv⟩
            rw [hp.l_validate_flags32] at hlv; injection hlv with hdv; subst hdv
            rcases evalList_4 hvsv with ⟨v1, v2, v3, v4, rfl, hv1', hv2', hv3', hv4'⟩
            obtain rfl := eval_var_eq hv1' rfl; obtain rfl := eval_var_eq hv2' rfl
            obtain rfl := eval_var_eq hv3' rfl; obtain rfl := eval_int_inv hv4'
            rcases eval_to_evalN hbv with ⟨nv, hnv⟩
            exact evalN_validate_flags32_sound hp nv (by omega) hnv
          · exact absurd rfl (hne [fls] hf_some)
      exact ⟨imp0, ik0, proj0, eta0, restFls, by rw [hisRefl_eq, hfls_eq, hlarge_eq], hk_eq, himp0, by rw [hisRefl_eq]; exact hval32⟩
  have helim_ok : ∀ usL, us = encodeList usL →
      (large = Val.con "True" [] ∧ ∃ u, elim = Val.con "Some" [u] ∧ u ∉ usL) ∨
      (large = Val.con "False" [] ∧ elim = Val.con "None" []) := fun usL hus => by
    subst hus; exact O_IND_4_elim_name_sound hp hbel
  -- Match `nest`
  rcases eval_matchE_inv hb14 with ⟨vn, hvn, hmn⟩; obtain rfl := eval_var_eq hvn rfl
  rcases match_con_inv hmn with ⟨a0, rfl, hl0, hbn⟩ | ⟨_, hmn2⟩
  · rcases a0 with _ | _ <;> try (cases hl0)
    rcases eval_seq_inv hp hbn with ⟨vc, hcc, hokv⟩
    rcases eval_con_inv hokv with ⟨vso, hvso, hokeq⟩
    rcases evalList_1 hvso with ⟨ve3, rfl, hve3⟩; obtain rfl := eval_var_eq hve3 rfl
    injection hokeq with _ hoa; injection hoa with heq' _; subst heq'
    rcases eval_global_inv hcc with ⟨vscc2, dcc2, hvscc2, hlcc2, _, hbcc2⟩
    rw [hp.l_compare_claims] at hlcc2; injection hlcc2 with hdcc2; subst hdcc2
    rcases evalList_8 hvscc2 with ⟨cc1, cc2, cc3, cc4, cc5, cc6, cc7, cc8, rfl,
      hcc1, hcc2, hcc3, hcc4, hcc5, hcc6, hcc7, hcc8⟩
    obtain rfl := eval_var_eq hcc1 rfl; obtain rfl := eval_var_eq hcc2 rfl
    obtain rfl := eval_var_eq hcc3 rfl; obtain rfl := eval_var_eq hcc4 rfl
    obtain rfl := eval_var_eq hcc5 rfl; obtain rfl := eval_var_eq hcc6 rfl
    obtain rfl := eval_var_eq hcc7 rfl; obtain rfl := eval_int_inv hcc8
    have hclaims_ok := (O_IND_5_compare_claims_sound hp).2 hbcc2
    exact ⟨names, pctx, lvl, env1, isRec, isRefl, axioms, large, k, elim, recUs, env',
      t0, sp, info0, rest, infRest, ctorInfos, gensL,
      rfl, htc0, hlenRest, htcRest, hctors_ok, hrec_ok, hflags_ok,
      helim_ok, hrecUs, hgens_shape, hsc_ok, hok3, Or.inl ⟨rfl, rfl, hclaims_ok⟩⟩
  · rcases match_con_inv hmn2 with ⟨a1, rfl, hl1, hbs⟩ | ⟨_, hnil⟩
    · rcases a1 with _ | ⟨tr, _ | _⟩ <;> try (cases hl1)
      rcases eval_global_inv hbs with ⟨vsfn, dfn, hvsfn, hlfn, hlenfn, hbfn⟩
      rcases evalList_8 hvsfn with ⟨f1, f2, f3, f4, f5, f6, f7, f8, rfl,
        hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8⟩
      obtain rfl := eval_var_eq hf1 rfl; obtain rfl := eval_var_eq hf2 rfl
      obtain rfl := eval_var_eq hf3 rfl; obtain rfl := eval_var_eq hf4 rfl
      obtain rfl := eval_var_eq hf5 rfl; obtain rfl := eval_var_eq hf6 rfl
      obtain rfl := eval_var_eq hf7 rfl; obtain rfl := eval_var_eq hf8 rfl
      have hfin := hp.finishNestedSound hlfn hlenfn hbfn
      exact ⟨names, pctx, lvl, env1, isRec, isRefl, axioms, large, k, elim, recUs, env3,
        t0, sp, info0, rest, infRest, ctorInfos, gensL,
        rfl, htc0, hlenRest, htcRest, hctors_ok, hrec_ok, hflags_ok,
        helim_ok, hrecUs, hgens_shape, hsc_ok, hok3, Or.inr ⟨tr, rfl, hfin⟩⟩
    · cases hnil

/-- **O-IND-5 (Theorem 5.1 — Top-Level `check-inductive` Soundness):**
    If `S.EnvOk E` and `check-inductive E us p types claims ⇓ (Ok E')`, then:
    - `types` is non-empty, all block names are fresh in `E` and pairwise distinct (**I-FRESH**);
    - `S.UparamsOk us` (**D-UPARAMS**) and `p = Val.int np` with `0 ≤ np`;
    - every type and constructor type in `types` is closed (**I-CLOSED**);
    - either `nested-translate` returned `(None)` and `CheckBlockOk` holds on `types`
      (preserving `S.EnvOk E'`, built solely from derived objects, with all claims verified),
      or `nested-translate` returned `(Some tr)` with `NestedFresh` and `CheckBlockOk`
      on the translated block delegating to `FinishNested` (`O-NEST-1`). -/
theorem O_IND_5_check_inductive_sound {p : Prog} {S : IndSem p} (hp : IndProg p S)
    {E us npv : Val} {tsL : List Val} {claims env' : Val}
    (hok : S.EnvOk E)
    (hnames : BlockNamesOk S tsL)
    (h : Eval p [("env", E), ("us", us), ("p", npv), ("types", encodeList tsL), ("claims", claims)]
      fn_check_inductive.body (Result.val (Val.con "Ok" [env']))) :
    ∃ (np : Int) (allNames : List Val),
      npv = Val.int np ∧ 0 ≤ np ∧
      tsL ≠ [] ∧
      (∀ n ∈ allNames, S.EnvLookup E n none) ∧
      allNames.Nodup ∧
      S.UparamsOk us ∧
      (∀ t ∈ tsL, ∃ tn tty csL,
        t = Val.con "IndType" [tn, tty, encodeList csL] ∧ S.Closed tty ∧
        ∀ c ∈ csL, ∃ cn cty, c = Val.con "IndCtor" [cn, cty] ∧ S.Closed cty) ∧
      ((S.NestedTranslate E us (Val.int np) (encodeList tsL) none ∧
        CheckBlockOk p S E us np (encodeList tsL) claims (Val.con "None" []) env') ∨
       (∃ tr sp origs auxes ttypes bodies,
        tr = Val.con "Translation" [sp, origs, auxes, ttypes, bodies] ∧
        S.NestedTranslate E us (Val.int np) (encodeList tsL) (some tr) ∧
        S.NestedFresh E tr (encodeList allNames) 1 ∧
        CheckBlockOk p S E us np ttypes claims (Val.con "Some" [tr]) env')) := by
  rcases eval_letE_inv h with ⟨names, _, hb1⟩
  rcases eval_letE_inv hb1 with ⟨allN, _, hb2⟩
  rcases eval_letE_inv hb2 with ⟨_, hfresh, hb3⟩
  rcases eval_global_inv hfresh with ⟨vsf, df, hvsf, hlf, _, hbf⟩
  rw [hp.l_check_block_fresh] at hlf; injection hlf with hdf; subst hdf
  rcases evalList_3 hvsf with ⟨f1, f2, f3, rfl, hf1, hf2, hf3⟩
  obtain rfl := eval_var_eq hf1 rfl; obtain rfl := eval_var_eq hf2 rfl; obtain rfl := eval_var_eq hf3 rfl
  -- Extract `allN = encodeList allNames` from `hbf` (via `distinct?` succeeding)
  have hall_list : ∃ allNames, allN = encodeList allNames := by
    rcases eval_matchE_inv hbf with ⟨_, _, hm1⟩
    rcases match_bool_inv hm1 with ⟨_, hab1⟩ | ⟨_, hb2'⟩
    · exact False.elim (eval_abort_val_false hab1)
    · rcases eval_matchE_inv hb2' with ⟨_, _, hm2⟩
      rcases match_bool_inv hm2 with ⟨_, hab2⟩ | ⟨_, hb3'⟩
      · exact False.elim (eval_abort_val_false hab2)
      · rcases eval_matchE_inv hb3' with ⟨v3, hv3, hm3⟩
        rcases match_bool_inv hm3 with ⟨_, hab3⟩ | ⟨rfl, _⟩
        · exact False.elim (eval_abort_val_false hab3)
        · rcases eval_global_inv hv3 with ⟨vsn, dn, hvsn, hln, _, hbn⟩
          rw [hp.l_not] at hln; injection hln with hdn; subst hdn
          rcases evalList_1 hvsn with ⟨vd, rfl, hvd⟩
          rcases eval_not_inv hbn with ⟨rfl, _⟩ | ⟨_, hbad⟩
          · rcases eval_global_inv hvd with ⟨vsd, dd, hvsd, hld, _, hbd⟩
            rw [hp.l_distinct_p] at hld; injection hld with hdd; subst hdd
            rcases evalList_1 hvsd with ⟨an, rfl, han⟩; obtain rfl := eval_var_eq han rfl
            -- Any value accepted by `distinct?` is an `encodeList`
            have aux : ∀ n0 {xs : Val}, EvalN p n0 [("xs", xs)] fn_distinct_p.body (Result.val (Val.con "True" [])) → ∃ l, xs = encodeList l := by
              intro n0; induction n0 using Nat.strongRecOn with
              | ind n0 ih0 =>
                intro xs h0
                rcases evalN_matchE_inv h0 with ⟨_, v0, rfl, hv0, hm0⟩; obtain rfl := evalN_var_eq hv0 rfl
                rcases matchN_con_inv hm0 with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hm0'⟩
                · rcases a0 with _ | _
                  · exact ⟨[], rfl⟩
                  · cases hl0
                · rcases matchN_con_inv hm0' with ⟨_, a1, rfl, rfl, hl1, hb0⟩ | ⟨_, _, _, hnil⟩
                  · rcases a1 with _ | ⟨x, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
                    rcases evalN_matchE_inv hb0 with ⟨_, _, rfl, _, hmb⟩
                    rcases matchN_bool_inv hmb with ⟨_, _, ⟨rfl, hT⟩ | ⟨rfl, hF⟩⟩
                    · rcases evalN_global_inv hT with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                      rw [hp.l_distinct_p] at hlg; injection hlg with hdg; subst hdg
                      rcases evalListN_1 hvsg with ⟨_, vr, _, rfl, hvr⟩; obtain rfl := evalN_var_eq hvr rfl
                      rcases ih0 mg (by omega) hbg with ⟨restL, rfl⟩
                      exact ⟨x :: restL, rfl⟩
                    · rcases evalN_con_inv hF with ⟨_, _, _, _, hbad2⟩; simp at hbad2
                  · cases hnil
            rcases eval_to_evalN hbd with ⟨n0, hn0⟩
            exact aux n0 hn0
          · simp at hbad
  rcases hall_list with ⟨allNames, rfl⟩
  rcases eval_check_block_fresh_sound hp hbf with ⟨hne_nil, hfresh_ok, hnodup⟩
  have hts_ne : tsL ≠ [] := fun hnil => hne_nil (by subst hnil; rfl)
  rcases eval_letE_inv hb3 with ⟨_, hup, hb4⟩
  rcases eval_global_inv hup with ⟨vsu, du, hvsu, hlu, hlenu, hbu⟩
  rcases evalList_1 hvsu with ⟨u1, rfl, hu1⟩; obtain rfl := eval_var_eq hu1 rfl
  have hup_ok := hp.checkUparamsSound hlu hlenu hbu
  rcases eval_letE_inv hb4 with ⟨_, hnp, hb5⟩
  rcases eval_global_inv hnp with ⟨vsnp, dnp, hvsnp, hlnp, _, hbnp⟩
  rw [hp.l_check_num_params] at hlnp; injection hlnp with hdnp; subst hdnp
  rcases evalList_1 hvsnp with ⟨p1, rfl, hp1⟩; obtain rfl := eval_var_eq hp1 rfl
  rcases eval_check_num_params_sound hp hbnp with ⟨np, rfl, hnp0⟩
  rcases eval_letE_inv hb5 with ⟨_, hcl, hb6⟩
  rcases eval_global_inv hcl with ⟨vscl, dcl, hvscl, hlcl, _, hbcl⟩
  rw [hp.l_check_block_closed] at hlcl; injection hlcl with hdcl; subst hdcl
  rcases evalList_1 hvscl with ⟨t1, rfl, ht1⟩; obtain rfl := eval_var_eq ht1 rfl
  rcases eval_to_evalN hbcl with ⟨ncl, hbclN⟩
  have hcl_ok := evalN_check_block_closed_sound hp ncl hbclN
  -- Match `(nested-translate env us p types)`
  rcases eval_matchE_inv hb6 with ⟨vnt, hvnt, hmnt⟩
  rcases eval_global_inv hvnt with ⟨vsnt, dnt, hvsnt, hlnt, hlennt, hbnt⟩
  rcases evalList_4 hvsnt with ⟨nt1, nt2, nt3, nt4, rfl, hnt1, hnt2, hnt3, hnt4⟩
  obtain rfl := eval_var_eq hnt1 rfl; obtain rfl := eval_var_eq hnt2 rfl
  obtain rfl := eval_var_eq hnt3 rfl; obtain rfl := eval_var_eq hnt4 rfl
  rcases match_con_inv hmnt with ⟨a0, rfl, hl0, hbn⟩ | ⟨_, hmnt2⟩
  · rcases a0 with _ | _ <;> try (cases hl0)
    have hnt_none := hp.nestedTranslateNone hlnt hlennt hbnt
    rcases eval_global_inv hbn with ⟨vscb, dcb, hvscb, hlcb, _, hbcb⟩
    rw [hp.l_check_block] at hlcb; injection hlcb with hdcb; subst hdcb
    rcases evalList_6 hvscb with ⟨b1, b2, b3, b4, b5, b6, rfl, hb1', hb2', hb3', hb4', hb5', hb6'⟩
    obtain rfl := eval_var_eq hb1' rfl; obtain rfl := eval_var_eq hb2' rfl
    obtain rfl := eval_var_eq hb3' rfl; obtain rfl := eval_var_eq hb4' rfl; obtain rfl := eval_var_eq hb5' rfl
    rcases eval_con_inv hb6' with ⟨vn6, hvn6, rfl⟩; obtain rfl := evalList_0 hvn6
    exact ⟨np, allNames, rfl, hnp0, hts_ne, hfresh_ok, hnodup, hup_ok, hcl_ok,
      Or.inl ⟨hnt_none, eval_check_block_sound hp hok (fun tsL' heq => by obtain rfl := encodeList_inj heq; exact hnames) hbcb⟩⟩
  · rcases match_con_inv hmnt2 with ⟨a1, rfl, hl1, hbs⟩ | ⟨_, hnil⟩
    · rcases a1 with _ | ⟨tr, _ | _⟩ <;> try (cases hl1)
      have hnt_some := hp.nestedTranslateSome hlnt hlennt hbnt
      rcases eval_seq_inv hp hbs with ⟨_, hnf, htrm⟩
      rcases eval_global_inv hnf with ⟨vsnf, dnf, hvsnf, hlnf, hlennf, hbnf⟩
      rcases evalList_4 hvsnf with ⟨nf1, nf2, nf3, nf4, rfl, hnf1, hnf2, hnf3, hnf4⟩
      obtain rfl := eval_var_eq hnf1 rfl; obtain rfl := eval_var_eq hnf2 rfl
      obtain rfl := eval_var_eq hnf3 rfl; obtain rfl := eval_int_inv hnf4
      have hnf_ok := hp.checkNestedFreshSound hlnf hlennf hbnf
      rcases eval_matchE_inv htrm with ⟨vtr, hvtr, hmtr⟩; obtain rfl := eval_var_eq hvtr rfl
      rcases match_con_inv hmtr with ⟨trargs, rfl, htrlen, hbcb0⟩ | ⟨_, hnil2⟩
      · rcases trargs with _ | ⟨sp, _ | ⟨origs, _ | ⟨auxes, _ | ⟨ttypes, _ | ⟨bodies, _ | _⟩⟩⟩⟩⟩ <;> try (cases htrlen)
        rcases eval_global_inv hbcb0 with ⟨vscb, dcb, hvscb, hlcb, _, hbcb⟩
        rw [hp.l_check_block] at hlcb; injection hlcb with hdcb; subst hdcb
        rcases evalList_6 hvscb with ⟨b1, b2, b3, b4, b5, b6, rfl, hb1', hb2', hb3', hb4', hb5', hb6'⟩
        obtain rfl := eval_var_eq hb1' rfl; obtain rfl := eval_var_eq hb2' rfl
        obtain rfl := eval_var_eq hb3' rfl; obtain rfl := eval_var_eq hb4' rfl; obtain rfl := eval_var_eq hb5' rfl
        rcases eval_con_inv hb6' with ⟨vs6, hvs6, rfl⟩
        rcases evalList_1 hvs6 with ⟨vtr2, rfl, hvtr2⟩; obtain rfl := eval_var_eq hvtr2 rfl
        exact ⟨np, allNames, rfl, hnp0, hts_ne, hfresh_ok, hnodup, hup_ok, hcl_ok,
          Or.inr ⟨_, sp, origs, auxes, ttypes, bodies, rfl, hnt_some, hnf_ok,
            eval_check_block_sound hp hok (fun tsL' heq => S.nestedTranslateNames hnames hnt_some heq) hbcb⟩⟩
      · cases hnil2
    · cases hnil

end Lean4Lisp.Proofs.O_IND
