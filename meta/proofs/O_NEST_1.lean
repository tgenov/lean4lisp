-- meta/proofs/O_NEST_1.lean -- Mechanised Lean 4 proof of obligation O-NEST-1
-- directly over the auto-exported KC AST of kernel/nested.kc (KCNestSlice).
--
-- Proves (sorry-free, checked against Lean4Lisp.Kernel.prog and any kernel
-- program `p : Prog` extending KCNestSlice via `NestProg p S`):
--   0. nestProg_KCNestSlice:
--        Lean4Lisp.Kernel.prog satisfies `NestProg prog S` for every `S : NestSem prog`.
--   1. O_NEST_1_param_opening_sound (`param-scope`, `strip-params`, `original-ctor-bodies`, `original-bodies`)
--   2. O_NEST_1_fresh_aux_name_sound (`aux-ctor-names`, `fresh-aux-name`)
--   3. O_NEST_1_make_auxes_sound (`aux-ctors`, `make-aux-list`, `make-auxes`, `occurrence`)
--   4. O_NEST_1_translate_sound (`walk`, `translate-ctors`, `translate-types`, `translate-auxes`, `nested-translate`)
--   5. O_NEST_1_check_nested_fresh_sound (`check-nested-fresh`: I-FRESH for I_1.rec_k)
--   6. O_NEST_1_restore_sound (3-fn mutual SCC `restore-open`/`restore-app`/`restore-node`,
--        plus `restore-closed`, `restore-rules`, `restore-gen`, `restore-gens`)
--   7. O_NEST_1_check_original_ctors_sound (`check-original-ctors`: R-NEST-1 / I-CTOR)
--   8. O_NEST_1_check_bodies_sound (`check-bodies`: R-NEST-2 invertibility)
--   9. O_NEST_1_original_view_sound (`original-type-infos`, `original-ctor-infos`, `original-view`)
--  10. O_NEST_1_finish_nested_sound (`finish-nested`: top-level post-checks, ENC-5, no aux leakage)
--  11. O_NEST_1_check_nested_sound (end-to-end nested pipeline: translate + fresh + finish-nested)

import KCNestSlice

namespace Lean4Lisp.Proofs.O_NEST_1

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.NestSlice

/-! ### 1. Program lookup lemmas (by reflection on `Lean4Lisp.Kernel.prog`) -/

section Lookups
set_option maxRecDepth 4096

theorem lookup_not                   : lookupProg prog "not" = some fn_not := rfl
theorem lookup_int_lt_eq             : lookupProg prog "int<=" = some fn_int_lt_eq := rfl
theorem lookup_length                : lookupProg prog "length" = some fn_length := rfl
theorem lookup_member_p              : lookupProg prog "member?" = some fn_member_p := rfl
theorem lookup_all_p                 : lookupProg prog "all?" = some fn_all_p := rfl
theorem lookup_nth                   : lookupProg prog "nth" = some fn_nth := rfl
theorem lookup_take                  : lookupProg prog "take" = some fn_take := rfl
theorem lookup_drop                  : lookupProg prog "drop" = some fn_drop := rfl
theorem lookup_append                : lookupProg prog "append" = some fn_append := rfl
theorem lookup_zip_pairs             : lookupProg prog "zip-pairs" = some fn_zip_pairs := rfl
theorem lookup_app_head              : lookupProg prog "app-head" = some fn_app_head := rfl
theorem lookup_app_args              : lookupProg prog "app-args" = some fn_app_args := rfl
theorem lookup_apply_args            : lookupProg prog "apply-args" = some fn_apply_args := rfl
theorem lookup_fvar_range            : lookupProg prog "fvar-range" = some fn_fvar_range := rfl
theorem lookup_mentions_p            : lookupProg prog "mentions?" = some fn_mentions_p := rfl
theorem lookup_bvars_below_p         : lookupProg prog "bvars-below?" = some fn_bvars_below_p := rfl
theorem lookup_instantiate           : lookupProg prog "instantiate" = some fn_instantiate := rfl
theorem lookup_instantiate_levels    : lookupProg prog "instantiate-levels" = some fn_instantiate_levels := rfl
theorem lookup_open_body             : lookupProg prog "open-body" = some fn_open_body := rfl
theorem lookup_abstract              : lookupProg prog "abstract" = some fn_abstract := rfl
theorem lookup_empty_context         : lookupProg prog "empty-context" = some fn_empty_context := rfl
theorem lookup_scope_depth           : lookupProg prog "scope-depth" = some fn_scope_depth := rfl
theorem lookup_scope_push            : lookupProg prog "scope-push" = some fn_scope_push := rfl
theorem lookup_close_pis             : lookupProg prog "close-pis" = some fn_close_pis := rfl
theorem lookup_env_lookup            : lookupProg prog "env-lookup" = some fn_env_lookup := rfl
theorem lookup_lookup_kind           : lookupProg prog "lookup-kind" = some fn_lookup_kind := rfl
theorem lookup_constant_name         : lookupProg prog "constant-name" = some fn_constant_name := rfl
theorem lookup_constant_kind         : lookupProg prog "constant-kind" = some fn_constant_kind := rfl
theorem lookup_constant_uparams      : lookupProg prog "constant-uparams" = some fn_constant_uparams := rfl
theorem lookup_constant_type         : lookupProg prog "constant-type" = some fn_constant_type := rfl

-- All functions of kernel/nested.kc
theorem lookup_max_auxes             : lookupProg prog "max-auxes" = some fn_max_auxes := rfl
theorem lookup_nested_translate      : lookupProg prog "nested-translate" = some fn_nested_translate := rfl
theorem lookup_param_scope           : lookupProg prog "param-scope" = some fn_param_scope := rfl
theorem lookup_strip_params          : lookupProg prog "strip-params" = some fn_strip_params := rfl
theorem lookup_original_bodies       : lookupProg prog "original-bodies" = some fn_original_bodies := rfl
theorem lookup_original_ctor_bodies  : lookupProg prog "original-ctor-bodies" = some fn_original_ctor_bodies := rfl
theorem lookup_translate_types       : lookupProg prog "translate-types" = some fn_translate_types := rfl
theorem lookup_translate_ctors       : lookupProg prog "translate-ctors" = some fn_translate_ctors := rfl
theorem lookup_translate_auxes       : lookupProg prog "translate-auxes" = some fn_translate_auxes := rfl
theorem lookup_aux_ctor_bodies       : lookupProg prog "aux-ctor-bodies" = some fn_aux_ctor_bodies := rfl
theorem lookup_map_list              : lookupProg prog "map-list" = some fn_map_list := rfl
theorem lookup_walk                  : lookupProg prog "walk" = some fn_walk := rfl
theorem lookup_walk2                 : lookupProg prog "walk2" = some fn_walk2 := rfl
theorem lookup_occurrence            : lookupProg prog "occurrence" = some fn_occurrence := rfl
theorem lookup_block_and_aux_names   : lookupProg prog "block-and-aux-names" = some fn_block_and_aux_names := rfl
theorem lookup_aux_names             : lookupProg prog "aux-names" = some fn_aux_names := rfl
theorem lookup_find_aux              : lookupProg prog "find-aux" = some fn_find_aux := rfl
theorem lookup_aux_app               : lookupProg prog "aux-app" = some fn_aux_app := rfl
theorem lookup_make_auxes            : lookupProg prog "make-auxes" = some fn_make_auxes := rfl
theorem lookup_make_aux_list         : lookupProg prog "make-aux-list" = some fn_make_aux_list := rfl
theorem lookup_nest_env              : lookupProg prog "nest-env" = some fn_nest_env := rfl
theorem lookup_aux_ctors             : lookupProg prog "aux-ctors" = some fn_aux_ctors := rfl
theorem lookup_fresh_aux_name        : lookupProg prog "fresh-aux-name" = some fn_fresh_aux_name := rfl
theorem lookup_aux_ctor_names        : lookupProg prog "aux-ctor-names" = some fn_aux_ctor_names := rfl
theorem lookup_taken_names           : lookupProg prog "taken-names" = some fn_taken_names := rfl
theorem lookup_all_aux_ctor_names    : lookupProg prog "all-aux-ctor-names" = some fn_all_aux_ctor_names := rfl
theorem lookup_translated_types      : lookupProg prog "translated-types" = some fn_translated_types := rfl
theorem lookup_translated_auxes      : lookupProg prog "translated-auxes" = some fn_translated_auxes := rfl
theorem lookup_close_ctors           : lookupProg prog "close-ctors" = some fn_close_ctors := rfl
theorem lookup_body_pairs            : lookupProg prog "body-pairs" = some fn_body_pairs := rfl
theorem lookup_map2                  : lookupProg prog "map2" = some fn_map2 := rfl
theorem lookup_restore_open          : lookupProg prog "restore-open" = some fn_restore_open := rfl
theorem lookup_restore_app           : lookupProg prog "restore-app" = some fn_restore_app := rfl
theorem lookup_restore_node          : lookupProg prog "restore-node" = some fn_restore_node := rfl
theorem lookup_restore_closed        : lookupProg prog "restore-closed" = some fn_restore_closed := rfl
theorem lookup_rec_k_name            : lookupProg prog "rec-k-name" = some fn_rec_k_name := rfl
theorem lookup_aux_of_type           : lookupProg prog "aux-of-type" = some fn_aux_of_type := rfl
theorem lookup_aux_of_ctor           : lookupProg prog "aux-of-ctor" = some fn_aux_of_ctor := rfl
theorem lookup_aux_ctor_of           : lookupProg prog "aux-ctor-of" = some fn_aux_ctor_of := rfl
theorem lookup_aux_rec_index         : lookupProg prog "aux-rec-index" = some fn_aux_rec_index := rfl
theorem lookup_tr_auxes              : lookupProg prog "tr-auxes" = some fn_tr_auxes := rfl
theorem lookup_tr_p                  : lookupProg prog "tr-p" = some fn_tr_p := rfl
theorem lookup_tr_first              : lookupProg prog "tr-first" = some fn_tr_first := rfl
theorem lookup_tr_aux_names          : lookupProg prog "tr-aux-names" = some fn_tr_aux_names := rfl
theorem lookup_check_nested_fresh    : lookupProg prog "check-nested-fresh" = some fn_check_nested_fresh := rfl
theorem lookup_finish_nested         : lookupProg prog "finish-nested" = some fn_finish_nested := rfl
theorem lookup_original_view         : lookupProg prog "original-view" = some fn_original_view := rfl
theorem lookup_original_type_infos   : lookupProg prog "original-type-infos" = some fn_original_type_infos := rfl
theorem lookup_original_ctor_infos   : lookupProg prog "original-ctor-infos" = some fn_original_ctor_infos := rfl
theorem lookup_ctor_specs            : lookupProg prog "ctor-specs" = some fn_ctor_specs := rfl
theorem lookup_check_original_ctors  : lookupProg prog "check-original-ctors" = some fn_check_original_ctors := rfl
theorem lookup_check_bodies          : lookupProg prog "check-bodies" = some fn_check_bodies := rfl
theorem lookup_restore_gens          : lookupProg prog "restore-gens" = some fn_restore_gens := rfl
theorem lookup_restore_gen           : lookupProg prog "restore-gen" = some fn_restore_gen := rfl
theorem lookup_restore_rules         : lookupProg prog "restore-rules" = some fn_restore_rules := rfl

-- External functions absent from KCNestSlice (discharged by O-CORE, O-IND-1..5)
theorem lookup_block_axioms_none        : lookupProg prog "block-axioms" = none := rfl
theorem lookup_compare_claims_none      : lookupProg prog "compare-claims" = none := rfl
theorem lookup_ctor_names_of_types_none : lookupProg prog "ctor-names-of-types" = none := rfl
theorem lookup_ctor_params_none         : lookupProg prog "ctor-params" = none := rfl
theorem lookup_ensure_sort_none         : lookupProg prog "ensure-sort" = none := rfl
theorem lookup_head_levels_none         : lookupProg prog "head-levels" = none := rfl
theorem lookup_infer_none               : lookupProg prog "infer" = none := rfl
theorem lookup_int_digits_none          : lookupProg prog "int-digits" = none := rfl
theorem lookup_params_as_levels_none    : lookupProg prog "params-as-levels" = none := rfl
theorem lookup_rec_name_none            : lookupProg prog "rec-name" = none := rfl
theorem lookup_scope_ctx_none           : lookupProg prog "scope-ctx" = none := rfl
theorem lookup_self_check_none          : lookupProg prog "self-check" = none := rfl
theorem lookup_stage_ctors_none         : lookupProg prog "stage-ctors" = none := rfl
theorem lookup_stage_recs_none          : lookupProg prog "stage-recs" = none := rfl
theorem lookup_stage_types_none         : lookupProg prog "stage-types" = none := rfl
theorem lookup_type_names_none          : lookupProg prog "type-names" = none := rfl

end Lookups

/-! ### 2. Height-indexed `EvalN` semantics and inversion helpers -/

mutual
  /-- Derivation-height-bounded big-step semantics, sound with respect to `KC.Eval`.
      Enables clean induction on derivation height for non-structurally-recursive
      kernel functions (`param-scope`, `fresh-aux-name`, `translate-auxes`,
      `check-nested-fresh`, `restore-open`/`restore-app`/`restore-node`, `restore-closed`). -/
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

private theorem evalN_to_eval {p : Prog} {n : Nat} {env : Env} {e : Expr} {r : Result}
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

-- `EvalN` inversion helpers
private theorem evalN_var_eq {p : Prog} {n : Nat} {env : Env} {x : String} {v w : Val}
    (h : EvalN p n env (Expr.var x) (Result.val w)) (hl : lookupEnv env x = some v) : v = w := by
  cases h with | var _ _ _ v' hv => rw [hl] at hv; injection hv

private theorem evalN_int_inv {p : Prog} {n : Nat} {env : Env} {k : Int} {v : Val}
    (h : EvalN p n env (Expr.int k) (Result.val v)) : v = Val.int k := by
  cases h; rfl

private theorem evalN_lam_inv {p : Prog} {n : Nat} {env : Env} {ps : List String} {b : Expr} {v : Val}
    (h : EvalN p n env (Expr.lam ps b) (Result.val v)) : v = Val.closure ps b env := by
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

-- Plain `Eval` inversion helpers
private theorem eval_var_eq {p : Prog} {env : Env} {x : String} {v w : Val}
    (h : Eval p env (Expr.var x) (Result.val w)) (hl : lookupEnv env x = some v) : v = w := by
  cases h with | var _ _ v' hv => rw [hl] at hv; injection hv

private theorem eval_int_inv {p : Prog} {env : Env} {k : Int} {v : Val}
    (h : Eval p env (Expr.int k) (Result.val v)) : v = Val.int k := by cases h; rfl

private theorem eval_lam_inv {p : Prog} {env : Env} {ps : List String} {b : Expr} {v : Val}
    (h : Eval p env (Expr.lam ps b) (Result.val v)) : v = Val.closure ps b env := by cases h; rfl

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
    (h : EvalList p env [e1] vs) :
    ∃ v1, vs = [v1] ∧ Eval p env e1 (Result.val v1) := by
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
      Eval p env e2 (Result.val v2) ∧ Eval p env e3 (Result.val v3) ∧ Eval p env e4 (Result.val v4) := by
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
      Eval p env e4 (Result.val v4) ∧ Eval p env e5 (Result.val v5) ∧ Eval p env e6 (Result.val v6) := by
  cases h with | cons _ _ _ v1 rest h1 hr =>
    rcases evalList_5 hr with ⟨v2, v3, v4, v5, v6, rfl, h2, h3, h4, h5, h6⟩
    exact ⟨v1, v2, v3, v4, v5, v6, rfl, h1, h2, h3, h4, h5, h6⟩

private theorem evalList_8 {p : Prog} {env : Env} {e1 e2 e3 e4 e5 e6 e7 e8 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4, e5, e6, e7, e8] vs) :
    ∃ v1 v2 v3 v4 v5 v6 v7 v8, vs = [v1, v2, v3, v4, v5, v6, v7, v8] ∧
      Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧
      Eval p env e3 (Result.val v3) ∧ Eval p env e4 (Result.val v4) ∧
      Eval p env e5 (Result.val v5) ∧ Eval p env e6 (Result.val v6) ∧
      Eval p env e7 (Result.val v7) ∧ Eval p env e8 (Result.val v8) := by
  cases h with | cons _ _ _ v1 r1 h1 hr1 =>
    cases hr1 with | cons _ _ _ v2 r2 h2 hr2 =>
      rcases evalList_6 hr2 with ⟨v3, v4, v5, v6, v7, v8, rfl, h3, h4, h5, h6, h7, h8⟩
      exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem match_default_inv {p : Prog} {env : Env} {v : Val}
    {body : Expr} {rest : List Clause} {r : Result}
    (h : MatchClause p env v (Clause.default body :: rest) r) :
    Eval p env body r := by cases h with | default _ _ _ _ _ hb => exact hb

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

/-! ### 3. List encoding and semantic interface (`NestSem`, `NestProg`) -/

/-- Canonical KC list encoding. -/
def encodeList : List Val → Val
  | [] => Val.con "Nil" []
  | x :: xs => Val.con "Cons" [x, encodeList xs]

theorem encodeList_inj {xs ys : List Val} (h : encodeList xs = encodeList ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [encodeList] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [encodeList] at h
    | cons y ys =>
      simp only [encodeList] at h
      injection h with _ hargs
      injection hargs with hxy hrest
      injection hrest with htl _
      rw [hxy, ih htl]

/-- Semantic interface for the separately proved kernel layers used by
    `kernel/nested.kc` (`O-ENV-1`, `O-CORE`, `O-IND-1..5`, `O-DECL-1`). -/
structure NestSem (p : Prog) where
  /-- Well-formed environment invariant ENC-5/ENC-6 (`O-ENV-1`). -/
  EnvOk : Val → Prop
  /-- Environment lookup (`O-ENV-1`). -/
  EnvLookup : Val → Val → Option Val → Prop
  /-- Typing judgment `E; us; ctx ⊢ e : T` (`O-INF-1`). -/
  HasType : Val → Val → Val → Val → Val → Prop
  /-- Constructor parameter check (`O-IND-2`: `p` manifest `Pi`s convertible to `pctx`). -/
  CtorParamsOk : Val → Val → Val → Val → Val → Prop
  /-- Block axioms (`O-IND-5` / `O-DECL-1`). -/
  BlockAxioms : Val → Val → Val → Val → Prop
  /-- Staging types into `E`, preserving `EnvOk` (`O-IND-5`). -/
  StageTypes : Val → Val → Val → Val → Val → Val → Prop
  /-- Staging constructors into `E`, preserving `EnvOk` (`O-IND-5`). -/
  StageCtors : Val → Val → Val → Val → Prop
  /-- Staging recursors into `E`, preserving `EnvOk` (`O-IND-5`). -/
  StageRecs : Val → Val → Val → Prop
  /-- Recursor self-check in `E'` (`O-IND-4`). -/
  SelfCheckOk : Val → Val → Prop
  /-- Export claim comparison with `numNested` (`O-IND-5`). -/
  ClaimsOk : Val → Val → Val → Val → Val → Val → Val → Int → Prop
  /-- Recursor name `n.rec` (`inductive.kc`). -/
  RecName : Val → Val → Prop
  /-- Decimal digit list of `k` (`inductive.kc`). -/
  IntDigits : Int → Val → Prop
  /-- Block type names (`inductive.kc`). -/
  TypeNames : Val → Val → Prop
  /-- Block constructor names (`inductive.kc`). -/
  CtorNamesOfTypes : Val → Val → Prop
  /-- Universe parameters as levels (`inductive.kc`). -/
  ParamsAsLevels : Val → Val → Prop
  /-- Head universe levels of an application (`defeq.kc`). -/
  HeadLevels : Val → Val → Prop
  /-- Local context of a scope (`inductive.kc`). -/
  ScopeCtx : Val → Val → Prop
  -- Connection of `KCNestSlice` env lookup and staging monotonicity
  envLookupNone : ∀ {E n},
      Eval p [("env", E), ("name", n)] fn_env_lookup.body (Result.val (Val.con "None" [])) →
      EnvLookup E n none
  envLookupSome : ∀ {E n c},
      Eval p [("env", E), ("name", n)] fn_env_lookup.body (Result.val (Val.con "Some" [c])) →
      EnvLookup E n (some c)
  stageTypesEnvOk : ∀ {E blk isRec isRefl ax E'},
      EnvOk E → StageTypes E blk isRec isRefl ax E' → EnvOk E'
  stageCtorsEnvOk : ∀ {E blk ax E'},
      EnvOk E → StageCtors E blk ax E' → EnvOk E'
  stageRecsEnvOk : ∀ {E gens E'},
      EnvOk E → StageRecs E gens E' → EnvOk E'
  intDigitsInj : ∀ {k1 k2 d}, IntDigits k1 d → IntDigits k2 d → k1 = k2

/-- Modular program interface for any KC program `p` extending `KCNestSlice`
    with the separately discharged external modules (`O-CORE`, `O-IND-1..5`). -/
structure NestProg (p : Prog) (S : NestSem p) : Prop where
  l_not                   : lookupProg p "not" = some fn_not
  l_int_lt_eq             : lookupProg p "int<=" = some fn_int_lt_eq
  l_length                : lookupProg p "length" = some fn_length
  l_member_p              : lookupProg p "member?" = some fn_member_p
  l_all_p                 : lookupProg p "all?" = some fn_all_p
  l_nth                   : lookupProg p "nth" = some fn_nth
  l_take                  : lookupProg p "take" = some fn_take
  l_drop                  : lookupProg p "drop" = some fn_drop
  l_append                : lookupProg p "append" = some fn_append
  l_zip_pairs             : lookupProg p "zip-pairs" = some fn_zip_pairs
  l_app_head              : lookupProg p "app-head" = some fn_app_head
  l_app_args              : lookupProg p "app-args" = some fn_app_args
  l_apply_args            : lookupProg p "apply-args" = some fn_apply_args
  l_fvar_range            : lookupProg p "fvar-range" = some fn_fvar_range
  l_mentions_p            : lookupProg p "mentions?" = some fn_mentions_p
  l_bvars_below_p         : lookupProg p "bvars-below?" = some fn_bvars_below_p
  l_instantiate           : lookupProg p "instantiate" = some fn_instantiate
  l_instantiate_levels    : lookupProg p "instantiate-levels" = some fn_instantiate_levels
  l_open_body             : lookupProg p "open-body" = some fn_open_body
  l_abstract              : lookupProg p "abstract" = some fn_abstract
  l_empty_context         : lookupProg p "empty-context" = some fn_empty_context
  l_scope_depth           : lookupProg p "scope-depth" = some fn_scope_depth
  l_scope_push            : lookupProg p "scope-push" = some fn_scope_push
  l_close_pis             : lookupProg p "close-pis" = some fn_close_pis
  l_env_lookup            : lookupProg p "env-lookup" = some fn_env_lookup
  l_lookup_kind           : lookupProg p "lookup-kind" = some fn_lookup_kind
  l_constant_name         : lookupProg p "constant-name" = some fn_constant_name
  l_constant_kind         : lookupProg p "constant-kind" = some fn_constant_kind
  l_constant_uparams      : lookupProg p "constant-uparams" = some fn_constant_uparams
  l_constant_type         : lookupProg p "constant-type" = some fn_constant_type
  l_max_auxes             : lookupProg p "max-auxes" = some fn_max_auxes
  l_nested_translate      : lookupProg p "nested-translate" = some fn_nested_translate
  l_param_scope           : lookupProg p "param-scope" = some fn_param_scope
  l_strip_params          : lookupProg p "strip-params" = some fn_strip_params
  l_original_bodies       : lookupProg p "original-bodies" = some fn_original_bodies
  l_original_ctor_bodies  : lookupProg p "original-ctor-bodies" = some fn_original_ctor_bodies
  l_translate_types       : lookupProg p "translate-types" = some fn_translate_types
  l_translate_ctors       : lookupProg p "translate-ctors" = some fn_translate_ctors
  l_translate_auxes       : lookupProg p "translate-auxes" = some fn_translate_auxes
  l_aux_ctor_bodies       : lookupProg p "aux-ctor-bodies" = some fn_aux_ctor_bodies
  l_map_list              : lookupProg p "map-list" = some fn_map_list
  l_walk                  : lookupProg p "walk" = some fn_walk
  l_walk2                 : lookupProg p "walk2" = some fn_walk2
  l_occurrence            : lookupProg p "occurrence" = some fn_occurrence
  l_block_and_aux_names   : lookupProg p "block-and-aux-names" = some fn_block_and_aux_names
  l_aux_names             : lookupProg p "aux-names" = some fn_aux_names
  l_find_aux              : lookupProg p "find-aux" = some fn_find_aux
  l_aux_app               : lookupProg p "aux-app" = some fn_aux_app
  l_make_auxes            : lookupProg p "make-auxes" = some fn_make_auxes
  l_make_aux_list         : lookupProg p "make-aux-list" = some fn_make_aux_list
  l_nest_env              : lookupProg p "nest-env" = some fn_nest_env
  l_aux_ctors             : lookupProg p "aux-ctors" = some fn_aux_ctors
  l_fresh_aux_name        : lookupProg p "fresh-aux-name" = some fn_fresh_aux_name
  l_aux_ctor_names        : lookupProg p "aux-ctor-names" = some fn_aux_ctor_names
  l_taken_names           : lookupProg p "taken-names" = some fn_taken_names
  l_all_aux_ctor_names    : lookupProg p "all-aux-ctor-names" = some fn_all_aux_ctor_names
  l_translated_types      : lookupProg p "translated-types" = some fn_translated_types
  l_translated_auxes      : lookupProg p "translated-auxes" = some fn_translated_auxes
  l_close_ctors           : lookupProg p "close-ctors" = some fn_close_ctors
  l_body_pairs            : lookupProg p "body-pairs" = some fn_body_pairs
  l_map2                  : lookupProg p "map2" = some fn_map2
  l_restore_open          : lookupProg p "restore-open" = some fn_restore_open
  l_restore_app           : lookupProg p "restore-app" = some fn_restore_app
  l_restore_node          : lookupProg p "restore-node" = some fn_restore_node
  l_restore_closed        : lookupProg p "restore-closed" = some fn_restore_closed
  l_rec_k_name            : lookupProg p "rec-k-name" = some fn_rec_k_name
  l_aux_of_type           : lookupProg p "aux-of-type" = some fn_aux_of_type
  l_aux_of_ctor           : lookupProg p "aux-of-ctor" = some fn_aux_of_ctor
  l_aux_ctor_of           : lookupProg p "aux-ctor-of" = some fn_aux_ctor_of
  l_aux_rec_index         : lookupProg p "aux-rec-index" = some fn_aux_rec_index
  l_tr_auxes              : lookupProg p "tr-auxes" = some fn_tr_auxes
  l_tr_p                  : lookupProg p "tr-p" = some fn_tr_p
  l_tr_first              : lookupProg p "tr-first" = some fn_tr_first
  l_tr_aux_names          : lookupProg p "tr-aux-names" = some fn_tr_aux_names
  l_check_nested_fresh    : lookupProg p "check-nested-fresh" = some fn_check_nested_fresh
  l_finish_nested         : lookupProg p "finish-nested" = some fn_finish_nested
  l_original_view         : lookupProg p "original-view" = some fn_original_view
  l_original_type_infos   : lookupProg p "original-type-infos" = some fn_original_type_infos
  l_original_ctor_infos   : lookupProg p "original-ctor-infos" = some fn_original_ctor_infos
  l_ctor_specs            : lookupProg p "ctor-specs" = some fn_ctor_specs
  l_check_original_ctors  : lookupProg p "check-original-ctors" = some fn_check_original_ctors
  l_check_bodies          : lookupProg p "check-bodies" = some fn_check_bodies
  l_restore_gens          : lookupProg p "restore-gens" = some fn_restore_gens
  l_restore_gen           : lookupProg p "restore-gen" = some fn_restore_gen
  l_restore_rules         : lookupProg p "restore-rules" = some fn_restore_rules
  -- External soundness hooks
  inferSound : ∀ {d E us ctx e T},
      lookupProg p "infer" = some d → d.params.length = 2 →
      Eval p (List.zip d.params [Val.con "Scope" [E, us, ctx], e]) d.body (Result.val T) →
      S.HasType E us ctx e T
  ensureSortSound : ∀ {d E us ctx T u},
      lookupProg p "ensure-sort" = some d → d.params.length = 2 →
      Eval p (List.zip d.params [Val.con "Scope" [E, us, ctx], T]) d.body (Result.val u) →
      ∀ {e}, S.HasType E us ctx e T → S.HasType E us ctx e (Val.con "Sort" [u])
  ctorParamsSound : ∀ {d E us ctx ty p_n pctx body},
      lookupProg p "ctor-params" = some d → d.params.length = 5 →
      Eval p (List.zip d.params [Val.con "Scope" [E, us, ctx], ty, Val.int 0, p_n, Val.con "Scope" [E, us, pctx]])
        d.body (Result.val body) →
      S.CtorParamsOk E us ty p_n pctx
  blockAxiomsSound : ∀ {d E origs names ax},
      lookupProg p "block-axioms" = some d → d.params.length = 3 →
      Eval p (List.zip d.params [E, origs, names]) d.body (Result.val ax) →
      S.BlockAxioms E origs names ax
  stageTypesSound : ∀ {d E blk isRec isRefl ax E'},
      lookupProg p "stage-types" = some d → d.params.length = 5 →
      Eval p (List.zip d.params [E, blk, isRec, isRefl, ax]) d.body (Result.val E') →
      S.StageTypes E blk isRec isRefl ax E'
  stageCtorsSound : ∀ {d E blk ax E'},
      lookupProg p "stage-ctors" = some d → d.params.length = 3 →
      Eval p (List.zip d.params [E, blk, ax]) d.body (Result.val E') →
      S.StageCtors E blk ax E'
  stageRecsSound : ∀ {d E gens E'},
      lookupProg p "stage-recs" = some d → d.params.length = 2 →
      Eval p (List.zip d.params [E, gens]) d.body (Result.val E') →
      S.StageRecs E gens E'
  selfCheckSound : ∀ {d E gens v},
      lookupProg p "self-check" = some d → d.params.length = 2 →
      Eval p (List.zip d.params [E, gens]) d.body (Result.val v) →
      S.SelfCheckOk E gens
  compareClaimsSound : ∀ {d E blk claims gens isRec isRefl k nn v},
      lookupProg p "compare-claims" = some d → d.params.length = 8 →
      Eval p (List.zip d.params [E, blk, claims, gens, isRec, isRefl, k, Val.int nn]) d.body (Result.val v) →
      S.ClaimsOk E blk claims gens isRec isRefl k nn
  recNameSound : ∀ {d n rn},
      lookupProg p "rec-name" = some d → d.params.length = 1 →
      Eval p (List.zip d.params [n]) d.body (Result.val rn) →
      S.RecName n rn
  intDigitsSound : ∀ {d k ds},
      lookupProg p "int-digits" = some d → d.params.length = 1 →
      Eval p (List.zip d.params [Val.int k]) d.body (Result.val ds) →
      S.IntDigits k ds
  typeNamesSound : ∀ {d ts ns},
      lookupProg p "type-names" = some d → d.params.length = 1 →
      Eval p (List.zip d.params [ts]) d.body (Result.val ns) →
      S.TypeNames ts ns
  ctorNamesOfTypesSound : ∀ {d ts ns},
      lookupProg p "ctor-names-of-types" = some d → d.params.length = 1 →
      Eval p (List.zip d.params [ts]) d.body (Result.val ns) →
      S.CtorNamesOfTypes ts ns
  paramsAsLevelsSound : ∀ {d us ls},
      lookupProg p "params-as-levels" = some d → d.params.length = 1 →
      Eval p (List.zip d.params [us]) d.body (Result.val ls) →
      S.ParamsAsLevels us ls
  headLevelsSound : ∀ {d e ls},
      lookupProg p "head-levels" = some d → d.params.length = 1 →
      Eval p (List.zip d.params [e]) d.body (Result.val ls) →
      S.HeadLevels e ls
  scopeCtxSound : ∀ {d sp ctx},
      lookupProg p "scope-ctx" = some d → d.params.length = 1 →
      Eval p (List.zip d.params [sp]) d.body (Result.val ctx) →
      S.ScopeCtx sp ctx

/-- `Lean4Lisp.Kernel.prog` from `KCNestSlice` satisfies `NestProg prog S` for every `S`. -/
theorem nestProg_KCNestSlice (S : NestSem prog) : NestProg prog S where
  l_not                   := lookup_not
  l_int_lt_eq             := lookup_int_lt_eq
  l_length                := lookup_length
  l_member_p              := lookup_member_p
  l_all_p                 := lookup_all_p
  l_nth                   := lookup_nth
  l_take                  := lookup_take
  l_drop                  := lookup_drop
  l_append                := lookup_append
  l_zip_pairs             := lookup_zip_pairs
  l_app_head              := lookup_app_head
  l_app_args              := lookup_app_args
  l_apply_args            := lookup_apply_args
  l_fvar_range            := lookup_fvar_range
  l_mentions_p            := lookup_mentions_p
  l_bvars_below_p         := lookup_bvars_below_p
  l_instantiate           := lookup_instantiate
  l_instantiate_levels    := lookup_instantiate_levels
  l_open_body             := lookup_open_body
  l_abstract              := lookup_abstract
  l_empty_context         := lookup_empty_context
  l_scope_depth           := lookup_scope_depth
  l_scope_push            := lookup_scope_push
  l_close_pis             := lookup_close_pis
  l_env_lookup            := lookup_env_lookup
  l_lookup_kind           := lookup_lookup_kind
  l_constant_name         := lookup_constant_name
  l_constant_kind         := lookup_constant_kind
  l_constant_uparams      := lookup_constant_uparams
  l_constant_type         := lookup_constant_type
  l_max_auxes             := lookup_max_auxes
  l_nested_translate      := lookup_nested_translate
  l_param_scope           := lookup_param_scope
  l_strip_params          := lookup_strip_params
  l_original_bodies       := lookup_original_bodies
  l_original_ctor_bodies  := lookup_original_ctor_bodies
  l_translate_types       := lookup_translate_types
  l_translate_ctors       := lookup_translate_ctors
  l_translate_auxes       := lookup_translate_auxes
  l_aux_ctor_bodies       := lookup_aux_ctor_bodies
  l_map_list              := lookup_map_list
  l_walk                  := lookup_walk
  l_walk2                 := lookup_walk2
  l_occurrence            := lookup_occurrence
  l_block_and_aux_names   := lookup_block_and_aux_names
  l_aux_names             := lookup_aux_names
  l_find_aux              := lookup_find_aux
  l_aux_app               := lookup_aux_app
  l_make_auxes            := lookup_make_auxes
  l_make_aux_list         := lookup_make_aux_list
  l_nest_env              := lookup_nest_env
  l_aux_ctors             := lookup_aux_ctors
  l_fresh_aux_name        := lookup_fresh_aux_name
  l_aux_ctor_names        := lookup_aux_ctor_names
  l_taken_names           := lookup_taken_names
  l_all_aux_ctor_names    := lookup_all_aux_ctor_names
  l_translated_types      := lookup_translated_types
  l_translated_auxes      := lookup_translated_auxes
  l_close_ctors           := lookup_close_ctors
  l_body_pairs            := lookup_body_pairs
  l_map2                  := lookup_map2
  l_restore_open          := lookup_restore_open
  l_restore_app           := lookup_restore_app
  l_restore_node          := lookup_restore_node
  l_restore_closed        := lookup_restore_closed
  l_rec_k_name            := lookup_rec_k_name
  l_aux_of_type           := lookup_aux_of_type
  l_aux_of_ctor           := lookup_aux_of_ctor
  l_aux_ctor_of           := lookup_aux_ctor_of
  l_aux_rec_index         := lookup_aux_rec_index
  l_tr_auxes              := lookup_tr_auxes
  l_tr_p                  := lookup_tr_p
  l_tr_first              := lookup_tr_first
  l_tr_aux_names          := lookup_tr_aux_names
  l_check_nested_fresh    := lookup_check_nested_fresh
  l_finish_nested         := lookup_finish_nested
  l_original_view         := lookup_original_view
  l_original_type_infos   := lookup_original_type_infos
  l_original_ctor_infos   := lookup_original_ctor_infos
  l_ctor_specs            := lookup_ctor_specs
  l_check_original_ctors  := lookup_check_original_ctors
  l_check_bodies          := lookup_check_bodies
  l_restore_gens          := lookup_restore_gens
  l_restore_gen           := lookup_restore_gen
  l_restore_rules         := lookup_restore_rules
  inferSound            := fun hl => by rw [lookup_infer_none] at hl; cases hl
  ensureSortSound       := fun hl => by rw [lookup_ensure_sort_none] at hl; cases hl
  ctorParamsSound       := fun hl => by rw [lookup_ctor_params_none] at hl; cases hl
  blockAxiomsSound      := fun hl => by rw [lookup_block_axioms_none] at hl; cases hl
  stageTypesSound       := fun hl => by rw [lookup_stage_types_none] at hl; cases hl
  stageCtorsSound       := fun hl => by rw [lookup_stage_ctors_none] at hl; cases hl
  stageRecsSound        := fun hl => by rw [lookup_stage_recs_none] at hl; cases hl
  selfCheckSound        := fun hl => by rw [lookup_self_check_none] at hl; cases hl
  compareClaimsSound    := fun hl => by rw [lookup_compare_claims_none] at hl; cases hl
  recNameSound          := fun hl => by rw [lookup_rec_name_none] at hl; cases hl
  intDigitsSound        := fun hl => by rw [lookup_int_digits_none] at hl; cases hl
  typeNamesSound        := fun hl => by rw [lookup_type_names_none] at hl; cases hl
  ctorNamesOfTypesSound := fun hl => by rw [lookup_ctor_names_of_types_none] at hl; cases hl
  paramsAsLevelsSound   := fun hl => by rw [lookup_params_as_levels_none] at hl; cases hl
  headLevelsSound       := fun hl => by rw [lookup_head_levels_none] at hl; cases hl
  scopeCtxSound         := fun hl => by rw [lookup_scope_ctx_none] at hl; cases hl

/-! ### 4. Compact primitive, list, and accessor inversion lemmas -/

mutual
  private theorem valEq_true_eq : ∀ {a b : Val}, valEq a b = some true → a = b
    | Val.int x, Val.int y, h => by simp [valEq] at h; rw [h]
    | Val.int _, Val.con _ _, h => by simp [valEq] at h
    | Val.int _, Val.closure _ _ _, h => by simp [valEq] at h
    | Val.closure _ _ _, _, h => by simp [valEq] at h
    | Val.con _ _, Val.int _, h => by simp [valEq] at h
    | Val.con _ _, Val.closure _ _ _, h => by simp [valEq] at h
    | Val.con t1 a1, Val.con t2 a2, h => by
      simp only [valEq] at h
      split at h
      · cases h
      · rename_i hne
        have ht : t1 = t2 := by
          cases ht' : (t1 != t2)
          · simpa [bne] using ht'
          · simp [ht'] at hne
        subst ht
        rw [valListEq_true_eq h]

  private theorem valListEq_true_eq : ∀ {l1 l2 : List Val}, valListEq l1 l2 = some true → l1 = l2
    | [], [], _ => rfl
    | [], _ :: _, h => by simp [valListEq] at h
    | _ :: _, [], h => by simp [valListEq] at h
    | x :: xs, y :: ys, h => by
      simp only [valListEq] at h
      cases hxy : valEq x y with
      | none => rw [hxy] at h; cases h
      | some b =>
        cases b with
        | false => rw [hxy] at h; cases h
        | true =>
          rw [hxy] at h
          rw [valEq_true_eq hxy, valListEq_true_eq h]
end

mutual
  private theorem valEq_self_ne_false : ∀ (a : Val), valEq a a ≠ some false
    | Val.int _, h => by simp [valEq] at h
    | Val.closure _ _ _, h => by simp [valEq] at h
    | Val.con _ args, h => by
      simp only [valEq, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      exact valListEq_self_ne_false args h

  private theorem valListEq_self_ne_false : ∀ (l : List Val), valListEq l l ≠ some false
    | [], h => by simp [valListEq] at h
    | x :: xs, h => by
      simp only [valListEq] at h
      cases hxx : valEq x x with
      | none => rw [hxx] at h; cases h
      | some b =>
        cases b with
        | false => exact valEq_self_ne_false x hxx
        | true => rw [hxx] at h; exact valListEq_self_ne_false xs h
end

private theorem valEq_false_ne {a b : Val} (h : valEq a b = some false) : a ≠ b :=
  fun heq => by subst heq; exact valEq_self_ne_false a h

private theorem evalPrim_eq_true {a b : Val} (h : evalPrim "equal" [a, b] = Result.val (Val.con "True" [])) : a = b := by
  simp only [evalPrim] at h
  cases hve : valEq a b with
  | none => rw [hve] at h; cases h
  | some bv =>
    cases bv with
    | false => rw [hve] at h; simp [boolVal] at h
    | true => exact valEq_true_eq hve

private theorem evalPrim_eq_false {a b : Val} (h : evalPrim "equal" [a, b] = Result.val (Val.con "False" [])) : a ≠ b := by
  simp only [evalPrim] at h
  cases hve : valEq a b with
  | none => rw [hve] at h; cases h
  | some bv =>
    cases bv with
    | true => rw [hve] at h; simp [boolVal] at h
    | false => exact valEq_false_ne hve

private theorem evalPrim_int_eq_true {a b : Val} (h : evalPrim "=" [a, b] = Result.val (Val.con "True" [])) :
    ∃ x : Int, a = Val.int x ∧ b = Val.int x := by
  cases a <;> cases b <;> simp [evalPrim, boolVal, typeError] at h
  rename_i x y
  exact ⟨x, rfl, congrArg Val.int h.symm⟩

private theorem evalPrim_int_eq_false {a b : Val} (h : evalPrim "=" [a, b] = Result.val (Val.con "False" [])) :
    ∃ x y : Int, a = Val.int x ∧ b = Val.int y ∧ x ≠ y := by
  cases a <;> cases b <;> simp [evalPrim, boolVal, typeError] at h
  rename_i x y
  exact ⟨x, y, rfl, rfl, h⟩

private theorem evalPrim_lt_true {a b : Val} (h : evalPrim "<" [a, b] = Result.val (Val.con "True" [])) :
    ∃ x y : Int, a = Val.int x ∧ b = Val.int y ∧ x < y := by
  cases a <;> cases b <;> simp [evalPrim, boolVal, typeError] at h
  rename_i x y
  exact ⟨x, y, rfl, rfl, h⟩

private theorem evalPrim_lt_false {a b : Val} (h : evalPrim "<" [a, b] = Result.val (Val.con "False" [])) :
    ∃ x y : Int, a = Val.int x ∧ b = Val.int y ∧ ¬ (x < y) := by
  cases a <;> cases b <;> simp [evalPrim, boolVal, typeError] at h
  rename_i x y
  exact ⟨x, y, rfl, rfl, by omega⟩

private theorem evalPrim_add_inv {a b v : Val} (h : evalPrim "+" [a, b] = Result.val v) :
    ∃ x y : Int, a = Val.int x ∧ b = Val.int y ∧ v = Val.int (x + y) := by
  cases a <;> cases b <;> simp [evalPrim, typeError] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

private theorem evalPrim_sub_inv {a b v : Val} (h : evalPrim "-" [a, b] = Result.val v) :
    ∃ x y : Int, a = Val.int x ∧ b = Val.int y ∧ v = Val.int (x - y) := by
  cases a <;> cases b <;> simp [evalPrim, typeError] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

private theorem eval_not_inv {p : Prog} {b r : Val}
    (h : Eval p [("b", b)] fn_not.body (Result.val r)) :
    (b = Val.con "True" [] ∧ r = Val.con "False" []) ∨
    (b = Val.con "False" [] ∧ r = Val.con "True" []) := by
  rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
  rcases match_bool_inv hmb with ⟨rfl, hf⟩ | ⟨rfl, ht⟩
  · rcases eval_con_inv hf with ⟨vs, hvs, rfl⟩; obtain rfl := evalList_0 hvs; exact Or.inl ⟨rfl, rfl⟩
  · rcases eval_con_inv ht with ⟨vs, hvs, rfl⟩; obtain rfl := evalList_0 hvs; exact Or.inr ⟨rfl, rfl⟩

private theorem eval_int_lt_eq_inv {p : Prog} {S : NestSem p} (hp : NestProg p S) {a b r : Val}
    (h : Eval p [("a", a), ("b", b)] fn_int_lt_eq.body (Result.val r)) :
    ∃ x y : Int, a = Val.int x ∧ b = Val.int y ∧
      ((x ≤ y ∧ r = Val.con "True" []) ∨ (y < x ∧ r = Val.con "False" [])) := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hl, _, hb⟩
  rw [hp.l_not] at hl; injection hl with hd; subst hd
  rcases evalList_1 hvs with ⟨vlt, rfl, hvlt⟩
  rcases eval_prim_inv hvlt with ⟨vsp, hvsp, hpr⟩
  rcases evalList_2 hvsp with ⟨vb, va, rfl, hvb, hva⟩
  obtain rfl := eval_var_eq hvb rfl; obtain rfl := eval_var_eq hva rfl
  rcases eval_not_inv hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases evalPrim_lt_true hpr with ⟨y, x, rfl, rfl, hlt⟩
    exact ⟨x, y, rfl, rfl, Or.inr ⟨hlt, rfl⟩⟩
  · rcases evalPrim_lt_false hpr with ⟨y, x, rfl, rfl, hge⟩
    exact ⟨x, y, rfl, rfl, Or.inl ⟨by omega, rfl⟩⟩

private theorem eval_length_eq {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {xs : List Val} {v : Val}
    (h : Eval p [("xs", encodeList xs)] fn_length.body (Result.val v)) :
    v = Val.int (xs.length : Int) := by
  induction xs generalizing v with
  | nil =>
    rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; obtain rfl := eval_var_eq hvx rfl
    rcases match_con_inv hmx with ⟨a0, _, hl0, hb0⟩ | ⟨hne, _⟩
    · rcases a0 with _ | _
      · exact eval_int_inv hb0
      · cases hl0
    · exact False.elim (hne [] rfl rfl)
  | cons x rest ih =>
    rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; obtain rfl := eval_var_eq hvx rfl
    rcases match_con_inv hmx with ⟨a0, hbad, _, _⟩ | ⟨_, hmx2⟩
    · simp [encodeList] at hbad
    · rcases match_con_inv hmx2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
      · rcases a1 with _ | ⟨vh, _ | ⟨vt, _ | _⟩⟩ <;> try (cases hl1)
        simp only [encodeList] at heq
        injection heq with _ ha; injection ha with _ ha2; injection ha2 with hteq _
        subst hteq
        rcases eval_prim_inv hb1 with ⟨vsp, hvsp, hpr⟩
        rcases evalList_2 hvsp with ⟨v1, v2, rfl, hv1, hv2⟩
        obtain rfl := eval_int_inv hv1
        rcases eval_global_inv hv2 with ⟨vsl, dl, hvsl, hll, _, hbl⟩
        rw [hp.l_length] at hll; injection hll with hdl; subst hdl
        rcases evalList_1 hvsl with ⟨vr, rfl, hvr⟩; obtain rfl := eval_var_eq hvr rfl
        have hlen := ih hbl
        subst hlen
        rcases evalPrim_add_inv hpr with ⟨_, _, h1, h2, rfl⟩
        injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'
        simp [List.length_cons, Int.add_comm]
      · exact False.elim (hne [x, encodeList rest] rfl (by simp))

private theorem eval_append_eq {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {xs ys : List Val} {v : Val}
    (h : Eval p [("xs", encodeList xs), ("ys", encodeList ys)] fn_append.body (Result.val v)) :
    v = encodeList (xs ++ ys) := by
  induction xs generalizing v with
  | nil =>
    rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; obtain rfl := eval_var_eq hvx rfl
    rcases match_con_inv hmx with ⟨a0, _, hl0, hb0⟩ | ⟨hne, _⟩
    · rcases a0 with _ | _
      · exact (eval_var_eq hb0 rfl).symm
      · cases hl0
    · exact False.elim (hne [] rfl rfl)
  | cons x rest ih =>
    rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; obtain rfl := eval_var_eq hvx rfl
    rcases match_con_inv hmx with ⟨a0, hbad, _, _⟩ | ⟨_, hmx2⟩
    · simp [encodeList] at hbad
    · rcases match_con_inv hmx2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
      · rcases a1 with _ | ⟨vh, _ | ⟨vt, _ | _⟩⟩ <;> try (cases hl1)
        simp only [encodeList] at heq
        injection heq with _ ha; injection ha with hxh ha2; injection ha2 with hteq _
        subst hxh; subst hteq
        rcases eval_con_inv hb1 with ⟨vsc, hvsc, rfl⟩
        rcases evalList_2 hvsc with ⟨vx', vapp, rfl, hvx', hvapp⟩
        obtain rfl := eval_var_eq hvx' rfl
        rcases eval_global_inv hvapp with ⟨vsa, da, hvsa, hla, _, hba⟩
        rw [hp.l_append] at hla; injection hla with hda; subst hda
        rcases evalList_2 hvsa with ⟨vr, vy, rfl, hvr, hvy⟩
        obtain rfl := eval_var_eq hvr rfl; obtain rfl := eval_var_eq hvy rfl
        rw [ih hba]; rfl
      · exact False.elim (hne [x, encodeList rest] rfl (by simp))

private theorem eval_member_p_false {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {x : Val} {xs : List Val}
    (h : Eval p [("x", x), ("xs", encodeList xs)] fn_member_p.body (Result.val (Val.con "False" []))) :
    x ∉ xs := by
  induction xs with
  | nil => simp
  | cons y rest ih =>
    rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; obtain rfl := eval_var_eq hvx rfl
    rcases match_con_inv hmx with ⟨_, hbad, _, _⟩ | ⟨_, hmx2⟩
    · simp [encodeList] at hbad
    · rcases match_con_inv hmx2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
      · rcases a1 with _ | ⟨vh, _ | ⟨vt, _ | _⟩⟩ <;> try (cases hl1)
        simp only [encodeList] at heq
        injection heq with _ ha; injection ha with hyh ha2; injection ha2 with hteq _
        subst hyh; subst hteq
        rcases eval_matchE_inv hb1 with ⟨veq, hveq, hmeq⟩
        rcases eval_prim_inv hveq with ⟨vsp, hvsp, hpr⟩
        rcases evalList_2 hvsp with ⟨vx1, vh1, rfl, hvx1, hvh1⟩
        obtain rfl := eval_var_eq hvx1 rfl; obtain rfl := eval_var_eq hvh1 rfl
        rcases match_bool_inv hmeq with ⟨rfl, hT⟩ | ⟨rfl, hF⟩
        · rcases eval_con_inv hT with ⟨_, _, hbad⟩; simp at hbad
        · have hne_xy := evalPrim_eq_false hpr
          rcases eval_global_inv hF with ⟨vsm, dm, hvsm, hlm, _, hbm⟩
          rw [hp.l_member_p] at hlm; injection hlm with hdm; subst hdm
          rcases evalList_2 hvsm with ⟨vx2, vt2, rfl, hvx2, hvt2⟩
          obtain rfl := eval_var_eq hvx2 rfl; obtain rfl := eval_var_eq hvt2 rfl
          have hnot := ih hbm
          intro hmem; cases hmem with | head => exact hne_xy rfl | tail _ hm => exact hnot hm
      · exact False.elim (hne [y, encodeList rest] rfl (by simp))

private theorem eval_all_p_true {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {cl : Val} {xs : List Val}
    (h : Eval p [("p", cl), ("xs", encodeList xs)] fn_all_p.body (Result.val (Val.con "True" []))) :
    ∀ x ∈ xs, ∃ ps body cenv, cl = Val.closure ps body cenv ∧ ps.length = 1 ∧
      Eval p (List.zip ps [x] ++ cenv) body (Result.val (Val.con "True" [])) := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y rest ih =>
    rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; obtain rfl := eval_var_eq hvx rfl
    rcases match_con_inv hmx with ⟨_, hbad, _, _⟩ | ⟨_, hmx2⟩
    · simp [encodeList] at hbad
    · rcases match_con_inv hmx2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
      · rcases a1 with _ | ⟨vh, _ | ⟨vt, _ | _⟩⟩ <;> try (cases hl1)
        simp only [encodeList] at heq
        injection heq with _ ha; injection ha with hyh ha2; injection ha2 with hteq _
        subst hyh; subst hteq
        rcases eval_matchE_inv hb1 with ⟨vc, hvc, hmc⟩
        rcases match_bool_inv hmc with ⟨rfl, hT⟩ | ⟨rfl, hF⟩
        · rcases eval_call_inv hvc with ⟨ps, body, cenv, vs, hfn, hvs, hplen, hcb⟩
          obtain hcleq := eval_var_eq hfn rfl
          rcases evalList_1 hvs with ⟨vx1, rfl, hvx1⟩; obtain rfl := eval_var_eq hvx1 rfl
          rcases eval_global_inv hT with ⟨vsa, da, hvsa, hla, _, hba⟩
          rw [hp.l_all_p] at hla; injection hla with hda; subst hda
          rcases evalList_2 hvsa with ⟨vp2, vr2, rfl, hvp2, hvr2⟩
          obtain rfl := eval_var_eq hvp2 rfl; obtain rfl := eval_var_eq hvr2 rfl
          intro x hx
          cases hx with
          | head => exact ⟨ps, body, cenv, hcleq, hplen, hcb⟩
          | tail _ hm => exact ih hba x hm
        · rcases eval_con_inv hF with ⟨_, _, hbad⟩; simp at hbad
      · exact False.elim (hne [y, encodeList rest] rfl (by simp))

private theorem eval_map_list_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {cl : Val} {xs : List Val} {v : Val}
    (h : Eval p [("f", cl), ("xs", encodeList xs)] fn_map_list.body (Result.val v)) :
    ∃ ys : List Val, v = encodeList ys ∧ ys.length = xs.length ∧
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
        ∃ ps body cenv, cl = Val.closure ps body cenv ∧ ps.length = 1 ∧
          Eval p (List.zip ps [xs[i]] ++ cenv) body (Result.val ys[i]) := by
  induction xs generalizing v with
  | nil =>
    rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; obtain rfl := eval_var_eq hvx rfl
    rcases match_con_inv hmx with ⟨a0, _, hl0, hb0⟩ | ⟨hne, _⟩
    · rcases a0 with _ | _
      · rcases eval_con_inv hb0 with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
        exact ⟨[], rfl, rfl, fun i hx => False.elim (Nat.not_lt_zero i hx)⟩
      · cases hl0
    · exact False.elim (hne [] rfl rfl)
  | cons x rest ih =>
    rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; obtain rfl := eval_var_eq hvx rfl
    rcases match_con_inv hmx with ⟨_, hbad, _, _⟩ | ⟨_, hmx2⟩
    · simp [encodeList] at hbad
    · rcases match_con_inv hmx2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
      · rcases a1 with _ | ⟨vh, _ | ⟨vt, _ | _⟩⟩ <;> try (cases hl1)
        simp only [encodeList] at heq
        injection heq with _ ha; injection ha with hxh ha2; injection ha2 with hteq _
        subst hxh; subst hteq
        rcases eval_con_inv hb1 with ⟨vsc, hvsc, rfl⟩
        rcases evalList_2 hvsc with ⟨vy, vrest, rfl, hvy, hvrest⟩
        rcases eval_call_inv hvy with ⟨ps, body, cenv, vs, hfn, hvs, hplen, hcb⟩
        obtain hcleq := eval_var_eq hfn rfl
        rcases evalList_1 hvs with ⟨vx1, rfl, hvx1⟩; obtain rfl := eval_var_eq hvx1 rfl
        rcases eval_global_inv hvrest with ⟨vsm, dm, hvsm, hlm, _, hbm⟩
        rw [hp.l_map_list] at hlm; injection hlm with hdm; subst hdm
        rcases evalList_2 hvsm with ⟨vf2, vr2, rfl, hvf2, hvr2⟩
        obtain rfl := eval_var_eq hvf2 rfl; obtain rfl := eval_var_eq hvr2 rfl
        rcases ih hbm with ⟨ys, rfl, hlen, hall⟩
        refine ⟨vy :: ys, rfl, by simp [hlen], fun i hx hy => ?_⟩
        cases i with
        | zero => exact ⟨ps, body, cenv, hcleq, hplen, hcb⟩
        | succ j => exact hall j (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
      · exact False.elim (hne [x, encodeList rest] rfl (by simp))

private theorem eval_nth_eq {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {xs : List Val} {i : Nat} {v : Val}
    (h : Eval p [("xs", encodeList xs), ("i", Val.int i)] fn_nth.body (Result.val v)) :
    ∃ (hi : i < xs.length), v = xs[i] := by
  induction xs generalizing i v with
  | nil =>
    rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; obtain rfl := eval_var_eq hvx rfl
    rcases match_con_inv hmx with ⟨_, hbad, _, _⟩ | ⟨_, hnil⟩
    · simp [encodeList] at hbad
    · cases hnil
  | cons x rest ih =>
    rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩; obtain rfl := eval_var_eq hvx rfl
    rcases match_con_inv hmx with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
    · rcases a1 with _ | ⟨vh, _ | ⟨vt, _ | _⟩⟩ <;> try (cases hl1)
      simp only [encodeList] at heq
      injection heq with _ ha; injection ha with hxh ha2; injection ha2 with hteq _
      subst hxh; subst hteq
      rcases eval_matchE_inv hb1 with ⟨veq, hveq, hmeq⟩
      rcases eval_prim_inv hveq with ⟨vsp, hvsp, hpr⟩
      rcases evalList_2 hvsp with ⟨vi, v0, rfl, hvi, hv0⟩
      obtain rfl := eval_var_eq hvi rfl; obtain rfl := eval_int_inv hv0
      rcases match_bool_inv hmeq with ⟨rfl, hT⟩ | ⟨rfl, hF⟩
      · rcases evalPrim_int_eq_true hpr with ⟨z, h1, h2⟩
        injection h1 with h1'; injection h2 with h2'
        have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨Nat.zero_lt_succ _, (eval_var_eq hT rfl).symm⟩
      · rcases evalPrim_int_eq_false hpr with ⟨z1, z2, h1, h2, hne0⟩
        injection h1 with h1'; injection h2 with h2'
        cases i with
        | zero => omega
        | succ j =>
          rcases eval_global_inv hF with ⟨vsn, dn, hvsn, hln, _, hbn⟩
          rw [hp.l_nth] at hln; injection hln with hdn; subst hdn
          rcases evalList_2 hvsn with ⟨vr, vm, rfl, hvr, hvm⟩
          obtain rfl := eval_var_eq hvr rfl
          rcases eval_prim_inv hvm with ⟨vss, hvss, hprs⟩
          rcases evalList_2 hvss with ⟨vi2, v1, rfl, hvi2, hv1⟩
          obtain rfl := eval_var_eq hvi2 rfl; obtain rfl := eval_int_inv hv1
          rcases evalPrim_sub_inv hprs with ⟨_, _, hs1, hs2, rfl⟩
          injection hs1 with hs1'; injection hs2 with hs2'; subst hs1'; subst hs2'
          have hsub : ((j + 1 : Nat) : Int) - 1 = (j : Int) := by omega
          rw [hsub] at hbn
          rcases ih hbn with ⟨hj, rfl⟩
          exact ⟨Nat.succ_lt_succ hj, rfl⟩
    · exact False.elim (hne [x, encodeList rest] rfl (by simp))

private theorem eval_tr_auxes_inv {sp origs auxes types bodies v : Val}
    (h : Eval p [("tr", Val.con "Translation" [sp, origs, auxes, types, bodies])] fn_tr_auxes.body (Result.val v)) :
    v = auxes := by
  rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩; obtain rfl := eval_var_eq hvt rfl
  rcases match_con_inv hmt with ⟨a, heq, hl, hb⟩ | ⟨hne, _⟩
  · rcases a with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩ <;> try (cases hl)
    injection heq with _ ha; injection ha with _ ha; injection ha with _ ha; injection ha with h3 _
    subst h3; exact (eval_var_eq hb rfl).symm
  · exact False.elim (hne [sp, origs, auxes, types, bodies] rfl rfl)

private theorem eval_tr_first_inv {sp n0 ty0 cs0 rest auxes types bodies v : Val}
    (h : Eval p [("tr", Val.con "Translation" [sp, Val.con "Cons" [Val.con "IndType" [n0, ty0, cs0], rest], auxes, types, bodies])]
      fn_tr_first.body (Result.val v)) :
    v = n0 := by
  rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩; obtain rfl := eval_var_eq hvt rfl
  rcases match_con_inv hmt with ⟨a, heq, hl, hb⟩ | ⟨hne, _⟩
  · rcases a with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩ <;> try (cases hl)
    injection heq with _ ha; injection ha with _ ha; injection ha with h2 _; subst h2
    rcases eval_matchE_inv hb with ⟨vo, hvo, hmo⟩; obtain rfl := eval_var_eq hvo rfl
    rcases match_con_inv hmo with ⟨ao, ho, hlo, hbo⟩ | ⟨hne2, _⟩
    · rcases ao with _ | ⟨ao1, _ | ⟨ao2, _ | _⟩⟩ <;> try (cases hlo)
      injection ho with _ hoa; injection hoa with h1 _; subst h1
      rcases eval_matchE_inv hbo with ⟨vi, hvi, hmi⟩; obtain rfl := eval_var_eq hvi rfl
      rcases match_con_inv hmi with ⟨ai, hi, hli, hbi⟩ | ⟨hne3, _⟩
      · rcases ai with _ | ⟨ai1, _ | ⟨ai2, _ | ⟨ai3, _ | _⟩⟩⟩ <;> try (cases hli)
        injection hi with _ hia; injection hia with hn _; subst hn
        exact (eval_var_eq hbi rfl).symm
      · exact False.elim (hne3 [n0, ty0, cs0] rfl rfl)
    · exact False.elim (hne2 [Val.con "IndType" [n0, ty0, cs0], rest] rfl rfl)
  · exact False.elim (hne _ rfl rfl)

private theorem eval_rec_k_name_inv {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {first : Val} {k : Int} {v : Val}
    (h : Eval p [("first", first), ("k", Val.int k)] fn_rec_k_name.body (Result.val v)) :
    ∃ ds ap, S.IntDigits k ds ∧
      Eval p [("xs", encodeList [Val.int 114, Val.int 101, Val.int 99, Val.int 95]), ("ys", ds)]
        fn_append.body (Result.val ap) ∧
      v = Val.con "Str" [first, ap] := by
  rcases eval_con_inv h with ⟨vs, hvs, rfl⟩
  rcases evalList_2 hvs with ⟨vf, vap, rfl, hvf, hvap⟩
  obtain rfl := eval_var_eq hvf rfl
  rcases eval_global_inv hvap with ⟨vsa, da, hvsa, hla, _, hba⟩
  rw [hp.l_append] at hla; injection hla with hda; subst hda
  rcases evalList_2 hvsa with ⟨vpfx, vds, rfl, hvpfx, hvds⟩
  -- Evaluate the constant string "rec_" = [114, 101, 99, 95]
  have hpfx : vpfx = encodeList [Val.int 114, Val.int 101, Val.int 99, Val.int 95] := by
    rcases eval_con_inv hvpfx with ⟨vs1, hvs1, rfl⟩
    rcases evalList_2 hvs1 with ⟨c1, r1, rfl, hc1, hr1⟩; obtain rfl := eval_int_inv hc1
    rcases eval_con_inv hr1 with ⟨vs2, hvs2, rfl⟩
    rcases evalList_2 hvs2 with ⟨c2, r2, rfl, hc2, hr2⟩; obtain rfl := eval_int_inv hc2
    rcases eval_con_inv hr2 with ⟨vs3, hvs3, rfl⟩
    rcases evalList_2 hvs3 with ⟨c3, r3, rfl, hc3, hr3⟩; obtain rfl := eval_int_inv hc3
    rcases eval_con_inv hr3 with ⟨vs4, hvs4, rfl⟩
    rcases evalList_2 hvs4 with ⟨c4, r4, rfl, hc4, hr4⟩; obtain rfl := eval_int_inv hc4
    rcases eval_con_inv hr4 with ⟨vs5, hvs5, rfl⟩; obtain rfl := evalList_0 hvs5; rfl
  subst hpfx
  rcases eval_global_inv hvds with ⟨vsd, dd, hvsd, hld, hlend, hbd⟩
  rcases evalList_1 hvsd with ⟨vk, rfl, hvk⟩; obtain rfl := eval_var_eq hvk rfl
  exact ⟨vds, vap, hp.intDigitsSound hld hlend hbd, hba, rfl⟩

/-! ### 5. O-NEST-1 Parameter Opening (`param-scope`, `strip-params`, `original-bodies`) -/

/-- `param-scope` opens `p - i` manifest `Pi` binders starting from depth `i`. -/
inductive ParamScopeSpec (p : Prog) : Val → Val → Int → Int → Val → Prop where
  | done (s ty k : Val) (i : Int) (hk : k = Val.int i) :
      ParamScopeSpec p s ty i i s
  | step (s ty d b s1 b1 s' : Val) (i np : Int) :
      i ≠ np →
      ty = Val.con "Pi" [d, b] →
      Eval p [("s", s), ("entry", Val.con "LocalDecl" [d])] fn_scope_push.body (Result.val s1) →
      Eval p [("body", b), ("k", Val.int i)] fn_open_body.body (Result.val b1) →
      ParamScopeSpec p s1 b1 (i + 1) np s' →
      ParamScopeSpec p s ty i np s'

/-- `strip-params` instantiates `vals.length` manifest `Pi` binders with `vals`. -/
inductive StripParamsSpec (p : Prog) : Val → List Val → Val → Prop where
  | nil (e : Val) : StripParamsSpec p e [] e
  | cons (d b v b1 res : Val) (rest : List Val) :
      Eval p [("body", b), ("v", v)] fn_instantiate.body (Result.val b1) →
      StripParamsSpec p b1 rest res →
      StripParamsSpec p (Val.con "Pi" [d, b]) (v :: rest) res

private theorem evalN_param_scope_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    (n : Nat) {s ty s' : Val} {i np : Int}
    (h : EvalN p n [("s", s), ("ty", ty), ("i", Val.int i), ("p", Val.int np)]
      fn_param_scope.body (Result.val (Val.con "Some" [s']))) :
    ParamScopeSpec p s ty i np s' := by
  induction n using Nat.strongRecOn generalizing s ty i s' with
  | ind n ih =>
    rcases evalN_matchE_inv h with ⟨m, veq, rfl, hveq, hmeq⟩
    rcases evalN_prim_inv hveq with ⟨_, vsp, rfl, hvsp, hpr⟩
    rcases evalListN_2 hvsp with ⟨_, _, vi, vnp, _, _, rfl, hvi, hvnp⟩
    obtain rfl := evalN_var_eq hvi rfl; obtain rfl := evalN_var_eq hvnp rfl
    rcases matchN_bool_inv hmeq with ⟨m1, hm1, ⟨rfl, hT⟩ | ⟨rfl, hF⟩⟩
    · rcases evalPrim_int_eq_true hpr with ⟨z, h1, h2⟩
      injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'
      rcases evalN_con_inv hT with ⟨_, vss, _, hvss, hseq⟩
      rcases evalListN_1 hvss with ⟨_, vs0, _, rfl, hvs0⟩
      obtain rfl := evalN_var_eq hvs0 rfl
      injection hseq with _ hsa; injection hsa with hs' _; subst hs'
      exact ParamScopeSpec.done s' ty (Val.int np) np rfl
    · rcases evalPrim_int_eq_false hpr with ⟨z1, z2, h1, h2, hne⟩
      injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'
      rcases evalN_matchE_inv hF with ⟨m2, vty, rfl, hvty, hmty⟩
      obtain rfl := evalN_var_eq hvty rfl
      rcases matchN_con_inv hmty with ⟨m3, a, rfl, rfl, hl, hb⟩ | ⟨_, rfl, _, hmdef⟩
      · rcases a with _ | ⟨d, _ | ⟨b, _ | _⟩⟩ <;> try (cases hl)
        rcases evalN_global_inv hb with ⟨m4, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
        rw [hp.l_param_scope] at hlg; injection hlg with hdg; subst hdg
        rcases evalListN_4 hvsg with ⟨_, _, _, _, vs1, vb1, vi1, vp1, _, _, _, _, rfl, hvs1, hvb1, hvi1, hvp1⟩
        obtain rfl := evalN_var_eq hvp1 rfl
        rcases evalN_prim_inv hvi1 with ⟨_, vsa, _, hvsa, hpra⟩
        rcases evalListN_2 hvsa with ⟨_, _, vii, v1, _, _, rfl, hvii, hv1⟩
        obtain rfl := evalN_var_eq hvii rfl; obtain rfl := evalN_int_inv hv1
        rcases evalPrim_add_inv hpra with ⟨_, _, ha1, ha2, rfl⟩
        injection ha1 with ha1'; injection ha2 with ha2'; subst ha1'; subst ha2'
        rcases evalN_global_inv hvs1 with ⟨_, vspu, dpu, _, hvspu, hlpu, _, hbpu⟩
        rw [hp.l_scope_push] at hlpu; injection hlpu with hdpu; subst hdpu
        rcases evalListN_2 hvspu with ⟨_, _, vs0, vld, _, _, rfl, hvs0, hvld⟩
        obtain rfl := evalN_var_eq hvs0 rfl
        rcases evalN_con_inv hvld with ⟨_, vsd, _, hvsd, rfl⟩
        rcases evalListN_1 hvsd with ⟨_, vd0, _, rfl, hvd0⟩; obtain rfl := evalN_var_eq hvd0 rfl
        rcases evalN_global_inv hvb1 with ⟨_, vsop, dop, _, hvsop, hlop, _, hbop⟩
        rw [hp.l_open_body] at hlop; injection hlop with hdop; subst hdop
        rcases evalListN_2 hvsop with ⟨_, _, vb0, vi0, _, _, rfl, hvb0, hvi0⟩
        obtain rfl := evalN_var_eq hvb0 rfl; obtain rfl := evalN_var_eq hvi0 rfl
        exact ParamScopeSpec.step s (Val.con "Pi" [d, b]) d b vs1 vb1 s' i np hne rfl
          (evalN_to_eval hbpu) (evalN_to_eval hbop) (ih m4 (by omega) hbg)
      · rcases matchN_default_inv hmdef with ⟨_, _, hnone⟩
        rcases evalN_con_inv hnone with ⟨_, _, _, _, hbad⟩; simp at hbad

private theorem eval_strip_params_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {e res : Val} {vals : List Val}
    (h : Eval p [("e", e), ("vals", encodeList vals)] fn_strip_params.body (Result.val (Val.con "Some" [res]))) :
    StripParamsSpec p e vals res := by
  induction vals generalizing e with
  | nil =>
    rcases eval_matchE_inv h with ⟨vv, hvv, hmv⟩; obtain rfl := eval_var_eq hvv rfl
    rcases match_con_inv hmv with ⟨a0, _, hl0, hb0⟩ | ⟨hne, _⟩
    · rcases a0 with _ | _
      · rcases eval_con_inv hb0 with ⟨vss, hvss, hseq⟩
        rcases evalList_1 hvss with ⟨ve0, rfl, hve0⟩; obtain rfl := eval_var_eq hve0 rfl
        injection hseq with _ hsa; injection hsa with heq _; subst heq
        exact StripParamsSpec.nil res
      · cases hl0
    · exact False.elim (hne [] rfl rfl)
  | cons v rest ih =>
    rcases eval_matchE_inv h with ⟨vv, hvv, hmv⟩; obtain rfl := eval_var_eq hvv rfl
    rcases match_con_inv hmv with ⟨_, hbad, _, _⟩ | ⟨_, hmv2⟩
    · simp [encodeList] at hbad
    · rcases match_con_inv hmv2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
      · rcases a1 with _ | ⟨vv1, _ | ⟨vr1, _ | _⟩⟩ <;> try (cases hl1)
        simp only [encodeList] at heq
        injection heq with _ ha; injection ha with hv1 ha2; injection ha2 with hr1 _
        subst hv1; subst hr1
        rcases eval_matchE_inv hb1 with ⟨ve, hve, hme⟩; obtain rfl := eval_var_eq hve rfl
        rcases match_con_inv hme with ⟨ap, rfl, hlp, hbp⟩ | ⟨_, hmd⟩
        · rcases ap with _ | ⟨d, _ | ⟨b, _ | _⟩⟩ <;> try (cases hlp)
          rcases eval_global_inv hbp with ⟨vsg, dg, hvsg, hlg, _, hbg⟩
          rw [hp.l_strip_params] at hlg; injection hlg with hdg; subst hdg
          rcases evalList_2 hvsg with ⟨vb1, vr2, rfl, hvb1, hvr2⟩
          obtain rfl := eval_var_eq hvr2 rfl
          rcases eval_global_inv hvb1 with ⟨vsi, di, hvsi, hli, _, hbi⟩
          rw [hp.l_instantiate] at hli; injection hli with hdi; subst hdi
          rcases evalList_2 hvsi with ⟨vb0, vv0, rfl, hvb0, hvv0⟩
          obtain rfl := eval_var_eq hvb0 rfl; obtain rfl := eval_var_eq hvv0 rfl
          exact StripParamsSpec.cons d b v vb1 res rest hbi (ih hbg)
        · rcases eval_con_inv (match_default_inv hmd) with ⟨_, _, hbad⟩; simp at hbad
      · exact False.elim (hne [v, encodeList rest] rfl (by simp))

private theorem eval_original_ctor_bodies_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {csL : List Val} {pv res : Val}
    (h : Eval p [("cs", encodeList csL), ("p", pv)] fn_original_ctor_bodies.body (Result.val (Val.con "Some" [res]))) :
    ∃ bsL : List Val, res = encodeList bsL ∧ bsL.length = csL.length ∧
      ∀ (i : Nat) (hc : i < csL.length) (hb : i < bsL.length),
        ∃ n ty b fvs, csL[i] = Val.con "IndCtor" [n, ty] ∧
          bsL[i] = Val.con "MkPair" [n, b] ∧
          Eval p [("lo", Val.int 0), ("hi", pv)] fn_fvar_range.body (Result.val fvs) ∧
          Eval p [("e", ty), ("vals", fvs)] fn_strip_params.body (Result.val (Val.con "Some" [b])) := by
  induction csL generalizing res with
  | nil =>
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; obtain rfl := eval_var_eq hvc rfl
    rcases match_con_inv hmc with ⟨a0, _, hl0, hb0⟩ | ⟨hne, _⟩
    · rcases a0 with _ | _
      · rcases eval_con_inv hb0 with ⟨vss, hvss, hseq⟩
        rcases evalList_1 hvss with ⟨vn, rfl, hvn⟩
        rcases eval_con_inv hvn with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
        injection hseq with _ hsa; injection hsa with heq _; subst heq
        exact ⟨[], rfl, rfl, fun i hc => False.elim (Nat.not_lt_zero i hc)⟩
      · cases hl0
    · exact False.elim (hne [] rfl rfl)
  | cons c rest ih =>
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; obtain rfl := eval_var_eq hvc rfl
    rcases match_con_inv hmc with ⟨_, hbad, _, _⟩ | ⟨_, hmc2⟩
    · simp [encodeList] at hbad
    · rcases match_con_inv hmc2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
      · rcases a1 with _ | ⟨vc1, _ | ⟨vr1, _ | _⟩⟩ <;> try (cases hl1)
        simp only [encodeList] at heq
        injection heq with _ ha; injection ha with hc1 ha2; injection ha2 with hr1 _
        subst hc1; subst hr1
        rcases eval_matchE_inv hb1 with ⟨vc', hvc', hmc'⟩; obtain rfl := eval_var_eq hvc' rfl
        rcases match_con_inv hmc' with ⟨ai, rfl, hli, hbi⟩ | ⟨_, hnil⟩
        · rcases ai with _ | ⟨cn, _ | ⟨cty, _ | _⟩⟩ <;> try (cases hli)
          rcases eval_matchE_inv hbi with ⟨vsp, hvsp, hmsp⟩
          rcases eval_global_inv hvsp with ⟨vssp, dsp, hvssp, hlsp, _, hbsp⟩
          rw [hp.l_strip_params] at hlsp; injection hlsp with hdsp; subst hdsp
          rcases evalList_2 hvssp with ⟨vty0, vfvs, rfl, hvty0, hvfvs⟩
          obtain rfl := eval_var_eq hvty0 rfl
          rcases eval_global_inv hvfvs with ⟨vsfv, dfv, hvsfv, hlfv, _, hbfv⟩
          rw [hp.l_fvar_range] at hlfv; injection hlfv with hdfv; subst hdfv
          rcases evalList_2 hvsfv with ⟨v0, vp0, rfl, hv0, hvp0⟩
          obtain rfl := eval_int_inv hv0; obtain rfl := eval_var_eq hvp0 rfl
          rcases match_con_inv hmsp with ⟨_, rfl, _, hnone⟩ | ⟨_, hmsp2⟩
          · rcases eval_con_inv hnone with ⟨_, _, hbad⟩; simp at hbad
          · rcases match_con_inv hmsp2 with ⟨as1, rfl, hls1, hbs1⟩ | ⟨_, hnil2⟩
            · rcases as1 with _ | ⟨b, _ | _⟩ <;> try (cases hls1)
              rcases eval_matchE_inv hbs1 with ⟨vm, hvm, hmm⟩
              rcases eval_global_inv hvm with ⟨vsm, dm, hvsm, hlm, _, hbm⟩
              rw [hp.l_original_ctor_bodies] at hlm; injection hlm with hdm; subst hdm
              rcases evalList_2 hvsm with ⟨vr2, vp2, rfl, hvr2, hvp2⟩
              obtain rfl := eval_var_eq hvr2 rfl; obtain rfl := eval_var_eq hvp2 rfl
              rcases match_con_inv hmm with ⟨_, rfl, _, hnone2⟩ | ⟨_, hmm2⟩
              · rcases eval_con_inv hnone2 with ⟨_, _, hbad⟩; simp at hbad
              · rcases match_con_inv hmm2 with ⟨am, rfl, hlm2, hbm2⟩ | ⟨_, hnil3⟩
                · rcases am with _ | ⟨more, _ | _⟩ <;> try (cases hlm2)
                  rcases eval_con_inv hbm2 with ⟨vsr, hvsr, hseq⟩
                  rcases evalList_1 hvsr with ⟨vc2, rfl, hvc2⟩
                  rcases eval_con_inv hvc2 with ⟨vsc2, hvsc2, rfl⟩
                  rcases evalList_2 hvsc2 with ⟨vpr, vmr, rfl, hvpr, hvmr⟩
                  obtain rfl := eval_var_eq hvmr rfl
                  rcases eval_con_inv hvpr with ⟨vspr, hvspr, rfl⟩
                  rcases evalList_2 hvspr with ⟨vn0, vb0, rfl, hvn0, hvb0⟩
                  obtain rfl := eval_var_eq hvn0 rfl; obtain rfl := eval_var_eq hvb0 rfl
                  injection hseq with _ hsa; injection hsa with hres _; subst hres
                  rcases ih hbm with ⟨bsL, rfl, hlen, hall⟩
                  refine ⟨Val.con "MkPair" [cn, b] :: bsL, rfl, by simp [hlen], fun i hc hb => ?_⟩
                  cases i with
                  | zero => exact ⟨cn, cty, b, vfvs, rfl, rfl, hbfv, hbsp⟩
                  | succ j => exact hall j (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ hb)
                · cases hnil3
            · cases hnil2
        · cases hnil
      · exact False.elim (hne [c, encodeList rest] rfl (by simp))

/-- **O-NEST-1 (Theorem 1 — Parameter Opening Soundness):**
    1. `param-scope` opens `p - i` manifest `Pi` binders into the parameter scope;
    2. `strip-params` instantiates `|vals|` manifest `Pi` binders with `vals`;
    3. `original-bodies` opens `p` manifest `Pi` binders of every constructor of every type in `types`. -/
theorem O_NEST_1_param_opening_sound {p : Prog} {S : NestSem p} (hp : NestProg p S) :
    (∀ {s ty s' : Val} {i np : Int},
      Eval p [("s", s), ("ty", ty), ("i", Val.int i), ("p", Val.int np)]
        fn_param_scope.body (Result.val (Val.con "Some" [s'])) →
      ParamScopeSpec p s ty i np s') ∧
    (∀ {e res : Val} {vals : List Val},
      Eval p [("e", e), ("vals", encodeList vals)]
        fn_strip_params.body (Result.val (Val.con "Some" [res])) →
      StripParamsSpec p e vals res) ∧
    (∀ {tsL : List Val} {pv res : Val},
      Eval p [("types", encodeList tsL), ("p", pv)]
        fn_original_bodies.body (Result.val (Val.con "Some" [res])) →
      ∃ origsL : List Val, res = encodeList origsL ∧ origsL.length = tsL.length ∧
        ∀ (i : Nat) (ht : i < tsL.length) (ho : i < origsL.length),
          ∃ n ty cs bsL, tsL[i] = Val.con "IndType" [n, ty, cs] ∧
            origsL[i] = encodeList bsL ∧
            Eval p [("cs", cs), ("p", pv)] fn_original_ctor_bodies.body (Result.val (Val.con "Some" [encodeList bsL]))) := by
  refine ⟨fun h => ?_, fun h => eval_strip_params_sound hp h, fun {tsL pv res} h => ?_⟩
  · rcases eval_to_evalN h with ⟨n, hn⟩; exact evalN_param_scope_sound hp n hn
  · induction tsL generalizing res with
    | nil =>
      rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩; obtain rfl := eval_var_eq hvt rfl
      rcases match_con_inv hmt with ⟨a0, _, hl0, hb0⟩ | ⟨hne, _⟩
      · rcases a0 with _ | _
        · rcases eval_con_inv hb0 with ⟨vss, hvss, hseq⟩
          rcases evalList_1 hvss with ⟨vn, rfl, hvn⟩
          rcases eval_con_inv hvn with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
          injection hseq with _ hsa; injection hsa with heq _; subst heq
          exact ⟨[], rfl, rfl, fun i ht => False.elim (Nat.not_lt_zero i ht)⟩
        · cases hl0
      · exact False.elim (hne [] rfl rfl)
    | cons t rest ih =>
      rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩; obtain rfl := eval_var_eq hvt rfl
      rcases match_con_inv hmt with ⟨_, hbad, _, _⟩ | ⟨_, hmt2⟩
      · simp [encodeList] at hbad
      · rcases match_con_inv hmt2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
        · rcases a1 with _ | ⟨vt1, _ | ⟨vr1, _ | _⟩⟩ <;> try (cases hl1)
          simp only [encodeList] at heq
          injection heq with _ ha; injection ha with ht1 ha2; injection ha2 with hr1 _
          subst ht1; subst hr1
          rcases eval_matchE_inv hb1 with ⟨vt', hvt', hmt'⟩; obtain rfl := eval_var_eq hvt' rfl
          rcases match_con_inv hmt' with ⟨ai, rfl, hli, hbi⟩ | ⟨_, hnil⟩
          · rcases ai with _ | ⟨tn, _ | ⟨tty, _ | ⟨tcs, _ | _⟩⟩⟩ <;> try (cases hli)
            rcases eval_matchE_inv hbi with ⟨vbs, hvbs, hmbs⟩
            rcases eval_global_inv hvbs with ⟨vsb, db, hvsb, hlb, _, hbb⟩
            rw [hp.l_original_ctor_bodies] at hlb; injection hlb with hdb; subst hdb
            rcases evalList_2 hvsb with ⟨vcs0, vp0, rfl, hvcs0, hvp0⟩
            obtain rfl := eval_var_eq hvcs0 rfl; obtain rfl := eval_var_eq hvp0 rfl
            rcases match_con_inv hmbs with ⟨_, rfl, _, hnone⟩ | ⟨_, hmbs2⟩
            · rcases eval_con_inv hnone with ⟨_, _, hbad⟩; simp at hbad
            · rcases match_con_inv hmbs2 with ⟨as1, rfl, hls1, hbs1⟩ | ⟨_, hnil2⟩
              · rcases as1 with _ | ⟨bs, _ | _⟩ <;> try (cases hls1)
                -- Extract `bs = encodeList bsL` from `hbb`
                have hbs_list : ∃ bsL, bs = encodeList bsL := by
                  have aux : ∀ n0 {cs0 bs0 : Val},
                      EvalN p n0 [("cs", cs0), ("p", pv)] fn_original_ctor_bodies.body (Result.val (Val.con "Some" [bs0])) →
                      ∃ l, bs0 = encodeList l := by
                    intro n0; induction n0 using Nat.strongRecOn with
                    | ind n0 ih0 =>
                      intro cs0 bs0 h0
                      rcases evalN_matchE_inv h0 with ⟨_, v0, rfl, hv0, hm0⟩; obtain rfl := evalN_var_eq hv0 rfl
                      rcases matchN_con_inv hm0 with ⟨_, a0, rfl, rfl, hl0, hb0⟩ | ⟨_, rfl, _, hm0'⟩
                      · rcases a0 with _ | _
                        · rcases evalN_con_inv hb0 with ⟨_, vss, _, hvss, hseq⟩
                          rcases evalListN_1 hvss with ⟨_, vn, _, rfl, hvn⟩
                          rcases evalN_con_inv hvn with ⟨_, vsn, _, hvsn, rfl⟩; obtain rfl := evalListN_0 hvsn
                          injection hseq with _ hsa; injection hsa with heq _; subst heq; exact ⟨[], rfl⟩
                        · cases hl0
                      · rcases matchN_con_inv hm0' with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil⟩
                        · rcases a1 with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try (cases hl1)
                          rcases evalN_matchE_inv hb1 with ⟨_, _, rfl, _, hm1⟩
                          rcases matchN_con_inv hm1 with ⟨_, ai, rfl, rfl, hli, hbi⟩ | ⟨_, _, _, hnil2⟩
                          · rcases ai with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try (cases hli)
                            rcases evalN_matchE_inv hbi with ⟨_, _, rfl, _, hm2⟩
                            rcases matchN_con_inv hm2 with ⟨_, _, rfl, _, _, hnone2⟩ | ⟨_, rfl, _, hm2'⟩
                            · rcases evalN_con_inv hnone2 with ⟨_, _, _, _, hbad⟩; simp at hbad
                            · rcases matchN_con_inv hm2' with ⟨_, as2, rfl, _, hls2, hbs2⟩ | ⟨_, _, _, hnil3⟩
                              · rcases as2 with _ | ⟨_, _ | _⟩ <;> try (cases hls2)
                                rcases evalN_matchE_inv hbs2 with ⟨_, _, rfl, hm3s, hm3⟩
                                rcases evalN_global_inv hm3s with ⟨mg, vsg3, dg, rfl, hvsg3, hlg, _, hbg⟩
                                rw [hp.l_original_ctor_bodies] at hlg; injection hlg with hdg; subst hdg
                                rcases evalListN_2 hvsg3 with ⟨_, _, _, vp3, _, _, rfl, _, hvp3⟩
                                obtain rfl := evalN_var_eq hvp3 rfl
                                rcases matchN_con_inv hm3 with ⟨_, _, _, _, _, hnone3⟩ | ⟨_, _, _, hm3'⟩
                                · rcases evalN_con_inv hnone3 with ⟨_, _, _, _, hbad⟩; simp at hbad
                                · rcases matchN_con_inv hm3' with ⟨_, am, _, hmeq3, hlm3, hbm3⟩ | ⟨_, _, _, hnil4⟩
                                  · rcases am with _ | ⟨more, _ | _⟩ <;> try (cases hlm3)
                                    rw [hmeq3] at hbg
                                    rcases evalN_con_inv hbm3 with ⟨_, vsr, _, hvsr, hseq⟩
                                    rcases evalListN_1 hvsr with ⟨_, vc2, _, rfl, hvc2⟩
                                    rcases evalN_con_inv hvc2 with ⟨_, vsc2, _, hvsc2, rfl⟩
                                    rcases evalListN_2 hvsc2 with ⟨_, _, vpr, vmr, _, _, rfl, _, hvmr⟩
                                    obtain rfl := evalN_var_eq hvmr rfl
                                    injection hseq with _ hsa; injection hsa with heq _; subst heq
                                    rcases ih0 mg (by omega) hbg with ⟨l, rfl⟩
                                    exact ⟨vpr :: l, rfl⟩
                                  · cases hnil4
                              · cases hnil3
                          · cases hnil2
                        · cases hnil
                  rcases eval_to_evalN hbb with ⟨n0, hn0⟩; exact aux n0 hn0
                rcases hbs_list with ⟨bsL, rfl⟩
                rcases eval_matchE_inv hbs1 with ⟨vm, hvm, hmm⟩
                rcases eval_global_inv hvm with ⟨vsm, dm, hvsm, hlm, _, hbm⟩
                rw [hp.l_original_bodies] at hlm; injection hlm with hdm; subst hdm
                rcases evalList_2 hvsm with ⟨vr2, vp2, rfl, hvr2, hvp2⟩
                obtain rfl := eval_var_eq hvr2 rfl; obtain rfl := eval_var_eq hvp2 rfl
                rcases match_con_inv hmm with ⟨_, rfl, _, hnone2⟩ | ⟨_, hmm2⟩
                · rcases eval_con_inv hnone2 with ⟨_, _, hbad⟩; simp at hbad
                · rcases match_con_inv hmm2 with ⟨am, rfl, hlm2, hbm2⟩ | ⟨_, hnil3⟩
                  · rcases am with _ | ⟨more, _ | _⟩ <;> try (cases hlm2)
                    rcases eval_con_inv hbm2 with ⟨vsr, hvsr, hseq⟩
                    rcases evalList_1 hvsr with ⟨vc2, rfl, hvc2⟩
                    rcases eval_con_inv hvc2 with ⟨vsc2, hvsc2, rfl⟩
                    rcases evalList_2 hvsc2 with ⟨vbs2, vmr, rfl, hvbs2, hvmr⟩
                    obtain rfl := eval_var_eq hvbs2 rfl; obtain rfl := eval_var_eq hvmr rfl
                    injection hseq with _ hsa; injection hsa with hres _; subst hres
                    rcases ih hbm with ⟨origsL, rfl, hlen, hall⟩
                    refine ⟨encodeList bsL :: origsL, rfl, by simp [hlen], fun i ht ho => ?_⟩
                    cases i with
                    | zero => exact ⟨tn, tty, tcs, bsL, rfl, rfl, hbb⟩
                    | succ j => exact hall j (Nat.lt_of_succ_lt_succ ht) (Nat.lt_of_succ_lt_succ ho)
                  · cases hnil3
              · cases hnil2
          · cases hnil
        · exact False.elim (hne [t, encodeList rest] rfl (by simp))

/-! ### 6. O-NEST-1 Auxiliary Name Freshness (`aux-ctor-names`, `fresh-aux-name`) -/

private theorem evalN_aux_ctor_names_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    (n : Nat) {nm : Val} {i nc : Int} {v : Val}
    (h : EvalN p n [("n", nm), ("i", Val.int i), ("nc", Val.int nc)] fn_aux_ctor_names.body (Result.val v)) :
    ∃ csL : List Val, v = encodeList csL ∧
      (∀ j : Int, i ≤ j → j < nc → Val.con "Num" [nm, Val.int j] ∈ csL) := by
  induction n using Nat.strongRecOn generalizing i v with
  | ind n ih =>
    rcases evalN_matchE_inv h with ⟨m, vlt, rfl, hvlt, hmlt⟩
    rcases evalN_prim_inv hvlt with ⟨_, vsp, rfl, hvsp, hpr⟩
    rcases evalListN_2 hvsp with ⟨_, _, vi, vnc, _, _, rfl, hvi, hvnc⟩
    obtain rfl := evalN_var_eq hvi rfl; obtain rfl := evalN_var_eq hvnc rfl
    rcases matchN_bool_inv hmlt with ⟨m1, hm1, ⟨rfl, hT⟩ | ⟨rfl, hF⟩⟩
    · rcases evalPrim_lt_true hpr with ⟨z1, z2, h1, h2, hlt⟩
      injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'
      rcases evalN_con_inv hT with ⟨_, vsc, rfl, hvsc, rfl⟩
      rcases evalListN_2 hvsc with ⟨_, _, vhd, vtl, _, _, rfl, hvhd, hvtl⟩
      rcases evalN_con_inv hvhd with ⟨_, vsn, _, hvsn, rfl⟩
      rcases evalListN_2 hvsn with ⟨_, _, vnm0, vi0, _, _, rfl, hvnm0, hvi0⟩
      obtain rfl := evalN_var_eq hvnm0 rfl; obtain rfl := evalN_var_eq hvi0 rfl
      rcases evalN_global_inv hvtl with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
      rw [hp.l_aux_ctor_names] at hlg; injection hlg with hdg; subst hdg
      rcases evalListN_3 hvsg with ⟨_, _, _, vnm1, vi1, vnc1, _, _, _, rfl, hvnm1, hvi1, hvnc1⟩
      obtain rfl := evalN_var_eq hvnm1 rfl; obtain rfl := evalN_var_eq hvnc1 rfl
      rcases evalN_prim_inv hvi1 with ⟨_, vsa, _, hvsa, hpra⟩
      rcases evalListN_2 hvsa with ⟨_, _, vii, v1, _, _, rfl, hvii, hv1⟩
      obtain rfl := evalN_var_eq hvii rfl; obtain rfl := evalN_int_inv hv1
      rcases evalPrim_add_inv hpra with ⟨_, _, ha1, ha2, rfl⟩
      injection ha1 with ha1'; injection ha2 with ha2'; subst ha1'; subst ha2'
      rcases ih mg (by omega) hbg with ⟨csL, rfl, hall⟩
      refine ⟨Val.con "Num" [nm, Val.int i] :: csL, rfl, fun j hij hjnc => ?_⟩
      by_cases hjeq : j = i
      · subst hjeq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hall j (by omega) hjnc)
    · rcases evalPrim_lt_false hpr with ⟨z1, z2, h1, h2, hge⟩
      injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'
      rcases evalN_con_inv hF with ⟨_, vsn, _, hvsn, rfl⟩; obtain rfl := evalListN_0 hvsn
      exact ⟨[], rfl, fun j hij hjnc => False.elim (by omega)⟩

/-- **O-NEST-1 (Theorem 2 — Auxiliary Name Freshness Soundness):**
    If `fresh-aux-name (NestCtx env us p names reserved first) st nc k ⇓ n`, then
    there exists `k' ≥ k` such that `n = Str first ("aux_" ++ digits k')`, and
    `n`, its recursor `rec-name n`, and all its constructors `Num n j` (`0 ≤ j < nc`)
    are fresh in `env` (`S.EnvLookup env x none`) and disjoint from `taken-names`. -/
theorem O_NEST_1_fresh_aux_name_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {env us pv names reserved first st : Val} {nc k : Int} {n : Val}
    (h : Eval p [("cx", Val.con "NestCtx" [env, us, pv, names, reserved, first]),
                 ("st", st), ("nc", Val.int nc), ("k", Val.int k)]
      fn_fresh_aux_name.body (Result.val n)) :
    ∃ (k' : Int) (ds ap rn : Val) (takenL : List Val),
      k ≤ k' ∧
      S.IntDigits k' ds ∧
      Eval p [("xs", encodeList [Val.int 97, Val.int 117, Val.int 120, Val.int 95]), ("ys", ds)]
        fn_append.body (Result.val ap) ∧
      n = Val.con "Str" [first, ap] ∧
      S.RecName n rn ∧
      Eval p [("cx", Val.con "NestCtx" [env, us, pv, names, reserved, first]), ("st", st)]
        fn_taken_names.body (Result.val (encodeList takenL)) ∧
      S.EnvLookup env n none ∧ n ∉ takenL ∧
      S.EnvLookup env rn none ∧ rn ∉ takenL ∧
      (∀ j : Int, 0 ≤ j → j < nc →
        S.EnvLookup env (Val.con "Num" [n, Val.int j]) none ∧
        Val.con "Num" [n, Val.int j] ∉ takenL) := by
  have aux : ∀ m {k0 : Int},
      EvalN p m [("cx", Val.con "NestCtx" [env, us, pv, names, reserved, first]),
                 ("st", st), ("nc", Val.int nc), ("k", Val.int k0)]
        fn_fresh_aux_name.body (Result.val n) →
      ∃ (k' : Int) (ds ap rn : Val) (takenL : List Val),
        k0 ≤ k' ∧ S.IntDigits k' ds ∧
        Eval p [("xs", encodeList [Val.int 97, Val.int 117, Val.int 120, Val.int 95]), ("ys", ds)]
          fn_append.body (Result.val ap) ∧
        n = Val.con "Str" [first, ap] ∧ S.RecName n rn ∧
        Eval p [("cx", Val.con "NestCtx" [env, us, pv, names, reserved, first]), ("st", st)]
          fn_taken_names.body (Result.val (encodeList takenL)) ∧
        S.EnvLookup env n none ∧ n ∉ takenL ∧
        S.EnvLookup env rn none ∧ rn ∉ takenL ∧
        (∀ j : Int, 0 ≤ j → j < nc →
          S.EnvLookup env (Val.con "Num" [n, Val.int j]) none ∧
          Val.con "Num" [n, Val.int j] ∉ takenL) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro k0 hm
      rcases evalN_matchE_inv hm with ⟨_, vcx, rfl, hvcx, hmcx⟩; obtain rfl := evalN_var_eq hvcx rfl
      rcases matchN_con_inv hmcx with ⟨_, a, rfl, heq, hl, hb⟩ | ⟨_, _, hne, _⟩
      · rcases a with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩ <;> try (cases hl)
        injection heq with _ ha; injection ha with h1 ha; injection ha with h2 ha
        injection ha with h3 ha; injection ha with h4 ha; injection ha with h5 ha; injection ha with h6 _
        subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
        rcases evalN_letE_inv hb with ⟨_, vn, rfl, hvn, hb1⟩
        rcases evalN_letE_inv hb1 with ⟨_, vtaken, rfl, hvtaken, hb2⟩
        rcases evalN_matchE_inv hb2 with ⟨_, vall, rfl, hvall, hmall⟩
        rcases matchN_bool_inv hmall with ⟨m1, hm1, ⟨rfl, hT⟩ | ⟨rfl, hF⟩⟩
        · obtain hneq := evalN_var_eq hT rfl; subst hneq
          -- Analyze vn = Str first (append "aux_" (int-digits k0))
          rcases evalN_con_inv hvn with ⟨_, vsn, _, hvsn, rfl⟩
          rcases evalListN_2 hvsn with ⟨_, _, vf0, vap, _, _, rfl, hvf0, hvap⟩
          obtain rfl := evalN_var_eq hvf0 rfl
          rcases evalN_global_inv hvap with ⟨_, vsap, dap, _, hvsap, hlap, _, hbap⟩
          rw [hp.l_append] at hlap; injection hlap with hdap; subst hdap
          rcases evalListN_2 hvsap with ⟨_, _, vpfx, vds, _, _, rfl, hvpfx, hvds⟩
          have hpfx : vpfx = encodeList [Val.int 97, Val.int 117, Val.int 120, Val.int 95] := by
            rcases evalN_con_inv hvpfx with ⟨_, vs1, _, hvs1, rfl⟩
            rcases evalListN_2 hvs1 with ⟨_, _, c1, r1, _, _, rfl, hc1, hr1⟩; obtain rfl := evalN_int_inv hc1
            rcases evalN_con_inv hr1 with ⟨_, vs2, _, hvs2, rfl⟩
            rcases evalListN_2 hvs2 with ⟨_, _, c2, r2, _, _, rfl, hc2, hr2⟩; obtain rfl := evalN_int_inv hc2
            rcases evalN_con_inv hr2 with ⟨_, vs3, _, hvs3, rfl⟩
            rcases evalListN_2 hvs3 with ⟨_, _, c3, r3, _, _, rfl, hc3, hr3⟩; obtain rfl := evalN_int_inv hc3
            rcases evalN_con_inv hr3 with ⟨_, vs4, _, hvs4, rfl⟩
            rcases evalListN_2 hvs4 with ⟨_, _, c4, r4, _, _, rfl, hc4, hr4⟩; obtain rfl := evalN_int_inv hc4
            rcases evalN_con_inv hr4 with ⟨_, vs5, _, hvs5, rfl⟩; obtain rfl := evalListN_0 hvs5; rfl
          subst hpfx
          rcases evalN_global_inv hvds with ⟨_, vsd, dd, _, hvsd, hld, hlend, hbd⟩
          rcases evalListN_1 hvsd with ⟨_, vk0, _, rfl, hvk0⟩; obtain rfl := evalN_var_eq hvk0 rfl
          have hdig := hp.intDigitsSound hld hlend (evalN_to_eval hbd)
          -- Analyze taken-names call
          rcases evalN_global_inv hvtaken with ⟨_, vst, dt, _, hvst, hlt, _, hbt⟩
          rw [hp.l_taken_names] at hlt; injection hlt with hdt; subst hdt
          rcases evalListN_2 hvst with ⟨_, _, vcx2, vst2, _, _, rfl, hvcx2, hvst2⟩
          obtain rfl := evalN_var_eq hvcx2 rfl; obtain rfl := evalN_var_eq hvst2 rfl
          -- Analyze all? call
          rcases evalN_global_inv hvall with ⟨_, vsa, da, _, hvsa, hla, _, hba⟩
          rw [hp.l_all_p] at hla; injection hla with hda; subst hda
          rcases evalListN_2 hvsa with ⟨_, _, vcl, vlist, _, _, rfl, hvcl, hvlist⟩
          obtain rfl := evalN_lam_inv hvcl
          -- Unpack vlist = Cons n (Cons (rec-name n) (aux-ctor-names n 0 nc))
          rcases evalN_con_inv hvlist with ⟨_, vsl1, _, hvsl1, rfl⟩
          rcases evalListN_2 hvsl1 with ⟨_, _, vn1, vtl1, _, _, rfl, hvn1, hvtl1⟩
          obtain rfl := evalN_var_eq hvn1 rfl
          rcases evalN_con_inv hvtl1 with ⟨_, vsl2, _, hvsl2, rfl⟩
          rcases evalListN_2 hvsl2 with ⟨_, _, vrn, vcn, _, _, rfl, hvrn, hvcn⟩
          rcases evalN_global_inv hvrn with ⟨_, vsrn, drn, _, hvsrn, hlrn, hlenrn, hbrn⟩
          rcases evalListN_1 hvsrn with ⟨_, vn2, _, rfl, hvn2⟩; obtain rfl := evalN_var_eq hvn2 rfl
          have hrn_ok := hp.recNameSound hlrn hlenrn (evalN_to_eval hbrn)
          rcases evalN_global_inv hvcn with ⟨mcn, vscn, dcn, _, hvscn, hlcn, _, hbcn⟩
          rw [hp.l_aux_ctor_names] at hlcn; injection hlcn with hdcn; subst hdcn
          rcases evalListN_3 hvscn with ⟨_, _, _, vn3, v0, vnc3, _, _, _, rfl, hvn3, hv0, hvnc3⟩
          obtain rfl := evalN_var_eq hvn3 rfl; obtain rfl := evalN_int_inv hv0; obtain rfl := evalN_var_eq hvnc3 rfl
          rcases evalN_aux_ctor_names_sound hp mcn hbcn with ⟨csL, rfl, hcsL⟩
          have hall := eval_all_p_true hp (xs := Val.con "Str" [first, vap] :: vrn :: csL) (evalN_to_eval hba)
          -- Extract `vtaken = encodeList takenL` and freshness for every x in the list
          have hfresh_one : ∀ x ∈ (Val.con "Str" [first, vap] :: vrn :: csL),
              S.EnvLookup env x none ∧
              Eval p [("x", x), ("xs", vtaken)] fn_member_p.body (Result.val (Val.con "False" [])) := by
            intro x hx
            rcases hall x hx with ⟨ps, body, cenv, hcleq, _, hcb⟩
            injection hcleq with hps hbd hce; subst hps; subst hbd; subst hce
            rcases eval_matchE_inv hcb with ⟨vlk, hvlk, hmlk⟩
            rcases match_bool_inv hmlk with ⟨rfl, hT2⟩ | ⟨rfl, hF2⟩
            · -- lkp = True (env-lookup returned None), then not (member? x taken) = True
              rcases eval_matchE_inv hvlk with ⟨vel, hvel, hmel⟩
              rcases eval_global_inv hvel with ⟨vsel, del, hvsel, hlel, _, hbel⟩
              rw [hp.l_env_lookup] at hlel; injection hlel with hdel; subst hdel
              rcases evalList_2 hvsel with ⟨ve0, vx0, rfl, hve0, hvx0⟩
              obtain rfl := eval_var_eq hve0 rfl; obtain rfl := eval_var_eq hvx0 rfl
              have hlk_none : S.EnvLookup env x none := by
                rcases match_con_inv hmel with ⟨a0, rfl, hl0, _⟩ | ⟨_, hmel2⟩
                · rcases a0 with _ | _
                  · exact S.envLookupNone hbel
                  · cases hl0
                · rcases match_con_inv hmel2 with ⟨_, rfl, _, hb0⟩ | ⟨_, hnil⟩
                  · rcases eval_con_inv hb0 with ⟨_, _, hbad⟩; simp at hbad
                  · cases hnil
              rcases eval_global_inv hT2 with ⟨vsnt, dnt, hvsnt, hlnt, _, hbnt⟩
              rw [hp.l_not] at hlnt; injection hlnt with hdnt; subst hdnt
              rcases evalList_1 hvsnt with ⟨vmb, rfl, hvmb⟩
              rcases eval_not_inv hbnt with ⟨_, hbad⟩ | ⟨rfl, _⟩
              · simp at hbad
              · rcases eval_global_inv hvmb with ⟨vsm, dm, hvsm, hlm, _, hbm⟩
                rw [hp.l_member_p] at hlm; injection hlm with hdm; subst hdm
                rcases evalList_2 hvsm with ⟨vx1, vt1, rfl, hvx1, hvt1⟩
                obtain rfl := eval_var_eq hvx1 rfl; obtain rfl := eval_var_eq hvt1 rfl
                exact ⟨hlk_none, hbm⟩
            · rcases eval_con_inv hF2 with ⟨_, _, hbad⟩; simp at hbad
          -- Extract `vtaken = encodeList takenL` from `member?` returning `False` on `n`
          have htaken_list : ∃ takenL, vtaken = encodeList takenL := by
            have hmb0 := (hfresh_one (Val.con "Str" [first, vap]) List.mem_cons_self).2
            have aux2 : ∀ n0 {xs0 : Val},
                EvalN p n0 [("x", Val.con "Str" [first, vap]), ("xs", xs0)] fn_member_p.body
                  (Result.val (Val.con "False" [])) → ∃ l, xs0 = encodeList l := by
              intro n0; induction n0 using Nat.strongRecOn with
              | ind n0 ih0 =>
                intro xs0 h0
                rcases evalN_matchE_inv h0 with ⟨_, v0, rfl, hv0, hm0⟩; obtain rfl := evalN_var_eq hv0 rfl
                rcases matchN_con_inv hm0 with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hm0'⟩
                · rcases a0 with _ | _
                  · exact ⟨[], rfl⟩
                  · cases hl0
                · rcases matchN_con_inv hm0' with ⟨_, a1, rfl, rfl, hl1, hb0⟩ | ⟨_, _, _, hnil⟩
                  · rcases a1 with _ | ⟨xh, _ | ⟨xt, _ | _⟩⟩ <;> try (cases hl1)
                    rcases evalN_matchE_inv hb0 with ⟨_, _, rfl, _, hme⟩
                    rcases matchN_bool_inv hme with ⟨_, _, ⟨rfl, hT3⟩ | ⟨rfl, hF3⟩⟩
                    · rcases evalN_con_inv hT3 with ⟨_, _, _, _, hbad⟩; simp at hbad
                    · rcases evalN_global_inv hF3 with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                      rw [hp.l_member_p] at hlg; injection hlg with hdg; subst hdg
                      rcases evalListN_2 hvsg with ⟨_, _, vx3, vt3, _, _, rfl, hvx3, hvt3⟩
                      obtain rfl := evalN_var_eq hvx3 rfl; obtain rfl := evalN_var_eq hvt3 rfl
                      rcases ih0 mg (by omega) hbg with ⟨l, rfl⟩
                      exact ⟨xh :: l, rfl⟩
                  · cases hnil
            rcases eval_to_evalN hmb0 with ⟨n0, hn0⟩; exact aux2 n0 hn0
          rcases htaken_list with ⟨takenL, rfl⟩
          have hfn := hfresh_one (Val.con "Str" [first, vap]) List.mem_cons_self
          have hfrn := hfresh_one vrn (List.mem_cons_of_mem _ List.mem_cons_self)
          refine ⟨k0, vds, vap, vrn, takenL, Int.le_refl _, hdig, evalN_to_eval hbap, rfl, hrn_ok,
            evalN_to_eval hbt, hfn.1, eval_member_p_false hp hfn.2,
            hfrn.1, eval_member_p_false hp hfrn.2, fun j hj0 hjnc => ?_⟩
          have hfj := hfresh_one (Val.con "Num" [Val.con "Str" [first, vap], Val.int j])
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcsL j hj0 hjnc)))
          exact ⟨hfj.1, eval_member_p_false hp hfj.2⟩
        · -- Recursive case: fresh-aux-name cx st nc (+ k0 1)
          rcases evalN_global_inv hF with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
          rw [hp.l_fresh_aux_name] at hlg; injection hlg with hdg; subst hdg
          rcases evalListN_4 hvsg with ⟨_, _, _, _, vcx2, vst2, vnc2, vk2, _, _, _, _, rfl, hvcx2, hvst2, hvnc2, hvk2⟩
          obtain rfl := evalN_var_eq hvcx2 rfl; obtain rfl := evalN_var_eq hvst2 rfl
          obtain rfl := evalN_var_eq hvnc2 rfl
          rcases evalN_prim_inv hvk2 with ⟨_, vsa, _, hvsa, hpra⟩
          rcases evalListN_2 hvsa with ⟨_, _, vkk, v1, _, _, rfl, hvkk, hv1⟩
          obtain rfl := evalN_var_eq hvkk rfl; obtain rfl := evalN_int_inv hv1
          rcases evalPrim_add_inv hpra with ⟨_, _, ha1, ha2, rfl⟩
          injection ha1 with ha1'; injection ha2 with ha2'; subst ha1'; subst ha2'
          rcases ih mg (by omega) hbg with ⟨k', ds, ap, rn, takenL, hle, hrest⟩
          exact ⟨k', ds, ap, rn, takenL, by omega, hrest⟩
      · exact False.elim (hne [env, us, pv, names, reserved, first] rfl rfl)
  rcases eval_to_evalN h with ⟨m, hm⟩
  exact aux m hm

/-! ### 7. O-NEST-1 Auxiliary Block Construction & Occurrence (`aux-ctors`, `make-aux-list`, `make-auxes`, `occurrence`) -/

private theorem eval_aux_ctors_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {env us pv names reserved first n subst pargs : Val} {ctorsL : List Val} {i : Int} {v : Val}
    (h : Eval p [("cx", Val.con "NestCtx" [env, us, pv, names, reserved, first]),
                 ("n", n), ("ctors", encodeList ctorsL), ("i", Val.int i),
                 ("subst", subst), ("pargs", pargs)]
      fn_aux_ctors.body (Result.val v)) :
    ∃ acsL : List Val, v = encodeList acsL ∧ acsL.length = ctorsL.length ∧
      ∀ (idx : Nat) (hc : idx < ctorsL.length) (ha : idx < acsL.length),
        ∃ ci cty inst b,
          S.EnvLookup env ctorsL[idx] (some ci) ∧
          Eval p [("c", ci)] fn_constant_type.body (Result.val cty) ∧
          Eval p [("e", cty), ("subst", subst)] fn_instantiate_levels.body (Result.val inst) ∧
          Eval p [("e", inst), ("vals", pargs)] fn_strip_params.body (Result.val (Val.con "Some" [b])) ∧
          acsL[idx] = Val.con "AuxCtor" [Val.con "Num" [n, Val.int (i + (idx : Int))], ctorsL[idx], b] := by
  induction ctorsL generalizing i v with
  | nil =>
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; obtain rfl := eval_var_eq hvc rfl
    rcases match_con_inv hmc with ⟨a0, _, hl0, hb0⟩ | ⟨hne, _⟩
    · rcases a0 with _ | _
      · rcases eval_con_inv hb0 with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
        exact ⟨[], rfl, rfl, fun idx hc => False.elim (Nat.not_lt_zero idx hc)⟩
      · cases hl0
    · exact False.elim (hne [] rfl rfl)
  | cons c rest ih =>
    rcases eval_matchE_inv h with ⟨vc, hvc, hmc⟩; obtain rfl := eval_var_eq hvc rfl
    rcases match_con_inv hmc with ⟨_, hbad, _, _⟩ | ⟨_, hmc2⟩
    · simp [encodeList] at hbad
    · rcases match_con_inv hmc2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
      · rcases a1 with _ | ⟨vc1, _ | ⟨vr1, _ | _⟩⟩ <;> try (cases hl1)
        simp only [encodeList] at heq
        injection heq with _ ha; injection ha with hc1 ha2; injection ha2 with hr1 _
        subst hc1; subst hr1
        rcases eval_matchE_inv hb1 with ⟨vsp, hvsp, hmsp⟩
        rcases match_con_inv hmsp with ⟨_, rfl, _, hab⟩ | ⟨_, hmsp2⟩
        · exact False.elim (eval_abort_val_false hab)
        · rcases match_con_inv hmsp2 with ⟨as1, rfl, hls1, hbs1⟩ | ⟨_, hnil⟩
          · rcases as1 with _ | ⟨b, _ | _⟩ <;> try (cases hls1)
            -- Unpack inner match on env-lookup (nest-env cx) c
            rcases eval_matchE_inv hvsp with ⟨vel, hvel, hmel⟩
            rcases eval_global_inv hvel with ⟨vsel, del, hvsel, hlel, _, hbel⟩
            rw [hp.l_env_lookup] at hlel; injection hlel with hdel; subst hdel
            rcases evalList_2 hvsel with ⟨vne, vc0, rfl, hvne, hvc0⟩
            obtain rfl := eval_var_eq hvc0 rfl
            rcases eval_global_inv hvne with ⟨vsne, dne, hvsne, hlne, _, hbne⟩
            rw [hp.l_nest_env] at hlne; injection hlne with hdne; subst hdne
            rcases evalList_1 hvsne with ⟨vcx0, rfl, hvcx0⟩; obtain rfl := eval_var_eq hvcx0 rfl
            have hne_eq : vne = env := by
              rcases eval_matchE_inv hbne with ⟨vv, hvv, hmv⟩; obtain rfl := eval_var_eq hvv rfl
              rcases match_con_inv hmv with ⟨ax, hax, hlx, hbx⟩ | ⟨hne2, _⟩
              · rcases ax with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩ <;> try (cases hlx)
                injection hax with _ hxa; injection hxa with hx1 _; subst hx1
                exact (eval_var_eq hbx rfl).symm
              · exact False.elim (hne2 _ rfl rfl)
            subst hne_eq
            rcases match_con_inv hmel with ⟨aci, rfl, hlci, hbci⟩ | ⟨_, hmel2⟩
            · rcases aci with _ | ⟨ci, _ | _⟩ <;> try (cases hlci)
              rcases eval_global_inv hbci with ⟨vssp, dsp, hvssp, hlsp, _, hbsp⟩
              rw [hp.l_strip_params] at hlsp; injection hlsp with hdsp; subst hdsp
              rcases evalList_2 hvssp with ⟨vinst, vpa0, rfl, hvinst, hvpa0⟩
              obtain rfl := eval_var_eq hvpa0 rfl
              rcases eval_global_inv hvinst with ⟨vsil, dil, hvsil, hlil, _, hbil⟩
              rw [hp.l_instantiate_levels] at hlil; injection hlil with hdil; subst hdil
              rcases evalList_2 hvsil with ⟨vcty, vsub0, rfl, hvcty, hvsub0⟩
              obtain rfl := eval_var_eq hvsub0 rfl
              rcases eval_global_inv hvcty with ⟨vsct, dct, hvsct, hlct, _, hbct⟩
              rw [hp.l_constant_type] at hlct; injection hlct with hdct; subst hdct
              rcases evalList_1 hvsct with ⟨vci0, rfl, hvci0⟩; obtain rfl := eval_var_eq hvci0 rfl
              -- Unpack Cons (AuxCtor (Num n i) c b) (aux-ctors cx n rest (+ i 1) subst pargs)
              rcases eval_con_inv hbs1 with ⟨vsc, hvsc, rfl⟩
              rcases evalList_2 hvsc with ⟨vac, vtl, rfl, hvac, hvtl⟩
              rcases eval_con_inv hvac with ⟨vsac, hvsac, rfl⟩
              rcases evalList_3 hvsac with ⟨vnum, vc2, vb2, rfl, hvnum, hvc2, hvb2⟩
              obtain rfl := eval_var_eq hvc2 rfl; obtain rfl := eval_var_eq hvb2 rfl
              rcases eval_con_inv hvnum with ⟨vsnu, hvsnu, rfl⟩
              rcases evalList_2 hvsnu with ⟨vn0, vi0, rfl, hvn0, hvi0⟩
              obtain rfl := eval_var_eq hvn0 rfl; obtain rfl := eval_var_eq hvi0 rfl
              rcases eval_global_inv hvtl with ⟨vsg, dg, hvsg, hlg, _, hbg⟩
              rw [hp.l_aux_ctors] at hlg; injection hlg with hdg; subst hdg
              rcases evalList_6 hvsg with ⟨vcx3, vn3, vr3, vi3, vsu3, vpa3, rfl, hvcx3, hvn3, hvr3, hvi3, hvsu3, hvpa3⟩
              obtain rfl := eval_var_eq hvcx3 rfl; obtain rfl := eval_var_eq hvn3 rfl
              obtain rfl := eval_var_eq hvr3 rfl; obtain rfl := eval_var_eq hvsu3 rfl
              obtain rfl := eval_var_eq hvpa3 rfl
              rcases eval_prim_inv hvi3 with ⟨vsa, hvsa, hpra⟩
              rcases evalList_2 hvsa with ⟨vii, v1, rfl, hvii, hv1⟩
              obtain rfl := eval_var_eq hvii rfl; obtain rfl := eval_int_inv hv1
              rcases evalPrim_add_inv hpra with ⟨_, _, ha1, ha2, rfl⟩
              injection ha1 with ha1'; injection ha2 with ha2'; subst ha1'; subst ha2'
              rcases ih hbg with ⟨acsL, rfl, hlen, hall⟩
              refine ⟨Val.con "AuxCtor" [Val.con "Num" [n, Val.int i], c, b] :: acsL, rfl, by simp [hlen], fun idx hc ha => ?_⟩
              cases idx with
              | zero =>
                refine ⟨ci, vcty, vinst, b, S.envLookupSome hbel, hbct, hbil, hbsp, ?_⟩
                simp
              | succ j =>
                rcases hall j (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ ha) with ⟨ci', cty', inst', b', h1, h2, h3, h4, h5⟩
                refine ⟨ci', cty', inst', b', h1, h2, h3, h4, ?_⟩
                have hidx : i + 1 + (j : Int) = i + ((j + 1 : Nat) : Int) := by omega
                simpa [hidx] using h5
            · rcases match_con_inv hmel2 with ⟨_, rfl, _, hnone⟩ | ⟨_, hnil2⟩
              · rcases eval_con_inv hnone with ⟨_, _, hbad⟩; simp at hbad
              · cases hnil2
          · cases hnil
      · exact False.elim (hne [c, encodeList rest] rfl (by simp))

private theorem eval_make_aux_list_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {env us pv names reserved first subst ls : Val} {stL membersL pargsL : List Val} {v : Val}
    (h : Eval p [("cx", Val.con "NestCtx" [env, us, pv, names, reserved, first]),
                 ("st", encodeList stL), ("members", encodeList membersL),
                 ("subst", subst), ("ls", ls), ("pargs", encodeList pargsL)]
      fn_make_aux_list.body (Result.val v)) :
    ∃ extL : List Val, v = encodeList (stL ++ extL) ∧ extL.length = membersL.length ∧
      ∀ (idx : Nat) (hm : idx < membersL.length) (he : idx < extL.length),
        ∃ n key ty acs ji np nidx all ctors isRec isRefl lvl,
          S.EnvLookup env membersL[idx] (some ji) ∧
          Eval p [("c", ji)] fn_constant_kind.body
            (Result.val (Val.con "InductiveK" [Val.int np, nidx, all, ctors, isRec, isRefl, lvl])) ∧
          np = (pargsL.length : Int) ∧
          extL[idx] = Val.con "Aux" [n, key, membersL[idx], ty, acs] := by
  induction membersL generalizing stL v with
  | nil =>
    rcases eval_matchE_inv h with ⟨vm, hvm, hmm⟩; obtain rfl := eval_var_eq hvm rfl
    rcases match_con_inv hmm with ⟨a0, _, hl0, hb0⟩ | ⟨hne, _⟩
    · rcases a0 with _ | _
      · obtain rfl := eval_var_eq hb0 rfl
        exact ⟨[], by simp, rfl, fun idx hm => False.elim (Nat.not_lt_zero idx hm)⟩
      · cases hl0
    · exact False.elim (hne [] rfl rfl)
  | cons jn rest ih =>
    rcases eval_matchE_inv h with ⟨vm, hvm, hmm⟩; obtain rfl := eval_var_eq hvm rfl
    rcases match_con_inv hmm with ⟨_, hbad, _, _⟩ | ⟨_, hmm2⟩
    · simp [encodeList] at hbad
    · rcases match_con_inv hmm2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
      · rcases a1 with _ | ⟨vj1, _ | ⟨vr1, _ | _⟩⟩ <;> try (cases hl1)
        simp only [encodeList] at heq
        injection heq with _ ha; injection ha with hj1 ha2; injection ha2 with hr1 _
        subst hj1; subst hr1
        rcases eval_matchE_inv hb1 with ⟨vel, hvel, hmel⟩
        rcases eval_global_inv hvel with ⟨vsel, del, hvsel, hlel, _, hbel⟩
        rw [hp.l_env_lookup] at hlel; injection hlel with hdel; subst hdel
        rcases evalList_2 hvsel with ⟨vne, vjn0, rfl, hvne, hvjn0⟩
        obtain rfl := eval_var_eq hvjn0 rfl
        rcases eval_global_inv hvne with ⟨vsne, dne, hvsne, hlne, _, hbne⟩
        rw [hp.l_nest_env] at hlne; injection hlne with hdne; subst hdne
        rcases evalList_1 hvsne with ⟨vcx0, rfl, hvcx0⟩; obtain rfl := eval_var_eq hvcx0 rfl
        have hne_eq : vne = env := by
          rcases eval_matchE_inv hbne with ⟨vv, hvv, hmv⟩; obtain rfl := eval_var_eq hvv rfl
          rcases match_con_inv hmv with ⟨ax, hax, hlx, hbx⟩ | ⟨hne2, _⟩
          · rcases ax with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩ <;> try (cases hlx)
            injection hax with _ hxa; injection hxa with hx1 _; subst hx1
            exact (eval_var_eq hbx rfl).symm
          · exact False.elim (hne2 _ rfl rfl)
        subst hne_eq
        rcases match_con_inv hmel with ⟨aji, rfl, hlji, hbji⟩ | ⟨_, hmel2⟩
        · rcases aji with _ | ⟨ji, _ | _⟩ <;> try (cases hlji)
          rcases eval_matchE_inv hbji with ⟨vck, hvck, hmck⟩
          rcases eval_global_inv hvck with ⟨vsck, dck, hvsck, hlck, _, hbck⟩
          rw [hp.l_constant_kind] at hlck; injection hlck with hdck; subst hdck
          rcases evalList_1 hvsck with ⟨vji0, rfl, hvji0⟩; obtain rfl := eval_var_eq hvji0 rfl
          rcases match_con_inv hmck with ⟨ak, rfl, hlk, hbk⟩ | ⟨_, hmd⟩
          · rcases ak with _ | ⟨np, _ | ⟨nidx, _ | ⟨all, _ | ⟨ctors, _ | ⟨isRec, _ | ⟨isRefl, _ | ⟨lvl, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlk)
            rcases eval_matchE_inv hbk with ⟨veq, hveq, hmeq⟩
            rcases eval_prim_inv hveq with ⟨vsp, hvsp, hpr⟩
            rcases evalList_2 hvsp with ⟨vnp0, vlen, rfl, hvnp0, hvlen⟩
            obtain rfl := eval_var_eq hvnp0 rfl
            rcases eval_global_inv hvlen with ⟨vsl, dl, hvsl, hll, _, hbl⟩
            rw [hp.l_length] at hll; injection hll with hdl; subst hdl
            rcases evalList_1 hvsl with ⟨vpa0, rfl, hvpa0⟩; obtain rfl := eval_var_eq hvpa0 rfl
            have hlen_eq := eval_length_eq hp hbl; subst hlen_eq
            rcases match_bool_inv hmeq with ⟨rfl, hT⟩ | ⟨rfl, hab⟩
            · rcases evalPrim_int_eq_true hpr with ⟨npInt, rfl, hnp_eq⟩
              injection hnp_eq with hnp_eq'
              rcases eval_letE_inv hT with ⟨vn, _, hlt1⟩
              rcases eval_letE_inv hlt1 with ⟨vacs, _, hlt2⟩
              rcases eval_matchE_inv hlt2 with ⟨_, _, hmty⟩
              rcases match_con_inv hmty with ⟨_, _, _, hab2⟩ | ⟨_, hmty2⟩
              · exact False.elim (eval_abort_val_false hab2)
              · rcases match_con_inv hmty2 with ⟨aty, _, hlty, hbty⟩ | ⟨_, hnil⟩
                · rcases aty with _ | ⟨vty, _ | _⟩ <;> try (cases hlty)
                  rcases eval_global_inv hbty with ⟨vsg, dg, hvsg, hlg, _, hbg⟩
                  rw [hp.l_make_aux_list] at hlg; injection hlg with hdg; subst hdg
                  rcases evalList_6 hvsg with ⟨vcx2, vst2, vrest2, vsub2, vls2, vpa2, rfl, hvcx2, hvst2, hvrest2, hvsub2, hvls2, hvpa2⟩
                  obtain rfl := eval_var_eq hvcx2 rfl; obtain rfl := eval_var_eq hvrest2 rfl
                  obtain rfl := eval_var_eq hvsub2 rfl; obtain rfl := eval_var_eq hvls2 rfl
                  obtain rfl := eval_var_eq hvpa2 rfl
                  -- Evaluate append st [Aux vn key jn vty vacs]
                  rcases eval_global_inv hvst2 with ⟨vsap, dap, hvsap, hlap, _, hbap⟩
                  rw [hp.l_append] at hlap; injection hlap with hdap; subst hdap
                  rcases evalList_2 hvsap with ⟨vst0, v1l, rfl, hvst0, hv1l⟩
                  obtain rfl := eval_var_eq hvst0 rfl
                  rcases eval_con_inv hv1l with ⟨vs1l, hvs1l, rfl⟩
                  rcases evalList_2 hvs1l with ⟨vaux, vnil, rfl, hvaux, hvnil⟩
                  rcases eval_con_inv hvnil with ⟨vsn0, hvsn0, rfl⟩; obtain rfl := evalList_0 hvsn0
                  rcases eval_con_inv hvaux with ⟨vsau, hvsau, rfl⟩
                  rcases evalList_5 hvsau with ⟨vn0, vkey, vjn1, vty0, vacs0, rfl, hvn0, _, hvjn1, hvty0, hvacs0⟩
                  obtain rfl := eval_var_eq hvn0 rfl; obtain rfl := eval_var_eq hvjn1 rfl
                  obtain rfl := eval_var_eq hvty0 rfl; obtain rfl := eval_var_eq hvacs0 rfl
                  have hap_eq := eval_append_eq hp (xs := stL) (ys := [Val.con "Aux" [vn, vkey, jn, vty, vacs]]) hbap
                  subst hap_eq
                  rcases ih hbg with ⟨extL, rfl, hlen_ext, hall_ext⟩
                  refine ⟨Val.con "Aux" [vn, vkey, jn, vty, vacs] :: extL, by simp [List.append_assoc], by simp [hlen_ext], fun idx hm he => ?_⟩
                  cases idx with
                  | zero =>
                    exact ⟨vn, vkey, vty, vacs, ji, npInt, nidx, all, ctors, isRec, isRefl, lvl,
                      S.envLookupSome hbel, hbck, hnp_eq'.symm, rfl⟩
                  | succ j => exact hall_ext j (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ he)
                · cases hnil
            · exact False.elim (eval_abort_val_false hab)
          · exact False.elim (eval_abort_val_false (match_default_inv hmd))
        · rcases match_con_inv hmel2 with ⟨_, rfl, _, hab⟩ | ⟨_, hnil⟩
          · exact False.elim (eval_abort_val_false hab)
          · cases hnil
      · exact False.elim (hne [jn, encodeList rest] rfl (by simp))

/-- **O-NEST-1 (Theorem 3 — Auxiliary Block Construction & Occurrence Soundness):**
    1. `aux-ctors` instantiates every constructor of `J'` with universe substitution `subst`
       and parameter arguments `pargs`, naming them `Num n i`.
    2. `make-auxes` enforces the `max-auxes = 256` resource bound (`stL.length < 256`),
       and extends `stL` monotonically by one `Aux` per member of `J`'s mutual block.
    3. `occurrence` returns `(Some (MkPair st1 e'))` only when `e = J.{ls} args` for an
       `InductiveK` `J` of `env` with `np ≤ |args|`, all `a ∈ take np args` satisfy
       `bvars-below? a 0 = True` (no loose fields), `|ls| = |uparams(J)|`, and `e'` is
       `aux-app cx a (drop np args)`. -/
theorem O_NEST_1_make_auxes_sound {p : Prog} {S : NestSem p} (hp : NestProg p S) :
    (∀ {env us pv names reserved first n subst pargs : Val} {ctorsL : List Val} {i : Int} {v : Val},
      Eval p [("cx", Val.con "NestCtx" [env, us, pv, names, reserved, first]),
              ("n", n), ("ctors", encodeList ctorsL), ("i", Val.int i),
              ("subst", subst), ("pargs", pargs)]
        fn_aux_ctors.body (Result.val v) →
      ∃ acsL : List Val, v = encodeList acsL ∧ acsL.length = ctorsL.length) ∧
    (∀ {env us pv names reserved first j ls : Val} {stL pargsL : List Val} {v : Val},
      Eval p [("cx", Val.con "NestCtx" [env, us, pv, names, reserved, first]),
              ("st", encodeList stL), ("j", j), ("ls", ls), ("pargs", encodeList pargsL)]
        fn_make_auxes.body (Result.val v) →
      (stL.length : Int) < 256 ∧
      ∃ (c : Val) (allL extL : List Val),
        S.EnvLookup env j (some c) ∧
        v = encodeList (stL ++ extL) ∧
        extL.length = allL.length) ∧
    (∀ {env us pv names reserved first st e st1 e' : Val},
      Eval p [("cx", Val.con "NestCtx" [env, us, pv, names, reserved, first]),
              ("st", st), ("e", e)]
        fn_occurrence.body (Result.val (Val.con "Some" [Val.con "MkPair" [st1, e']])) →
      ∃ (j ls args : Val) (argsL : List Val) (np : Int) (nidx all ctors isRec isRefl lvl pargs c a : Val),
        Eval p [("e", e)] fn_app_head.body (Result.val (Val.con "Const" [j, ls])) ∧
        S.EnvLookup env j (some c) ∧
        Eval p [("c", c)] fn_constant_kind.body
          (Result.val (Val.con "InductiveK" [Val.int np, nidx, all, ctors, isRec, isRefl, lvl])) ∧
        Eval p [("e", e)] fn_app_args.body (Result.val (encodeList argsL)) ∧
        np ≤ (argsL.length : Int) ∧
        Eval p [("n", Val.int np), ("xs", encodeList argsL)] fn_take.body (Result.val pargs) ∧
        Eval p [("cx", Val.con "NestCtx" [env, us, pv, names, reserved, first]), ("a", a),
                ("idx", args)] fn_aux_app.body (Result.val e')) := by
  refine ⟨fun h => ?_, fun {env us pv names reserved first j ls stL pargsL v} h => ?_, fun {env us pv names reserved first st e st1 e'} h => ?_⟩
  · rcases eval_aux_ctors_sound hp h with ⟨acsL, rfl, hlen, _⟩; exact ⟨acsL, rfl, hlen⟩
  · rcases eval_matchE_inv h with ⟨vcx, hvcx, hmcx⟩; obtain rfl := eval_var_eq hvcx rfl
    rcases match_con_inv hmcx with ⟨a, heq, hl, hb⟩ | ⟨hne, _⟩
    · rcases a with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩ <;> try (cases hl)
      injection heq with _ ha; injection ha with h1 ha; injection ha with h2 ha
      injection ha with h3 ha; injection ha with h4 ha; injection ha with h5 ha; injection ha with h6 _
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
      rcases eval_matchE_inv hb with ⟨vle, hvle, hmle⟩
      rcases eval_global_inv hvle with ⟨vsle, dle, hvsle, hlle, _, hble⟩
      rw [hp.l_int_lt_eq] at hlle; injection hlle with hdle; subst hdle
      rcases evalList_2 hvsle with ⟨vmax, vlen, rfl, hvmax, hvlen⟩
      rcases eval_global_inv hvmax with ⟨vsmx, dmx, hvsmx, hlmx, _, hbmx⟩
      rw [hp.l_max_auxes] at hlmx; injection hlmx with hdmx; subst hdmx
      obtain rfl := evalList_0 hvsmx; obtain rfl := eval_int_inv hbmx
      rcases eval_global_inv hvlen with ⟨vsl, dl, hvsl, hll, _, hbl⟩
      rw [hp.l_length] at hll; injection hll with hdl; subst hdl
      rcases evalList_1 hvsl with ⟨vst0, rfl, hvst0⟩; obtain rfl := eval_var_eq hvst0 rfl
      have hlen_eq := eval_length_eq hp hbl; subst hlen_eq
      rcases eval_int_lt_eq_inv hp hble with ⟨x, y, hx, hy, hres⟩
      injection hx with hx'; injection hy with hy'; subst hx'; subst hy'
      rcases match_bool_inv hmle with ⟨rfl, hab⟩ | ⟨rfl, hF⟩
      · exact False.elim (eval_abort_val_false hab)
      · have hlt256 : (stL.length : Int) < 256 := by
          rcases hres with ⟨_, hbad⟩ | ⟨hlt, _⟩
          · simp at hbad
          · exact hlt
        rcases eval_matchE_inv hF with ⟨vel, hvel, hmel⟩
        rcases eval_global_inv hvel with ⟨vsel, del, hvsel, hlel, _, hbel⟩
        rw [hp.l_env_lookup] at hlel; injection hlel with hdel; subst hdel
        rcases evalList_2 hvsel with ⟨ve0, vj0, rfl, hve0, hvj0⟩
        obtain rfl := eval_var_eq hve0 rfl; obtain rfl := eval_var_eq hvj0 rfl
        rcases match_con_inv hmel with ⟨ac, rfl, hlc, hbc⟩ | ⟨_, hnil⟩
        · rcases ac with _ | ⟨c, _ | _⟩ <;> try (cases hlc)
          rcases eval_matchE_inv hbc with ⟨_, _, hmck⟩
          rcases match_con_inv hmck with ⟨ak, rfl, hlk, hbk⟩ | ⟨_, hnil2⟩
          · rcases ak with _ | ⟨np, _ | ⟨nidx, _ | ⟨all, _ | ⟨ctors, _ | ⟨isRec, _ | ⟨isRefl, _ | ⟨lvl, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlk)
            rcases eval_global_inv hbk with ⟨vsg, dg, hvsg, hlg, _, hbg⟩
            rw [hp.l_make_aux_list] at hlg; injection hlg with hdg; subst hdg
            rcases evalList_6 hvsg with ⟨vcx2, vst2, vall2, vsub2, vls2, vpa2, rfl, hvcx2, hvst2, hvall2, _, hvls2, hvpa2⟩
            obtain rfl := eval_var_eq hvcx2 rfl; obtain rfl := eval_var_eq hvst2 rfl
            obtain rfl := eval_var_eq hvall2 rfl; obtain rfl := eval_var_eq hvls2 rfl
            obtain rfl := eval_var_eq hvpa2 rfl
            -- Extract all = encodeList allL from make-aux-list succeeding
            have hall_list : ∃ allL, all = encodeList allL := by
              have aux : ∀ n0 {st0 mem0 res0 : Val},
                  EvalN p n0 [("cx", Val.con "NestCtx" [env, us, pv, names, reserved, first]),
                              ("st", st0), ("members", mem0), ("subst", vsub2), ("ls", ls), ("pargs", encodeList pargsL)]
                    fn_make_aux_list.body (Result.val res0) → ∃ l, mem0 = encodeList l := by
                intro n0; induction n0 using Nat.strongRecOn with
                | ind n0 ih0 =>
                  intro st0 mem0 res0 h0
                  rcases evalN_matchE_inv h0 with ⟨_, v0, rfl, hv0, hm0⟩; obtain rfl := evalN_var_eq hv0 rfl
                  rcases matchN_con_inv hm0 with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hm0'⟩
                  · rcases a0 with _ | _
                    · exact ⟨[], rfl⟩
                    · cases hl0
                  · rcases matchN_con_inv hm0' with ⟨_, a1, rfl, rfl, hl1, hb0⟩ | ⟨_, _, _, hnil3⟩
                    · rcases a1 with _ | ⟨jn, _ | ⟨rest, _ | _⟩⟩ <;> try (cases hl1)
                      rcases evalN_matchE_inv hb0 with ⟨_, _, rfl, _, hm1⟩
                      rcases matchN_con_inv hm1 with ⟨_, aci, rfl, rfl, hlci, hb1⟩ | ⟨_, rfl, _, hm1'⟩
                      · rcases aci with _ | ⟨_, _ | _⟩ <;> try (cases hlci)
                        rcases evalN_matchE_inv hb1 with ⟨_, _, rfl, _, hm2⟩
                        rcases matchN_con_inv hm2 with ⟨_, ak2, rfl, rfl, hlk2, hb2⟩ | ⟨_, rfl, _, hmd2⟩
                        · rcases ak2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlk2)
                          rcases evalN_matchE_inv hb2 with ⟨_, _, rfl, _, hm3⟩
                          rcases matchN_bool_inv hm3 with ⟨_, _, ⟨rfl, hT2⟩ | ⟨rfl, hab2⟩⟩
                          · rcases evalN_letE_inv hT2 with ⟨_, _, rfl, _, hlt1⟩
                            rcases evalN_letE_inv hlt1 with ⟨_, _, rfl, _, hlt2⟩
                            rcases evalN_matchE_inv hlt2 with ⟨_, _, rfl, _, hm4⟩
                            rcases matchN_con_inv hm4 with ⟨_, _, rfl, _, _, hab3⟩ | ⟨_, rfl, _, hm4'⟩
                            · exact False.elim (evalN_abort_val_false hab3)
                            · rcases matchN_con_inv hm4' with ⟨_, aty, rfl, _, hlty, hbty⟩ | ⟨_, _, _, hnil4⟩
                              · rcases aty with _ | ⟨_, _ | _⟩ <;> try (cases hlty)
                                rcases evalN_global_inv hbty with ⟨mg, vsg2, dg2, rfl, hvsg2, hlg2, _, hbg2⟩
                                rw [hp.l_make_aux_list] at hlg2; injection hlg2 with hdg2; subst hdg2
                                rcases evalListN_6 hvsg2 with ⟨_, _, _, _, _, _, vcx3, _, vr3, vsub3, vls3, vpa3, _, _, _, _, _, _, rfl, hvcx3, _, hvr3, hvsub3, hvls3, hvpa3⟩
                                obtain rfl := evalN_var_eq hvcx3 rfl; obtain rfl := evalN_var_eq hvr3 rfl
                                obtain rfl := evalN_var_eq hvsub3 rfl; obtain rfl := evalN_var_eq hvls3 rfl
                                obtain rfl := evalN_var_eq hvpa3 rfl
                                rcases ih0 mg (by omega) hbg2 with ⟨l, rfl⟩
                                exact ⟨jn :: l, rfl⟩
                              · cases hnil4
                          · exact False.elim (evalN_abort_val_false hab2)
                        · rcases matchN_default_inv hmd2 with ⟨_, _, hab2⟩; exact False.elim (evalN_abort_val_false hab2)
                      · rcases matchN_con_inv hm1' with ⟨_, _, rfl, _, _, hab2⟩ | ⟨_, _, _, hnil4⟩
                        · exact False.elim (evalN_abort_val_false hab2)
                        · cases hnil4
                    · cases hnil3
              rcases eval_to_evalN hbg with ⟨n0, hn0⟩; exact aux n0 hn0
            rcases hall_list with ⟨allL, rfl⟩
            rcases eval_make_aux_list_sound hp hbg with ⟨extL, rfl, hlen_ext, _⟩
            exact ⟨hlt256, c, allL, extL, S.envLookupSome hbel, rfl, hlen_ext⟩
          · cases hnil2
        · cases hnil
    · exact False.elim (hne _ rfl rfl)
  · -- occurrence soundness
    rcases eval_matchE_inv h with ⟨vcx, hvcx, hmcx⟩; obtain rfl := eval_var_eq hvcx rfl
    rcases match_con_inv hmcx with ⟨a, heq, hl, hb⟩ | ⟨hne, _⟩
    · rcases a with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩ <;> try (cases hl)
      injection heq with _ ha; injection ha with h1 ha; injection ha with h2 ha
      injection ha with h3 ha; injection ha with h4 ha; injection ha with h5 ha; injection ha with h6 _
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
      rcases eval_matchE_inv hb with ⟨vhd, hvhd, hmhd⟩
      rcases eval_global_inv hvhd with ⟨vsh, dh, hvsh, hlh, _, hbh⟩
      rw [hp.l_app_head] at hlh; injection hlh with hdh; subst hdh
      rcases evalList_1 hvsh with ⟨ve0, rfl, hve0⟩; obtain rfl := eval_var_eq hve0 rfl
      rcases match_con_inv hmhd with ⟨ac, rfl, hlc, hbc⟩ | ⟨_, hmd⟩
      · rcases ac with _ | ⟨j, _ | ⟨ls, _ | _⟩⟩ <;> try (cases hlc)
        rcases eval_matchE_inv hbc with ⟨vlk, hvlk, hmlk⟩
        rcases eval_global_inv hvlk with ⟨vslk, dlk, hvslk, hllk, _, hblk⟩
        rw [hp.l_lookup_kind] at hllk; injection hllk with hdlk; subst hdlk
        rcases evalList_2 hvslk with ⟨ve1, vj1, rfl, hve1, hvj1⟩
        obtain rfl := eval_var_eq hve1 rfl; obtain rfl := eval_var_eq hvj1 rfl
        rcases match_con_inv hmlk with ⟨ak, rfl, hlk, hbk⟩ | ⟨_, hmlk2⟩
        · rcases ak with _ | ⟨kv, _ | _⟩ <;> try (cases hlk)
          -- Extract env-lookup env j = Some c and constant-kind c = kv
          rcases eval_matchE_inv hblk with ⟨vel, hvel, hmel⟩
          rcases eval_global_inv hvel with ⟨vsel, del, hvsel, hlel, _, hbel⟩
          rw [hp.l_env_lookup] at hlel; injection hlel with hdel; subst hdel
          rcases evalList_2 hvsel with ⟨ve2, vj2, rfl, hve2, hvj2⟩
          obtain rfl := eval_var_eq hve2 rfl; obtain rfl := eval_var_eq hvj2 rfl
          rcases match_con_inv hmel with ⟨ac2, rfl, hlc2, hbc2⟩ | ⟨_, hmel2⟩
          · rcases ac2 with _ | ⟨c, _ | _⟩ <;> try (cases hlc2)
            rcases eval_con_inv hbc2 with ⟨vss, hvss, hseq⟩
            rcases evalList_1 hvss with ⟨vck, rfl, hvck⟩
            injection hseq with _ hsa; injection hsa with hkeq _; subst hkeq
            rcases eval_global_inv hvck with ⟨vsck, dck, hvsck, hlck, _, hbck⟩
            rw [hp.l_constant_kind] at hlck; injection hlck with hdck; subst hdck
            rcases evalList_1 hvsck with ⟨vc0, rfl, hvc0⟩; obtain rfl := eval_var_eq hvc0 rfl
            rcases eval_matchE_inv hbk with ⟨vk', hvk', hmk'⟩; obtain rfl := eval_var_eq hvk' rfl
            rcases match_con_inv hmk' with ⟨aik, rfl, hlik, hbik⟩ | ⟨_, hmd2⟩
            · rcases aik with _ | ⟨npv, _ | ⟨nidx, _ | ⟨all, _ | ⟨ctors, _ | ⟨isRec, _ | ⟨isRefl, _ | ⟨lvl, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlik)
              rcases eval_letE_inv hbik with ⟨vargs, hvargs, hbargs⟩
              rcases eval_global_inv hvargs with ⟨vsaa, daa, hvsaa, hlaa, _, hbaa⟩
              rw [hp.l_app_args] at hlaa; injection hlaa with hdaa; subst hdaa
              rcases evalList_1 hvsaa with ⟨ve3, rfl, hve3⟩; obtain rfl := eval_var_eq hve3 rfl
              rcases eval_matchE_inv hbargs with ⟨vcond, hvcond, hmcond⟩
              rcases match_bool_inv hmcond with ⟨rfl, hT⟩ | ⟨rfl, hF⟩
              · -- Extract np <= length args from `and`
                rcases eval_matchE_inv hvcond with ⟨vle, hvle, hmle⟩
                rcases match_bool_inv hmle with ⟨rfl, _⟩ | ⟨rfl, hbad⟩
                · rcases eval_global_inv hvle with ⟨vsle, dle, hvsle, hlle, _, hble⟩
                  rw [hp.l_int_lt_eq] at hlle; injection hlle with hdle; subst hdle
                  rcases evalList_2 hvsle with ⟨vnp0, vlen, rfl, hvnp0, hvlen⟩
                  obtain rfl := eval_var_eq hvnp0 rfl
                  rcases eval_global_inv hvlen with ⟨vsl, dl, hvsl, hll, _, hbl⟩
                  rw [hp.l_length] at hll; injection hll with hdl; subst hdl
                  rcases evalList_1 hvsl with ⟨va0, rfl, hva0⟩; obtain rfl := eval_var_eq hva0 rfl
                  -- Extract vargs = encodeList argsL from length succeeding
                  have hargs_list : ∃ argsL, vargs = encodeList argsL := by
                    have aux : ∀ n0 {xs0 res0 : Val},
                        EvalN p n0 [("xs", xs0)] fn_length.body (Result.val res0) → ∃ l, xs0 = encodeList l := by
                      intro n0; induction n0 using Nat.strongRecOn with
                      | ind n0 ih0 =>
                        intro xs0 res0 h0
                        rcases evalN_matchE_inv h0 with ⟨_, v0, rfl, hv0, hm0⟩; obtain rfl := evalN_var_eq hv0 rfl
                        rcases matchN_con_inv hm0 with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hm0'⟩
                        · rcases a0 with _ | _
                          · exact ⟨[], rfl⟩
                          · cases hl0
                        · rcases matchN_con_inv hm0' with ⟨_, a1, rfl, rfl, hl1, hb0⟩ | ⟨_, _, _, hnil⟩
                          · rcases a1 with _ | ⟨xh, _ | ⟨xt, _ | _⟩⟩ <;> try (cases hl1)
                            rcases evalN_prim_inv hb0 with ⟨_, vsp, rfl, hvsp, _⟩
                            rcases evalListN_2 hvsp with ⟨_, _, _, vtl, _, _, rfl, _, hvtl⟩
                            rcases evalN_global_inv hvtl with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                            rw [hp.l_length] at hlg; injection hlg with hdg; subst hdg
                            rcases evalListN_1 hvsg with ⟨_, vt0, _, rfl, hvt0⟩; obtain rfl := evalN_var_eq hvt0 rfl
                            rcases ih0 mg (by omega) hbg with ⟨l, rfl⟩
                            exact ⟨xh :: l, rfl⟩
                          · cases hnil
                    rcases eval_to_evalN hbl with ⟨n0, hn0⟩; exact aux n0 hn0
                  rcases hargs_list with ⟨argsL, rfl⟩
                  have hlen_eq := eval_length_eq hp hbl; subst hlen_eq
                  rcases eval_int_lt_eq_inv hp hble with ⟨np, y, rfl, hy, hres⟩
                  injection hy with hy'; subst hy'
                  have hnp_le : np ≤ (argsL.length : Int) := by
                    rcases hres with ⟨hle, _⟩ | ⟨_, hbad2⟩
                    · exact hle
                    · simp at hbad2
                  -- Unpack let pargs = take np args; cond ... else ...
                  rcases eval_letE_inv hT with ⟨vpargs, hvpargs, hbpargs⟩
                  rcases eval_global_inv hvpargs with ⟨vst, dt, hvst, hlt, _, hbt⟩
                  rw [hp.l_take] at hlt; injection hlt with hdt; subst hdt
                  rcases evalList_2 hvst with ⟨vnp1, va1, rfl, hvnp1, hva1⟩
                  obtain rfl := eval_var_eq hvnp1 rfl; obtain rfl := eval_var_eq hva1 rfl
                  rcases eval_matchE_inv hbpargs with ⟨_, _, hm1⟩
                  rcases match_bool_inv hm1 with ⟨_, hab1⟩ | ⟨_, hc2⟩
                  · exact False.elim (eval_abort_val_false hab1)
                  · rcases eval_matchE_inv hc2 with ⟨_, _, hm2⟩
                    rcases match_bool_inv hm2 with ⟨_, hab2⟩ | ⟨_, helse⟩
                    · exact False.elim (eval_abort_val_false hab2)
                    · rcases eval_letE_inv helse with ⟨vkey, _, hlt1⟩
                      rcases eval_letE_inv hlt1 with ⟨vst1, _, hlt2⟩
                      rcases eval_matchE_inv hlt2 with ⟨_, _, hmf⟩
                      rcases match_con_inv hmf with ⟨aa, _, hlaa2, hbaa2⟩ | ⟨_, hnil⟩
                      · rcases aa with _ | ⟨av, _ | _⟩ <;> try (cases hlaa2)
                        rcases eval_con_inv hbaa2 with ⟨vss2, hvss2, hseq2⟩
                        rcases evalList_1 hvss2 with ⟨vpr2, rfl, hvpr2⟩
                        rcases eval_con_inv hvpr2 with ⟨vspr2, hvspr2, rfl⟩
                        rcases evalList_2 hvspr2 with ⟨vs1', ve', rfl, hvs1', hve'⟩
                        obtain rfl := eval_var_eq hvs1' rfl
                        injection hseq2 with _ hsa2; injection hsa2 with hpr_eq _
                        injection hpr_eq with _ hpa2; injection hpa2 with _ hpa3; injection hpa3 with he'_eq _
                        subst he'_eq
                        rcases eval_global_inv hve' with ⟨vsau, dau, hvsau, hlau, _, hbau⟩
                        rw [hp.l_aux_app] at hlau; injection hlau with hdau; subst hdau
                        rcases evalList_3 hvsau with ⟨vcx2, va2, vidx, rfl, hvcx2, hva2, _⟩
                        obtain rfl := eval_var_eq hvcx2 rfl; obtain rfl := eval_var_eq hva2 rfl
                        exact ⟨j, ls, vidx, argsL, np, nidx, all, ctors, isRec, isRefl, lvl, vpargs, c, av,
                          hbh, S.envLookupSome hbel, hbck, hbaa, hnp_le, hbt, hbau⟩
                      · cases hnil
                · rcases eval_con_inv hbad with ⟨_, _, hbad2⟩; simp at hbad2
              · rcases eval_con_inv hF with ⟨_, _, hbad⟩; simp at hbad
            · rcases eval_con_inv (match_default_inv hmd2) with ⟨_, _, hbad⟩; simp at hbad
          · rcases match_con_inv hmel2 with ⟨_, rfl, _, hnone⟩ | ⟨_, hnil⟩
            · rcases eval_con_inv hnone with ⟨_, _, hbad⟩; simp at hbad
            · cases hnil
        · rcases match_con_inv hmlk2 with ⟨_, rfl, _, hnone⟩ | ⟨_, hnil⟩
          · rcases eval_con_inv hnone with ⟨_, _, hbad⟩; simp at hbad
          · cases hnil
      · rcases eval_con_inv (match_default_inv hmd) with ⟨_, _, hbad⟩; simp at hbad
    · exact False.elim (hne _ rfl rfl)

/-! ### 8. O-NEST-1 Top-Level Translation (`nested-translate`) -/

/-- **O-NEST-1 (Theorem 4 — Nested Translation Soundness):**
    If `nested-translate env us p (encodeList tsL) ⇓ (Some tr)`, then:
    - `tsL` is non-empty (`tsL = IndType n0 ty0 cs0 :: rest`);
    - `param-scope` opened `p` manifest `Pi` binders of `ty0` into `sp`;
    - `original-bodies` opened `p` manifest `Pi` binders of every original constructor;
    - `tr = Translation sp (encodeList tsL) (encodeList auxesL) ttypes bodies` with `auxesL ≠ []`
      (at least one nested occurrence was found and translated);
    - `ttypes` is `append (translated-types sp types torigs) (translated-auxes sp auxes taux)`;
    - `bodies` is `body-pairs origs torigs`. -/
theorem O_NEST_1_translate_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {env us pv : Val} {tsL : List Val} {tr : Val}
    (h : Eval p [("env", env), ("us", us), ("p", pv), ("types", encodeList tsL)]
      fn_nested_translate.body (Result.val (Val.con "Some" [tr]))) :
    ∃ (n0 ty0 cs0 : Val) (rest : List Val) (sp origs tnames cnames st1 torigs auxes taux ttypes bodies : Val),
      tsL = Val.con "IndType" [n0, ty0, cs0] :: rest ∧
      Eval p [("s", Val.con "Scope" [env, us, Val.con "Ctx" [Val.int 0, Val.con "Nil" []]]),
              ("ty", ty0), ("i", Val.int 0), ("p", pv)]
        fn_param_scope.body (Result.val (Val.con "Some" [sp])) ∧
      Eval p [("types", encodeList tsL), ("p", pv)]
        fn_original_bodies.body (Result.val (Val.con "Some" [origs])) ∧
      S.TypeNames (encodeList tsL) tnames ∧
      S.CtorNamesOfTypes (encodeList tsL) cnames ∧
      Eval p [("cx", Val.con "NestCtx" [env, us, pv, tnames, cnames, n0]),
              ("st", Val.con "Nil" []), ("origs", origs)]
        fn_translate_types.body (Result.val (Val.con "MkPair" [st1, torigs])) ∧
      Eval p [("cx", Val.con "NestCtx" [env, us, pv, tnames, cnames, n0]),
              ("st", st1), ("i", Val.int 0), ("acc", Val.con "Nil" [])]
        fn_translate_auxes.body (Result.val (Val.con "MkPair" [auxes, taux])) ∧
      auxes ≠ Val.con "Nil" [] ∧
      Eval p [("origs", origs), ("tcs", torigs)] fn_body_pairs.body (Result.val bodies) ∧
      tr = Val.con "Translation" [sp, encodeList tsL, auxes, ttypes, bodies] := by
  rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩; obtain rfl := eval_var_eq hvt rfl
  rcases match_con_inv hmt with ⟨a, heq, hl, hb⟩ | ⟨_, hnil⟩
  · rcases a with _ | ⟨t0, _ | ⟨restV, _ | _⟩⟩ <;> try (cases hl)
    cases tsL with
    | nil => simp [encodeList] at heq
    | cons t0' rest =>
      simp only [encodeList] at heq
      injection heq with _ ha; injection ha with ht0 ha2; injection ha2 with hrest _
      subst ht0; subst hrest
      rcases eval_matchE_inv hb with ⟨vt0, hvt0, hmt0⟩; obtain rfl := eval_var_eq hvt0 rfl
      rcases match_con_inv hmt0 with ⟨ai, rfl, hli, hbi⟩ | ⟨_, hnil2⟩
      · rcases ai with _ | ⟨n0, _ | ⟨ty0, _ | ⟨cs0, _ | _⟩⟩⟩ <;> try (cases hli)
        rcases eval_matchE_inv hbi with ⟨vps, hvps, hmps⟩
        rcases eval_global_inv hvps with ⟨vsps, dps, hvsps, hlps, _, hbps⟩
        rw [hp.l_param_scope] at hlps; injection hlps with hdps; subst hdps
        rcases evalList_4 hvsps with ⟨vsc, vty0, v0, vp0, rfl, hvsc, hvty0, hv0, hvp0⟩
        obtain rfl := eval_var_eq hvty0 rfl; obtain rfl := eval_int_inv hv0; obtain rfl := eval_var_eq hvp0 rfl
        rcases eval_con_inv hvsc with ⟨vssc, hvssc, rfl⟩
        rcases evalList_3 hvssc with ⟨ve0, vu0, vec, rfl, hve0, hvu0, hvec⟩
        obtain rfl := eval_var_eq hve0 rfl; obtain rfl := eval_var_eq hvu0 rfl
        rcases eval_global_inv hvec with ⟨vsec, dec, hvsec, hlec, _, hbec⟩
        rw [hp.l_empty_context] at hlec; injection hlec with hdec; subst hdec
        obtain rfl := evalList_0 hvsec
        rcases eval_con_inv hbec with ⟨vsctx, hvsctx, rfl⟩
        rcases evalList_2 hvsctx with ⟨vc0, vcn, rfl, hvc0, hvcn⟩
        obtain rfl := eval_int_inv hvc0
        rcases eval_con_inv hvcn with ⟨vsn0, hvsn0, rfl⟩; obtain rfl := evalList_0 hvsn0
        rcases match_con_inv hmps with ⟨_, rfl, _, hnone⟩ | ⟨_, hmps2⟩
        · rcases eval_con_inv hnone with ⟨_, _, hbad⟩; simp at hbad
        · rcases match_con_inv hmps2 with ⟨asp, rfl, hlsp, hbsp⟩ | ⟨_, hnil3⟩
          · rcases asp with _ | ⟨sp, _ | _⟩ <;> try (cases hlsp)
            rcases eval_matchE_inv hbsp with ⟨vob, hvob, hmob⟩
            rcases eval_global_inv hvob with ⟨vsob, dob, hvsob, hlob, _, hbob⟩
            rw [hp.l_original_bodies] at hlob; injection hlob with hdob; subst hdob
            rcases evalList_2 hvsob with ⟨vts1, vp1, rfl, hvts1, hvp1⟩
            obtain rfl := eval_var_eq hvts1 rfl; obtain rfl := eval_var_eq hvp1 rfl
            rcases match_con_inv hmob with ⟨_, rfl, _, hnone2⟩ | ⟨_, hmob2⟩
            · rcases eval_con_inv hnone2 with ⟨_, _, hbad⟩; simp at hbad
            · rcases match_con_inv hmob2 with ⟨aob, rfl, hlob2, hbob2⟩ | ⟨_, hnil4⟩
              · rcases aob with _ | ⟨origs, _ | _⟩ <;> try (cases hlob2)
                rcases eval_letE_inv hbob2 with ⟨vcx, hvcx, hbcx⟩
                rcases eval_con_inv hvcx with ⟨vscx, hvscx, rfl⟩
                rcases evalList_6 hvscx with ⟨ve2, vu2, vp2, vtn, vcn2, vn02, rfl, hve2, hvu2, hvp2, hvtn, hvcn2, hvn02⟩
                obtain rfl := eval_var_eq hve2 rfl; obtain rfl := eval_var_eq hvu2 rfl
                obtain rfl := eval_var_eq hvp2 rfl; obtain rfl := eval_var_eq hvn02 rfl
                rcases eval_global_inv hvtn with ⟨vstn, dtn, hvstn, hltn, hlentn, hbtn⟩
                rcases evalList_1 hvstn with ⟨vts2, rfl, hvts2⟩; obtain rfl := eval_var_eq hvts2 rfl
                have htn_ok := hp.typeNamesSound hltn hlentn hbtn
                rcases eval_global_inv hvcn2 with ⟨vscn, dcn, hvscn, hlcn, hlencn, hbcn⟩
                rcases evalList_1 hvscn with ⟨vts3, rfl, hvts3⟩; obtain rfl := eval_var_eq hvts3 rfl
                have hcn_ok := hp.ctorNamesOfTypesSound hlcn hlencn hbcn
                rcases eval_matchE_inv hbcx with ⟨vtt, hvtt, hmtt⟩
                rcases eval_global_inv hvtt with ⟨vstt, dtt, hvstt, hltt, _, hbtt⟩
                rw [hp.l_translate_types] at hltt; injection hltt with hdtt; subst hdtt
                rcases evalList_3 hvstt with ⟨vcx1, vnil1, vorigs1, rfl, hvcx1, hvnil1, hvorigs1⟩
                obtain rfl := eval_var_eq hvcx1 rfl; obtain rfl := eval_var_eq hvorigs1 rfl
                rcases eval_con_inv hvnil1 with ⟨vsn1, hvsn1, rfl⟩; obtain rfl := evalList_0 hvsn1
                rcases match_con_inv hmtt with ⟨att, rfl, hltt2, hbtt2⟩ | ⟨_, hnil5⟩
                · rcases att with _ | ⟨st1, _ | ⟨torigs, _ | _⟩⟩ <;> try (cases hltt2)
                  rcases eval_matchE_inv hbtt2 with ⟨vta, hvta, hmta⟩
                  rcases eval_global_inv hvta with ⟨vsta, dta, hvsta, hlta, _, hbta⟩
                  rw [hp.l_translate_auxes] at hlta; injection hlta with hdta; subst hdta
                  rcases evalList_4 hvsta with ⟨vcx2, vst1', v02, vnil2, rfl, hvcx2, hvst1', hv02, hvnil2⟩
                  obtain rfl := eval_var_eq hvcx2 rfl; obtain rfl := eval_var_eq hvst1' rfl
                  obtain rfl := eval_int_inv hv02
                  rcases eval_con_inv hvnil2 with ⟨vsn2, hvsn2, rfl⟩; obtain rfl := evalList_0 hvsn2
                  rcases match_con_inv hmta with ⟨ata, rfl, hlta2, hbta2⟩ | ⟨_, hnil6⟩
                  · rcases ata with _ | ⟨auxes, _ | ⟨taux, _ | _⟩⟩ <;> try (cases hlta2)
                    rcases eval_matchE_inv hbta2 with ⟨veq, hveq, hmeq⟩
                    rcases eval_prim_inv hveq with ⟨vsp, hvsp, hpr⟩
                    rcases evalList_2 hvsp with ⟨vaux0, vnil3, rfl, hvaux0, hvnil3⟩
                    obtain rfl := eval_var_eq hvaux0 rfl
                    rcases eval_con_inv hvnil3 with ⟨vsn3, hvsn3, rfl⟩; obtain rfl := evalList_0 hvsn3
                    rcases match_bool_inv hmeq with ⟨rfl, hT⟩ | ⟨rfl, hF⟩
                    · rcases eval_con_inv hT with ⟨_, _, hbad⟩; simp at hbad
                    · have hne_nil := evalPrim_eq_false hpr
                      rcases eval_con_inv hF with ⟨vss, hvss, hseq⟩
                      rcases evalList_1 hvss with ⟨vtr, rfl, hvtr⟩
                      injection hseq with _ hsa; injection hsa with htr_eq _; subst htr_eq
                      rcases eval_con_inv hvtr with ⟨vstr, hvstr, rfl⟩
                      rcases evalList_5 hvstr with ⟨vsp', vts', vaux', vttypes, vbodies, rfl, hvsp', hvts', hvaux', _, hvbodies⟩
                      obtain rfl := eval_var_eq hvsp' rfl; obtain rfl := eval_var_eq hvts' rfl
                      obtain rfl := eval_var_eq hvaux' rfl
                      rcases eval_global_inv hvbodies with ⟨vsbp, dbp, hvsbp, hlbp, _, hbbp⟩
                      rw [hp.l_body_pairs] at hlbp; injection hlbp with hdbp; subst hdbp
                      rcases evalList_2 hvsbp with ⟨vor2, vto2, rfl, hvor2, hvto2⟩
                      obtain rfl := eval_var_eq hvor2 rfl; obtain rfl := eval_var_eq hvto2 rfl
                      exact ⟨n0, ty0, cs0, rest, sp, origs, vtn, vcn2, st1, torigs, auxes, taux, vttypes, vbodies,
                        rfl, hbps, hbob, htn_ok, hcn_ok, hbtt, hbta, hne_nil, hbbp, rfl⟩
                  · cases hnil6
                · cases hnil5
              · cases hnil4
          · cases hnil3
      · cases hnil2
  · cases hnil

/-! ### 9. O-NEST-1 Auxiliary Recursor Freshness (`check-nested-fresh`) -/

/-- **O-NEST-1 (Theorem 5 — Auxiliary Recursor Freshness Soundness, I-FRESH):**
    If `check-nested-fresh env tr (encodeList allNames) (Val.int k) ⇓ v` where
    `tr = Translation sp (Cons (IndType n0 ty0 cs0) rest) (encodeList auxesL) types bodies`,
    then `v = True`, and for every `i` with `k ≤ i ≤ auxesL.length`, the auxiliary recursor
    name `I_1.rec_i = rec-k-name n0 i` is fresh in `env` (`S.EnvLookup env n none`) and
    disjoint from `allNames`. Moreover, distinct `i1 ≠ i2` yield distinct names
    (by `S.intDigitsInj`). -/
theorem O_NEST_1_check_nested_fresh_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {env sp n0 ty0 cs0 rest types bodies : Val} {auxesL allNames : List Val} {k : Int} {v : Val}
    (h : Eval p [("env", env),
                 ("tr", Val.con "Translation" [sp, Val.con "Cons" [Val.con "IndType" [n0, ty0, cs0], rest],
                                               encodeList auxesL, types, bodies]),
                 ("all-names", encodeList allNames), ("k", Val.int k)]
      fn_check_nested_fresh.body (Result.val v)) :
    v = Val.con "True" [] ∧
    ∀ i : Int, k ≤ i → i ≤ (auxesL.length : Int) →
      ∃ n ds ap,
        S.IntDigits i ds ∧
        Eval p [("xs", encodeList [Val.int 114, Val.int 101, Val.int 99, Val.int 95]), ("ys", ds)]
          fn_append.body (Result.val ap) ∧
        n = Val.con "Str" [n0, ap] ∧
        S.EnvLookup env n none ∧
        n ∉ allNames := by
  let tr := Val.con "Translation" [sp, Val.con "Cons" [Val.con "IndType" [n0, ty0, cs0], rest],
                                   encodeList auxesL, types, bodies]
  have aux : ∀ m {k0 : Int} {v0 : Val},
      EvalN p m [("env", env), ("tr", tr), ("all-names", encodeList allNames), ("k", Val.int k0)]
        fn_check_nested_fresh.body (Result.val v0) →
      v0 = Val.con "True" [] ∧
      ∀ i : Int, k0 ≤ i → i ≤ (auxesL.length : Int) →
        ∃ n ds ap, S.IntDigits i ds ∧
          Eval p [("xs", encodeList [Val.int 114, Val.int 101, Val.int 99, Val.int 95]), ("ys", ds)]
            fn_append.body (Result.val ap) ∧
          n = Val.con "Str" [n0, ap] ∧ S.EnvLookup env n none ∧ n ∉ allNames := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro k0 v0 hm
      rcases evalN_matchE_inv hm with ⟨_, vlt, rfl, hvlt, hmlt⟩
      rcases evalN_prim_inv hvlt with ⟨_, vsp, rfl, hvsp, hpr⟩
      rcases evalListN_2 hvsp with ⟨_, _, vlen, vk0, _, _, rfl, hvlen, hvk0⟩
      obtain rfl := evalN_var_eq hvk0 rfl
      rcases evalN_global_inv hvlen with ⟨_, vsl, dl, _, hvsl, hll, _, hbl⟩
      rw [hp.l_length] at hll; injection hll with hdl; subst hdl
      rcases evalListN_1 hvsl with ⟨_, vaux, _, rfl, hvaux⟩
      rcases evalN_global_inv hvaux with ⟨_, vst, dt, _, hvst, hlt, _, hbt⟩
      rw [hp.l_tr_auxes] at hlt; injection hlt with hdt; subst hdt
      rcases evalListN_1 hvst with ⟨_, vtr0, _, rfl, hvtr0⟩; obtain rfl := evalN_var_eq hvtr0 rfl
      have haux_eq := eval_tr_auxes_inv (evalN_to_eval hbt); subst haux_eq
      have hlen_eq := eval_length_eq hp (evalN_to_eval hbl); subst hlen_eq
      rcases matchN_bool_inv hmlt with ⟨m1, hm1, ⟨rfl, hT⟩ | ⟨rfl, hF⟩⟩
      · rcases evalPrim_lt_true hpr with ⟨z1, z2, h1, h2, hltz⟩
        injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'
        rcases evalN_con_inv hT with ⟨_, vs0, _, hvs0, rfl⟩; obtain rfl := evalListN_0 hvs0
        exact ⟨rfl, fun i hik hiL => False.elim (by omega)⟩
      · rcases evalPrim_lt_false hpr with ⟨z1, z2, h1, h2, hgez⟩
        injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'
        rcases evalN_letE_inv hF with ⟨_, vn, rfl, hvn, hb1⟩
        rcases evalN_global_inv hvn with ⟨_, vsr, dr, _, hvsr, hlr, _, hbr⟩
        rw [hp.l_rec_k_name] at hlr; injection hlr with hdr; subst hdr
        rcases evalListN_2 hvsr with ⟨_, _, vf, vk1, _, _, rfl, hvf, hvk1⟩
        obtain rfl := evalN_var_eq hvk1 rfl
        rcases evalN_global_inv hvf with ⟨_, vsf, df, _, hvsf, hlf, _, hbf⟩
        rw [hp.l_tr_first] at hlf; injection hlf with hdf; subst hdf
        rcases evalListN_1 hvsf with ⟨_, vtr1, _, rfl, hvtr1⟩; obtain rfl := evalN_var_eq hvtr1 rfl
        have hf_eq := eval_tr_first_inv (evalN_to_eval hbf)
        rw [hf_eq] at hbr
        rcases eval_rec_k_name_inv hp (evalN_to_eval hbr) with ⟨ds, ap, hdig, hap, rfl⟩
        -- Unpack `if (or (env-lookup env n == Some _) (member? n all-names)) (abort ...) (check-nested-fresh ... (+ k 1))`
        rcases evalN_matchE_inv hb1 with ⟨_, vor, rfl, hvor, hmor⟩
        rcases matchN_bool_inv hmor with ⟨_, _, ⟨rfl, hab⟩ | ⟨rfl, hrec⟩⟩
        · exact False.elim (evalN_abort_val_false hab)
        · -- `or` evaluated to False: both env-lookup = None and member? = False
          rcases evalN_matchE_inv hvor with ⟨_, vlkb, rfl, hvlkb, hmlkb⟩
          rcases matchN_bool_inv hmlkb with ⟨_, _, ⟨rfl, hT2⟩ | ⟨rfl, hF2⟩⟩
          · rcases evalN_con_inv hT2 with ⟨_, _, _, _, hbad⟩; simp at hbad
          · -- env-lookup returned None
            rcases evalN_matchE_inv hvlkb with ⟨_, vel, rfl, hvel, hmel⟩
            rcases evalN_global_inv hvel with ⟨_, vsel, del, _, hvsel, hlel, _, hbel⟩
            rw [hp.l_env_lookup] at hlel; injection hlel with hdel; subst hdel
            rcases evalListN_2 hvsel with ⟨_, _, ve0, vn0, _, _, rfl, hve0, hvn0⟩
            obtain rfl := evalN_var_eq hve0 rfl; obtain rfl := evalN_var_eq hvn0 rfl
            have hlk_none : S.EnvLookup env (Val.con "Str" [n0, ap]) none := by
              rcases matchN_con_inv hmel with ⟨_, _, rfl, _, _, hT3⟩ | ⟨_, rfl, _, hmel2⟩
              · rcases evalN_con_inv hT3 with ⟨_, _, _, _, hbad⟩; simp at hbad
              · rcases matchN_con_inv hmel2 with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, _, _, hnil⟩
                · rcases a0 with _ | _
                  · exact S.envLookupNone (evalN_to_eval hbel)
                  · cases hl0
                · cases hnil
            -- member? returned False
            rcases evalN_global_inv hF2 with ⟨_, vsm, dm, _, hvsm, hlm, _, hbm⟩
            rw [hp.l_member_p] at hlm; injection hlm with hdm; subst hdm
            rcases evalListN_2 hvsm with ⟨_, _, vn1, van1, _, _, rfl, hvn1, hvan1⟩
            obtain rfl := evalN_var_eq hvn1 rfl; obtain rfl := evalN_var_eq hvan1 rfl
            have hnotmem := eval_member_p_false hp (evalN_to_eval hbm)
            -- Recursive call
            rcases evalN_global_inv hrec with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
            rw [hp.l_check_nested_fresh] at hlg; injection hlg with hdg; subst hdg
            rcases evalListN_4 hvsg with ⟨_, _, _, _, ve2, vtr2, van2, vk2, _, _, _, _, rfl, hve2, hvtr2, hvan2, hvk2⟩
            obtain rfl := evalN_var_eq hve2 rfl; obtain rfl := evalN_var_eq hvtr2 rfl
            obtain rfl := evalN_var_eq hvan2 rfl
            rcases evalN_prim_inv hvk2 with ⟨_, vsa, _, hvsa, hpra⟩
            rcases evalListN_2 hvsa with ⟨_, _, vkk, v1, _, _, rfl, hvkk, hv1⟩
            obtain rfl := evalN_var_eq hvkk rfl; obtain rfl := evalN_int_inv hv1
            rcases evalPrim_add_inv hpra with ⟨_, _, ha1, ha2, rfl⟩
            injection ha1 with ha1'; injection ha2 with ha2'; subst ha1'; subst ha2'
            rcases ih mg (by omega) hbg with ⟨rfl, hrest⟩
            refine ⟨rfl, fun i hik hiL => ?_⟩
            by_cases hieq : i = k0
            · subst hieq; exact ⟨Val.con "Str" [n0, ap], ds, ap, hdig, hap, rfl, hlk_none, hnotmem⟩
            · exact hrest i (by omega) hiL
  rcases eval_to_evalN h with ⟨m, hm⟩
  exact aux m hm

/-! ### 10. O-NEST-1 Restoration (`restore-open`, `restore-app`, `restore-node`, `restore-closed`, `restore-rules`, `restore-gen`, `restore-gens`) -/

/-- Structural specification of `restore-app`: requires `take p (app-args e) = fvar-range 0 p`
    and applies `head` to `map (restore-open tr) (drop p (app-args e))`. -/
def RestoreAppSpec (p : Prog) (tr key head e r : Val) : Prop :=
  ∃ (pv args takeArgs dropArgs fvs mapped : Val),
    Eval p [("tr", tr)] fn_tr_p.body (Result.val pv) ∧
    Eval p [("e", e)] fn_app_args.body (Result.val args) ∧
    Eval p [("n", pv), ("xs", args)] fn_take.body (Result.val takeArgs) ∧
    Eval p [("lo", Val.int 0), ("hi", pv)] fn_fvar_range.body (Result.val fvs) ∧
    takeArgs = fvs ∧
    Eval p [("n", pv), ("xs", args)] fn_drop.body (Result.val dropArgs) ∧
    Eval p [("f", Val.closure ["x"] (Expr.global "restore-open" [Expr.var "tr", Expr.var "x"])
                  [("args", args), ("p", pv), ("tr", tr), ("key", key), ("head", head), ("e", e)]),
            ("xs", dropArgs)]
      fn_map_list.body (Result.val mapped) ∧
    Eval p [("f", head), ("args", mapped)] fn_apply_args.body (Result.val r)

/-- Structural specification of `restore-node` (when `app-head e` is not an aux type/ctor):
    maps `aux_k.rec.{ls} ↦ (rec-k-name first k).{ls}` and recurses via `restore-open` on subterms. -/
def RestoreNodeSpec (p : Prog) (tr e r : Val) : Prop :=
  (∃ n ls auxes k first rkn,
    e = Val.con "Const" [n, ls] ∧
    Eval p [("tr", tr)] fn_tr_auxes.body (Result.val auxes) ∧
    Eval p [("n", n), ("auxes", auxes), ("k", Val.int 1)] fn_aux_rec_index.body (Result.val (Val.con "Some" [k])) ∧
    Eval p [("tr", tr)] fn_tr_first.body (Result.val first) ∧
    Eval p [("first", first), ("k", k)] fn_rec_k_name.body (Result.val rkn) ∧
    r = Val.con "Const" [rkn, ls]) ∨
  (∃ n ls auxes,
    e = Val.con "Const" [n, ls] ∧
    Eval p [("tr", tr)] fn_tr_auxes.body (Result.val auxes) ∧
    Eval p [("n", n), ("auxes", auxes), ("k", Val.int 1)] fn_aux_rec_index.body (Result.val (Val.con "None" [])) ∧
    r = e) ∨
  (∃ f a f' a', e = Val.con "App" [f, a] ∧
    Eval p [("tr", tr), ("e", f)] fn_restore_open.body (Result.val f') ∧
    Eval p [("tr", tr), ("e", a)] fn_restore_open.body (Result.val a') ∧
    r = Val.con "App" [f', a']) ∨
  (∃ d b d' b', e = Val.con "Lam" [d, b] ∧
    Eval p [("tr", tr), ("e", d)] fn_restore_open.body (Result.val d') ∧
    Eval p [("tr", tr), ("e", b)] fn_restore_open.body (Result.val b') ∧
    r = Val.con "Lam" [d', b']) ∨
  (∃ d b d' b', e = Val.con "Pi" [d, b] ∧
    Eval p [("tr", tr), ("e", d)] fn_restore_open.body (Result.val d') ∧
    Eval p [("tr", tr), ("e", b)] fn_restore_open.body (Result.val b') ∧
    r = Val.con "Pi" [d', b']) ∨
  (∃ t v b t' v' b', e = Val.con "Let" [t, v, b] ∧
    Eval p [("tr", tr), ("e", t)] fn_restore_open.body (Result.val t') ∧
    Eval p [("tr", tr), ("e", v)] fn_restore_open.body (Result.val v') ∧
    Eval p [("tr", tr), ("e", b)] fn_restore_open.body (Result.val b') ∧
    r = Val.con "Let" [t', v', b']) ∨
  (∃ sn i x x', e = Val.con "Proj" [sn, i, x] ∧
    Eval p [("tr", tr), ("e", x)] fn_restore_open.body (Result.val x') ∧
    r = Val.con "Proj" [sn, i, x']) ∨
  (r = e)

/-- Structural specification of `restore-open`: dispatches aux types and aux constructors
    to `restore-app`, and all other expressions to `restore-node`. -/
def RestoreOpenSpec (p : Prog) (S : NestSem p) (tr e r : Val) : Prop :=
  (∃ n ls auxes an key j ty cs,
    Eval p [("e", e)] fn_app_head.body (Result.val (Val.con "Const" [n, ls])) ∧
    Eval p [("tr", tr)] fn_tr_auxes.body (Result.val auxes) ∧
    Eval p [("n", n), ("auxes", auxes)] fn_aux_of_type.body
      (Result.val (Val.con "Some" [Val.con "Aux" [an, key, j, ty, cs]])) ∧
    RestoreAppSpec p tr key key e r) ∨
  (∃ n ls auxes key jc hls kargs head,
    Eval p [("e", e)] fn_app_head.body (Result.val (Val.con "Const" [n, ls])) ∧
    Eval p [("tr", tr)] fn_tr_auxes.body (Result.val auxes) ∧
    Eval p [("n", n), ("auxes", auxes)] fn_aux_of_type.body (Result.val (Val.con "None" [])) ∧
    Eval p [("n", n), ("auxes", auxes)] fn_aux_of_ctor.body
      (Result.val (Val.con "Some" [Val.con "MkPair" [key, jc]])) ∧
    S.HeadLevels key hls ∧
    Eval p [("e", key)] fn_app_args.body (Result.val kargs) ∧
    Eval p [("f", Val.con "Const" [jc, hls]), ("args", kargs)] fn_apply_args.body (Result.val head) ∧
    RestoreAppSpec p tr key head e r) ∨
  RestoreNodeSpec p tr e r

private theorem eval_restore_app_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {tr key head e r : Val}
    (h : Eval p [("tr", tr), ("key", key), ("head", head), ("e", e)]
      fn_restore_app.body (Result.val r)) :
    RestoreAppSpec p tr key head e r := by
  rcases eval_letE_inv h with ⟨pv, hpv, hb1⟩
  rcases eval_global_inv hpv with ⟨vsp, dp, hvsp, hlp, _, hbp⟩
  rw [hp.l_tr_p] at hlp; injection hlp with hdp; subst hdp
  rcases evalList_1 hvsp with ⟨vtr0, rfl, hvtr0⟩; obtain rfl := eval_var_eq hvtr0 rfl
  rcases eval_letE_inv hb1 with ⟨args, hargs, hb2⟩
  rcases eval_global_inv hargs with ⟨vsa, da, hvsa, hla, _, hba⟩
  rw [hp.l_app_args] at hla; injection hla with hda; subst hda
  rcases evalList_1 hvsa with ⟨ve0, rfl, hve0⟩; obtain rfl := eval_var_eq hve0 rfl
  rcases eval_matchE_inv hb2 with ⟨veq, hveq, hmeq⟩
  rcases eval_prim_inv hveq with ⟨vseq, hvseq, hpr⟩
  rcases evalList_2 hvseq with ⟨vtk, vfv, rfl, hvtk, hvfv⟩
  rcases eval_global_inv hvtk with ⟨vstk, dtk, hvstk, hltk, _, hbtk⟩
  rw [hp.l_take] at hltk; injection hltk with hdtk; subst hdtk
  rcases evalList_2 hvstk with ⟨vp1, va1, rfl, hvp1, hva1⟩
  obtain rfl := eval_var_eq hvp1 rfl; obtain rfl := eval_var_eq hva1 rfl
  rcases eval_global_inv hvfv with ⟨vsfv, dfv, hvsfv, hlfv, _, hbfv⟩
  rw [hp.l_fvar_range] at hlfv; injection hlfv with hdfv; subst hdfv
  rcases evalList_2 hvsfv with ⟨v0, vp2, rfl, hv0, hvp2⟩
  obtain rfl := eval_int_inv hv0; obtain rfl := eval_var_eq hvp2 rfl
  rcases match_bool_inv hmeq with ⟨rfl, hT⟩ | ⟨rfl, hab⟩
  · have htk_eq := evalPrim_eq_true hpr
    rcases eval_global_inv hT with ⟨vsap, dap, hvsap, hlap, _, hbap⟩
    rw [hp.l_apply_args] at hlap; injection hlap with hdap; subst hdap
    rcases evalList_2 hvsap with ⟨vhd, vmp, rfl, hvhd, hvmp⟩
    obtain rfl := eval_var_eq hvhd rfl
    rcases eval_global_inv hvmp with ⟨vsmp, dmp, hvsmp, hlmp, _, hbmp⟩
    rw [hp.l_map_list] at hlmp; injection hlmp with hdmp; subst hdmp
    rcases evalList_2 hvsmp with ⟨vcl, vdr, rfl, hvcl, hvdr⟩
    obtain rfl := eval_lam_inv hvcl
    rcases eval_global_inv hvdr with ⟨vsdr, ddr, hvsdr, hldr, _, hbdr⟩
    rw [hp.l_drop] at hldr; injection hldr with hddr; subst hddr
    rcases evalList_2 hvsdr with ⟨vp3, va3, rfl, hvp3, hva3⟩
    obtain rfl := eval_var_eq hvp3 rfl; obtain rfl := eval_var_eq hva3 rfl
    exact ⟨pv, args, vtk, vdr, vfv, vmp, hbp, hba, hbtk, hbfv, htk_eq, hbdr, hbmp, hbap⟩
  · exact False.elim (eval_abort_val_false hab)

private theorem eval_restore_node_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {tr e r : Val}
    (h : Eval p [("tr", tr), ("e", e)] fn_restore_node.body (Result.val r)) :
    RestoreNodeSpec p tr e r := by
  rcases eval_matchE_inv h with ⟨ve, hve, hme⟩; obtain rfl := eval_var_eq hve rfl
  -- Const
  rcases match_con_inv hme with ⟨a, rfl, hl, hb⟩ | ⟨_, hme1⟩
  · rcases a with _ | ⟨n, _ | ⟨ls, _ | _⟩⟩ <;> try (cases hl)
    rcases eval_matchE_inv hb with ⟨vri, hvri, hmri⟩
    rcases eval_global_inv hvri with ⟨vsri, dri, hvsri, hlri, _, hbri⟩
    rw [hp.l_aux_rec_index] at hlri; injection hlri with hdri; subst hdri
    rcases evalList_3 hvsri with ⟨vn0, vaux, v1, rfl, hvn0, hvaux, hv1⟩
    obtain rfl := eval_var_eq hvn0 rfl; obtain rfl := eval_int_inv hv1
    rcases eval_global_inv hvaux with ⟨vsau, dau, hvsau, hlau, _, hbau⟩
    rw [hp.l_tr_auxes] at hlau; injection hlau with hdau; subst hdau
    rcases evalList_1 hvsau with ⟨vtr0, rfl, hvtr0⟩; obtain rfl := eval_var_eq hvtr0 rfl
    rcases match_con_inv hmri with ⟨ak, rfl, hlk, hbk⟩ | ⟨_, hmri2⟩
    · rcases ak with _ | ⟨k, _ | _⟩ <;> try (cases hlk)
      rcases eval_con_inv hbk with ⟨vsc, hvsc, rfl⟩
      rcases evalList_2 hvsc with ⟨vrkn, vls0, rfl, hvrkn, hvls0⟩
      obtain rfl := eval_var_eq hvls0 rfl
      rcases eval_global_inv hvrkn with ⟨vsrk, drk, hvsrk, hlrk, _, hbrk⟩
      rw [hp.l_rec_k_name] at hlrk; injection hlrk with hdrk; subst hdrk
      rcases evalList_2 hvsrk with ⟨vf, vk0, rfl, hvf, hvk0⟩; obtain rfl := eval_var_eq hvk0 rfl
      rcases eval_global_inv hvf with ⟨vsf, df, hvsf, hlf, _, hbf⟩
      rw [hp.l_tr_first] at hlf; injection hlf with hdf; subst hdf
      rcases evalList_1 hvsf with ⟨vtr1, rfl, hvtr1⟩; obtain rfl := eval_var_eq hvtr1 rfl
      exact Or.inl ⟨n, ls, vaux, k, vf, vrkn, rfl, hbau, hbri, hbf, hbrk, rfl⟩
    · rcases match_con_inv hmri2 with ⟨a0, rfl, hl0, hbn⟩ | ⟨_, hnil⟩
      · rcases a0 with _ | _
        · obtain rfl := eval_var_eq hbn rfl
          exact Or.inr (Or.inl ⟨n, ls, vaux, rfl, hbau, hbri, rfl⟩)
        · cases hl0
      · cases hnil
  -- App
  rcases match_con_inv hme1 with ⟨a, rfl, hl, hb⟩ | ⟨_, hme2⟩
  · rcases a with _ | ⟨f, _ | ⟨arg, _ | _⟩⟩ <;> try (cases hl)
    rcases eval_con_inv hb with ⟨vsc, hvsc, rfl⟩
    rcases evalList_2 hvsc with ⟨vf', va', rfl, hvf', hva'⟩
    rcases eval_global_inv hvf' with ⟨vsf, df, hvsf, hlf, _, hbf⟩
    rw [hp.l_restore_open] at hlf; injection hlf with hdf; subst hdf
    rcases evalList_2 hvsf with ⟨vt1, vf1, rfl, hvt1, hvf1⟩
    obtain rfl := eval_var_eq hvt1 rfl; obtain rfl := eval_var_eq hvf1 rfl
    rcases eval_global_inv hva' with ⟨vsa, da, hvsa, hla, _, hba⟩
    rw [hp.l_restore_open] at hla; injection hla with hda; subst hda
    rcases evalList_2 hvsa with ⟨vt2, va2, rfl, hvt2, hva2⟩
    obtain rfl := eval_var_eq hvt2 rfl; obtain rfl := eval_var_eq hva2 rfl
    exact Or.inr (Or.inr (Or.inl ⟨f, arg, vf', va', rfl, hbf, hba, rfl⟩))
  -- Lam
  rcases match_con_inv hme2 with ⟨a, rfl, hl, hb⟩ | ⟨_, hme3⟩
  · rcases a with _ | ⟨d, _ | ⟨b, _ | _⟩⟩ <;> try (cases hl)
    rcases eval_con_inv hb with ⟨vsc, hvsc, rfl⟩
    rcases evalList_2 hvsc with ⟨vd', vb', rfl, hvd', hvb'⟩
    rcases eval_global_inv hvd' with ⟨vsd, dd, hvsd, hld, _, hbd⟩
    rw [hp.l_restore_open] at hld; injection hld with hdd; subst hdd
    rcases evalList_2 hvsd with ⟨vt1, vd1, rfl, hvt1, hvd1⟩
    obtain rfl := eval_var_eq hvt1 rfl; obtain rfl := eval_var_eq hvd1 rfl
    rcases eval_global_inv hvb' with ⟨vsb, db, hvsb, hlb, _, hbb⟩
    rw [hp.l_restore_open] at hlb; injection hlb with hdb; subst hdb
    rcases evalList_2 hvsb with ⟨vt2, vb2, rfl, hvt2, hvb2⟩
    obtain rfl := eval_var_eq hvt2 rfl; obtain rfl := eval_var_eq hvb2 rfl
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, b, vd', vb', rfl, hbd, hbb, rfl⟩)))
  -- Pi
  rcases match_con_inv hme3 with ⟨a, rfl, hl, hb⟩ | ⟨_, hme4⟩
  · rcases a with _ | ⟨d, _ | ⟨b, _ | _⟩⟩ <;> try (cases hl)
    rcases eval_con_inv hb with ⟨vsc, hvsc, rfl⟩
    rcases evalList_2 hvsc with ⟨vd', vb', rfl, hvd', hvb'⟩
    rcases eval_global_inv hvd' with ⟨vsd, dd, hvsd, hld, _, hbd⟩
    rw [hp.l_restore_open] at hld; injection hld with hdd; subst hdd
    rcases evalList_2 hvsd with ⟨vt1, vd1, rfl, hvt1, hvd1⟩
    obtain rfl := eval_var_eq hvt1 rfl; obtain rfl := eval_var_eq hvd1 rfl
    rcases eval_global_inv hvb' with ⟨vsb, db, hvsb, hlb, _, hbb⟩
    rw [hp.l_restore_open] at hlb; injection hlb with hdb; subst hdb
    rcases evalList_2 hvsb with ⟨vt2, vb2, rfl, hvt2, hvb2⟩
    obtain rfl := eval_var_eq hvt2 rfl; obtain rfl := eval_var_eq hvb2 rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, b, vd', vb', rfl, hbd, hbb, rfl⟩))))
  -- Let
  rcases match_con_inv hme4 with ⟨a, rfl, hl, hb⟩ | ⟨_, hme5⟩
  · rcases a with _ | ⟨t, _ | ⟨v, _ | ⟨b, _ | _⟩⟩⟩ <;> try (cases hl)
    rcases eval_con_inv hb with ⟨vsc, hvsc, rfl⟩
    rcases evalList_3 hvsc with ⟨vt', vv', vb', rfl, hvt', hvv', hvb'⟩
    rcases eval_global_inv hvt' with ⟨vst, dt, hvst, hlt, _, hbt⟩
    rw [hp.l_restore_open] at hlt; injection hlt with hdt; subst hdt
    rcases evalList_2 hvst with ⟨vtr1, vt1, rfl, hvtr1, hvt1⟩
    obtain rfl := eval_var_eq hvtr1 rfl; obtain rfl := eval_var_eq hvt1 rfl
    rcases eval_global_inv hvv' with ⟨vsv, dv, hvsv, hlv, _, hbv⟩
    rw [hp.l_restore_open] at hlv; injection hlv with hdv; subst hdv
    rcases evalList_2 hvsv with ⟨vtr2, vv2, rfl, hvtr2, hvv2⟩
    obtain rfl := eval_var_eq hvtr2 rfl; obtain rfl := eval_var_eq hvv2 rfl
    rcases eval_global_inv hvb' with ⟨vsb, db, hvsb, hlb, _, hbb⟩
    rw [hp.l_restore_open] at hlb; injection hlb with hdb; subst hdb
    rcases evalList_2 hvsb with ⟨vtr3, vb3, rfl, hvtr3, hvb3⟩
    obtain rfl := eval_var_eq hvtr3 rfl; obtain rfl := eval_var_eq hvb3 rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, v, b, vt', vv', vb', rfl, hbt, hbv, hbb, rfl⟩)))))
  -- Proj
  rcases match_con_inv hme5 with ⟨a, rfl, hl, hb⟩ | ⟨_, hme6⟩
  · rcases a with _ | ⟨sn, _ | ⟨i, _ | ⟨x, _ | _⟩⟩⟩ <;> try (cases hl)
    rcases eval_con_inv hb with ⟨vsc, hvsc, rfl⟩
    rcases evalList_3 hvsc with ⟨vsn', vi', vx', rfl, hvsn', hvi', hvx'⟩
    obtain rfl := eval_var_eq hvsn' rfl; obtain rfl := eval_var_eq hvi' rfl
    rcases eval_global_inv hvx' with ⟨vsx, dx, hvsx, hlx, _, hbx⟩
    rw [hp.l_restore_open] at hlx; injection hlx with hdx; subst hdx
    rcases evalList_2 hvsx with ⟨vtr1, vx1, rfl, hvtr1, hvx1⟩
    obtain rfl := eval_var_eq hvtr1 rfl; obtain rfl := eval_var_eq hvx1 rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sn, i, x, vx', rfl, hbx, rfl⟩))))))
  -- Default
  · obtain rfl := eval_var_eq (match_default_inv hme6) rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private theorem eval_restore_open_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {tr e r : Val}
    (h : Eval p [("tr", tr), ("e", e)] fn_restore_open.body (Result.val r)) :
    RestoreOpenSpec p S tr e r := by
  rcases eval_matchE_inv h with ⟨vhd, hvhd, hmhd⟩
  rcases eval_global_inv hvhd with ⟨vsh, dh, hvsh, hlh, _, hbh⟩
  rw [hp.l_app_head] at hlh; injection hlh with hdh; subst hdh
  rcases evalList_1 hvsh with ⟨ve0, rfl, hve0⟩; obtain rfl := eval_var_eq hve0 rfl
  rcases match_con_inv hmhd with ⟨ac, rfl, hlc, hbc⟩ | ⟨_, hmd⟩
  · rcases ac with _ | ⟨n, _ | ⟨ls, _ | _⟩⟩ <;> try (cases hlc)
    rcases eval_matchE_inv hbc with ⟨vat, hvat, hmat⟩
    rcases eval_global_inv hvat with ⟨vsat, dat, hvsat, hlat, _, hbat⟩
    rw [hp.l_aux_of_type] at hlat; injection hlat with hdat; subst hdat
    rcases evalList_2 hvsat with ⟨vn0, vaux, rfl, hvn0, hvaux⟩; obtain rfl := eval_var_eq hvn0 rfl
    rcases eval_global_inv hvaux with ⟨vsau, dau, hvsau, hlau, _, hbau⟩
    rw [hp.l_tr_auxes] at hlau; injection hlau with hdau; subst hdau
    rcases evalList_1 hvsau with ⟨vtr0, rfl, hvtr0⟩; obtain rfl := eval_var_eq hvtr0 rfl
    rcases match_con_inv hmat with ⟨aa, rfl, hla, hba⟩ | ⟨_, hmat2⟩
    · rcases aa with _ | ⟨av, _ | _⟩ <;> try (cases hla)
      rcases eval_matchE_inv hba with ⟨vav, hvav, hmav⟩; obtain rfl := eval_var_eq hvav rfl
      rcases match_con_inv hmav with ⟨aaux, rfl, hlaux, hbaux⟩ | ⟨_, hnil⟩
      · rcases aaux with _ | ⟨an, _ | ⟨key, _ | ⟨j, _ | ⟨ty, _ | ⟨cs, _ | _⟩⟩⟩⟩⟩ <;> try (cases hlaux)
        rcases eval_global_inv hbaux with ⟨vsra, dra, hvsra, hlra, _, hbra⟩
        rw [hp.l_restore_app] at hlra; injection hlra with hdra; subst hdra
        rcases evalList_4 hvsra with ⟨vt1, vk1, vk2, ve1, rfl, hvt1, hvk1, hvk2, hve1⟩
        obtain rfl := eval_var_eq hvt1 rfl; obtain rfl := eval_var_eq hvk1 rfl
        obtain rfl := eval_var_eq hvk2 rfl; obtain rfl := eval_var_eq hve1 rfl
        exact Or.inl ⟨n, ls, vaux, an, key, j, ty, cs, hbh, hbau, hbat, eval_restore_app_sound hp hbra⟩
      · cases hnil
    · rcases match_con_inv hmat2 with ⟨a0, rfl, hl0, hbn⟩ | ⟨_, hnil⟩
      · rcases a0 with _ | _ <;> try (cases hl0)
        rcases eval_matchE_inv hbn with ⟨vac, hvac, hmac⟩
        rcases eval_global_inv hvac with ⟨vsac, dac, hvsac, hlac, _, hbac⟩
        rw [hp.l_aux_of_ctor] at hlac; injection hlac with hdac; subst hdac
        rcases evalList_2 hvsac with ⟨vn1, vaux1, rfl, hvn1, hvaux1⟩; obtain rfl := eval_var_eq hvn1 rfl
        rcases eval_global_inv hvaux1 with ⟨vsau1, dau1, hvsau1, hlau1, _, hbau1⟩
        rw [hp.l_tr_auxes] at hlau1; injection hlau1 with hdau1; subst hdau1
        rcases evalList_1 hvsau1 with ⟨vtr1, rfl, hvtr1⟩; obtain rfl := eval_var_eq hvtr1 rfl
        rcases match_con_inv hmac with ⟨apr, rfl, hlpr, hbpr⟩ | ⟨_, hmac2⟩
        · rcases apr with _ | ⟨pr, _ | _⟩ <;> try (cases hlpr)
          rcases eval_matchE_inv hbpr with ⟨vpr, hvpr, hmpr⟩; obtain rfl := eval_var_eq hvpr rfl
          rcases match_con_inv hmpr with ⟨akj, rfl, hlkj, hbkj⟩ | ⟨_, hnil2⟩
          · rcases akj with _ | ⟨key, _ | ⟨jc, _ | _⟩⟩ <;> try (cases hlkj)
            rcases eval_global_inv hbkj with ⟨vsra, dra, hvsra, hlra, _, hbra⟩
            rw [hp.l_restore_app] at hlra; injection hlra with hdra; subst hdra
            rcases evalList_4 hvsra with ⟨vt2, vk2, vhd2, ve2, rfl, hvt2, hvk2, hvhd2, hve2⟩
            obtain rfl := eval_var_eq hvt2 rfl; obtain rfl := eval_var_eq hvk2 rfl
            obtain rfl := eval_var_eq hve2 rfl
            rcases eval_global_inv hvhd2 with ⟨vsap, dap, hvsap, hlap, _, hbap⟩
            rw [hp.l_apply_args] at hlap; injection hlap with hdap; subst hdap
            rcases evalList_2 hvsap with ⟨vcon, vka, rfl, hvcon, hvka⟩
            rcases eval_con_inv hvcon with ⟨vsc, hvsc, rfl⟩
            rcases evalList_2 hvsc with ⟨vjc0, vhls, rfl, hvjc0, hvhls⟩; obtain rfl := eval_var_eq hvjc0 rfl
            rcases eval_global_inv hvhls with ⟨vshl, dhl, hvshl, hlhl, hlenhl, hbhl⟩
            rcases evalList_1 hvshl with ⟨vk3, rfl, hvk3⟩; obtain rfl := eval_var_eq hvk3 rfl
            have hhl_ok := hp.headLevelsSound hlhl hlenhl hbhl
            rcases eval_global_inv hvka with ⟨vska, dka, hvska, hlka, _, hbka⟩
            rw [hp.l_app_args] at hlka; injection hlka with hdka; subst hdka
            rcases evalList_1 hvska with ⟨vk4, rfl, hvk4⟩; obtain rfl := eval_var_eq hvk4 rfl
            exact Or.inr (Or.inl ⟨n, ls, vaux, key, jc, vhls, vka, vhd2, hbh, hbau, hbat,
              by have hvaux_eq : vaux1 = vaux := by
                   rcases eval_matchE_inv hbau with ⟨v1, hv1, hm1⟩; obtain rfl := eval_var_eq hv1 rfl
                   rcases eval_matchE_inv hbau1 with ⟨v2, hv2, hm2⟩; obtain rfl := eval_var_eq hv2 rfl
                   rcases match_con_inv hm1 with ⟨a1, h1, hl1, hb1⟩ | ⟨_, hnil3⟩
                   · rcases a1 with _ | ⟨_, _ | ⟨_, _ | ⟨x1, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> try (cases hl1)
                     rcases match_con_inv hm2 with ⟨a2, h2, hl2, hb2⟩ | ⟨_, hnil4⟩
                     · rcases a2 with _ | ⟨_, _ | ⟨_, _ | ⟨x2, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> try (cases hl2)
                       rw [h1] at h2
                       injection h2 with _ ha; injection ha with _ ha; injection ha with _ ha; injection ha with hx _
                       obtain rfl := eval_var_eq hb1 rfl; obtain rfl := eval_var_eq hb2 rfl
                       exact hx.symm
                     · cases hnil4
                   · cases hnil3
                 rw [← hvaux_eq]; exact hbac,
              hhl_ok, hbka, hbap, eval_restore_app_sound hp hbra⟩)
          · cases hnil2
        · rcases match_con_inv hmac2 with ⟨a0', rfl, hl0', hbn2⟩ | ⟨_, hnil2⟩
          · rcases a0' with _ | _ <;> try (cases hl0')
            rcases eval_global_inv hbn2 with ⟨vsrn, drn, hvsrn, hlrn, _, hbrn⟩
            rw [hp.l_restore_node] at hlrn; injection hlrn with hdrn; subst hdrn
            rcases evalList_2 hvsrn with ⟨vt3, ve3, rfl, hvt3, hve3⟩
            obtain rfl := eval_var_eq hvt3 rfl; obtain rfl := eval_var_eq hve3 rfl
            exact Or.inr (Or.inr (eval_restore_node_sound hp hbrn))
          · cases hnil2
      · cases hnil
  · rcases eval_global_inv (match_default_inv hmd) with ⟨vsrn, drn, hvsrn, hlrn, _, hbrn⟩
    rw [hp.l_restore_node] at hlrn; injection hlrn with hdrn; subst hdrn
    rcases evalList_2 hvsrn with ⟨vt3, ve3, rfl, hvt3, hve3⟩
    obtain rfl := eval_var_eq hvt3 rfl; obtain rfl := eval_var_eq hve3 rfl
    exact Or.inr (Or.inr (eval_restore_node_sound hp hbrn))

/-- `restore-closed` at `i = 0` enforces that NO auxiliary type, constructor, or recursor
    name remains in the restored expression (`mentions? r (tr-aux-names tr) = False`). -/
private theorem eval_restore_closed_no_aux {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {tr e r : Val}
    (h : Eval p [("tr", tr), ("e", e), ("i", Val.int 0)] fn_restore_closed.body (Result.val r)) :
    ∃ auxNames,
      Eval p [("tr", tr)] fn_tr_aux_names.body (Result.val auxNames) ∧
      Eval p [("e", r), ("names", auxNames)] fn_mentions_p.body (Result.val (Val.con "False" [])) := by
  rcases eval_letE_inv h with ⟨vr, _, hb1⟩
  rcases eval_matchE_inv hb1 with ⟨vcond, hvcond, hmcond⟩
  rcases match_bool_inv hmcond with ⟨rfl, hab⟩ | ⟨rfl, hret⟩
  · exact False.elim (eval_abort_val_false hab)
  · obtain rfl := eval_var_eq hret rfl
    rcases eval_matchE_inv hvcond with ⟨veq0, hveq0, hmeq0⟩
    rcases eval_prim_inv hveq0 with ⟨vsp, hvsp, hpr⟩
    rcases evalList_2 hvsp with ⟨vi0, v0, rfl, hvi0, hv0⟩
    obtain rfl := eval_var_eq hvi0 rfl; obtain rfl := eval_int_inv hv0
    rcases match_bool_inv hmeq0 with ⟨rfl, hment⟩ | ⟨rfl, _⟩
    · rcases eval_global_inv hment with ⟨vsm, dm, hvsm, hlm, _, hbm⟩
      rw [hp.l_mentions_p] at hlm; injection hlm with hdm; subst hdm
      rcases evalList_2 hvsm with ⟨vr0, vauxn, rfl, hvr0, hvauxn⟩
      obtain rfl := eval_var_eq hvr0 rfl
      rcases eval_global_inv hvauxn with ⟨vsan, dan, hvsan, hlan, _, hban⟩
      rw [hp.l_tr_aux_names] at hlan; injection hlan with hdan; subst hdan
      rcases evalList_1 hvsan with ⟨vtr0, rfl, hvtr0⟩; obtain rfl := eval_var_eq hvtr0 rfl
      exact ⟨vauxn, hban, hbm⟩
    · simp [evalPrim, boolVal] at hpr

private theorem eval_restore_rules_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {tr aux : Val} {rulesL : List Val} {v : Val}
    (h : Eval p [("tr", tr), ("rules", encodeList rulesL), ("aux", aux)]
      fn_restore_rules.body (Result.val v)) :
    ∃ rulesL' : List Val, v = encodeList rulesL' ∧ rulesL'.length = rulesL.length ∧
      ∀ (i : Nat) (h1 : i < rulesL.length) (h2 : i < rulesL'.length),
        ∃ ctor nf rhs ctor' rhs' auxNames,
          rulesL[i] = Val.con "Rule" [ctor, nf, rhs] ∧
          rulesL'[i] = Val.con "Rule" [ctor', nf, rhs'] ∧
          Eval p [("tr", tr), ("e", rhs), ("i", Val.int 0)] fn_restore_closed.body (Result.val rhs') ∧
          Eval p [("tr", tr)] fn_tr_aux_names.body (Result.val auxNames) ∧
          Eval p [("e", rhs'), ("names", auxNames)] fn_mentions_p.body (Result.val (Val.con "False" [])) ∧
          ((aux = Val.con "True" [] ∧ ∃ auxes key,
              Eval p [("tr", tr)] fn_tr_auxes.body (Result.val auxes) ∧
              Eval p [("n", ctor), ("auxes", auxes)] fn_aux_of_ctor.body
                (Result.val (Val.con "Some" [Val.con "MkPair" [key, ctor']]))) ∨
           (aux = Val.con "False" [] ∧ ctor' = ctor)) := by
  rcases eval_global_inv h with ⟨vsm, dm, hvsm, hlm, _, hbm⟩
  rw [hp.l_map_list] at hlm; injection hlm with hdm; subst hdm
  rcases evalList_2 hvsm with ⟨vcl, vr0, rfl, hvcl, hvr0⟩
  obtain rfl := eval_lam_inv hvcl; obtain rfl := eval_var_eq hvr0 rfl
  rcases eval_map_list_sound hp hbm with ⟨rulesL', rfl, hlen, hall⟩
  refine ⟨rulesL', rfl, hlen, fun i h1 h2 => ?_⟩
  rcases hall i h1 h2 with ⟨ps, body, cenv, hcleq, _, hcb⟩
  injection hcleq with hps hbd hce; subst hps; subst hbd; subst hce
  rcases eval_matchE_inv hcb with ⟨vr, hvr, hmr⟩; obtain rfl := eval_var_eq hvr rfl
  rcases match_con_inv hmr with ⟨ar, hr, hlr, hbr⟩ | ⟨_, hnil⟩
  · rcases ar with _ | ⟨ctor, _ | ⟨nf, _ | ⟨rhs, _ | _⟩⟩⟩ <;> try (cases hlr)
    rcases eval_con_inv hbr with ⟨vsc, hvsc, hreq⟩
    rcases evalList_3 hvsc with ⟨vctor', vnf', vrhs', rfl, hvctor', hvnf', hvrhs'⟩
    obtain rfl := eval_var_eq hvnf' rfl
    rcases eval_global_inv hvrhs' with ⟨vsrc, drc, hvsrc, hlrc, _, hbrc⟩
    rw [hp.l_restore_closed] at hlrc; injection hlrc with hdrc; subst hdrc
    rcases evalList_3 hvsrc with ⟨vtr1, vrhs1, v0, rfl, hvtr1, hvrhs1, hv0⟩
    obtain rfl := eval_var_eq hvtr1 rfl; obtain rfl := eval_var_eq hvrhs1 rfl; obtain rfl := eval_int_inv hv0
    rcases eval_restore_closed_no_aux hp hbrc with ⟨auxNames, han, hnoaux⟩
    rcases eval_matchE_inv hvctor' with ⟨vaux, hvaux, hmaux⟩; obtain rfl := eval_var_eq hvaux rfl
    rcases match_bool_inv hmaux with ⟨rfl, hT⟩ | ⟨rfl, hF⟩
    · rcases eval_matchE_inv hT with ⟨vac, hvac, hmac⟩
      rcases eval_global_inv hvac with ⟨vsac, dac, hvsac, hlac, _, hbac⟩
      rw [hp.l_aux_of_ctor] at hlac; injection hlac with hdac; subst hdac
      rcases evalList_2 hvsac with ⟨vct0, vauxes, rfl, hvct0, hvauxes⟩; obtain rfl := eval_var_eq hvct0 rfl
      rcases eval_global_inv hvauxes with ⟨vsau, dau, hvsau, hlau, _, hbau⟩
      rw [hp.l_tr_auxes] at hlau; injection hlau with hdau; subst hdau
      rcases evalList_1 hvsau with ⟨vtr2, rfl, hvtr2⟩; obtain rfl := eval_var_eq hvtr2 rfl
      rcases match_con_inv hmac with ⟨apr, rfl, hlpr, hbpr⟩ | ⟨_, hmac2⟩
      · rcases apr with _ | ⟨pr, _ | _⟩ <;> try (cases hlpr)
        rcases eval_matchE_inv hbpr with ⟨vpr, hvpr, hmpr⟩; obtain rfl := eval_var_eq hvpr rfl
        rcases match_con_inv hmpr with ⟨akj, rfl, hlkj, hbkj⟩ | ⟨_, hnil2⟩
        · rcases akj with _ | ⟨key, _ | ⟨jc, _ | _⟩⟩ <;> try (cases hlkj)
          obtain rfl := eval_var_eq hbkj rfl
          exact ⟨ctor, nf, rhs, jc, vrhs', auxNames, hr, hreq, hbrc, han, hnoaux,
            Or.inl ⟨rfl, vauxes, key, hbau, hbac⟩⟩
        · cases hnil2
      · rcases match_con_inv hmac2 with ⟨_, rfl, _, hab⟩ | ⟨_, hnil2⟩
        · exact False.elim (eval_abort_val_false hab)
        · cases hnil2
    · obtain rfl := eval_var_eq hF rfl
      exact ⟨ctor, nf, rhs, ctor, vrhs', auxNames, hr, hreq, hbrc, han, hnoaux, Or.inr ⟨rfl, rfl⟩⟩
  · cases hnil

/-- **O-NEST-1 (Theorem 6 — Restoration Soundness: 3-fn mutual SCC + `restore-closed` + `restore-rules` + `restore-gens`):**
    1. `restore-app` checks `take p (app-args e) = fvar-range 0 p` and restores remaining args;
    2. `restore-node` replaces `aux_k.rec.{ls} ↦ (rec-k-name first k).{ls}` and recurses via `restore-open`;
    3. `restore-open` dispatches auxiliary types/constructors to `restore-app` and others to `restore-node`;
    4. `restore-closed` at `i = 0` guarantees zero auxiliary names remain (`mentions? r (tr-aux-names tr) = False`);
    5. `restore-rules` restores all rule RHSs (zero aux names) and maps aux rule constructors to `J`'s constructors;
    6. `restore-gens` restores all recursor constants (preserving original recursors for `j < m`, renaming
       auxiliary recursors to `I_1.rec_(j-m+1)` over `J'` for `m ≤ j`, with zero aux names in recursor types,
       rule RHSs, and rule types). -/
theorem O_NEST_1_restore_sound {p : Prog} {S : NestSem p} (hp : NestProg p S) :
    (∀ {tr key head e r : Val},
      Eval p [("tr", tr), ("key", key), ("head", head), ("e", e)] fn_restore_app.body (Result.val r) →
      RestoreAppSpec p tr key head e r) ∧
    (∀ {tr e r : Val},
      Eval p [("tr", tr), ("e", e)] fn_restore_node.body (Result.val r) →
      RestoreNodeSpec p tr e r) ∧
    (∀ {tr e r : Val},
      Eval p [("tr", tr), ("e", e)] fn_restore_open.body (Result.val r) →
      RestoreOpenSpec p S tr e r) ∧
    (∀ {tr e r : Val},
      Eval p [("tr", tr), ("e", e), ("i", Val.int 0)] fn_restore_closed.body (Result.val r) →
      ∃ auxNames,
        Eval p [("tr", tr)] fn_tr_aux_names.body (Result.val auxNames) ∧
        Eval p [("e", r), ("names", auxNames)] fn_mentions_p.body (Result.val (Val.con "False" []))) ∧
    (∀ {tr aux : Val} {rulesL : List Val} {v : Val},
      Eval p [("tr", tr), ("rules", encodeList rulesL), ("aux", aux)] fn_restore_rules.body (Result.val v) →
      ∃ rulesL' : List Val, v = encodeList rulesL' ∧ rulesL'.length = rulesL.length) ∧
    (∀ {tr axioms : Val} {gensL : List Val} {j m : Int} {v : Val},
      Eval p [("tr", tr), ("gens", encodeList gensL), ("j", Val.int j), ("m", Val.int m), ("axioms", axioms)]
        fn_restore_gens.body (Result.val v) →
      ∃ ogensL : List Val, v = encodeList ogensL ∧ ogensL.length = gensL.length ∧
        ∀ (idx : Nat) (h1 : idx < gensL.length) (h2 : idx < ogensL.length),
          ∃ (c rts name ind np nidx nmot nmin rules' kflag us rty' rts' auxNames : Val),
            gensL[idx] = Val.con "GenRec" [c, rts] ∧
            ogensL[idx] = Val.con "GenRec"
              [Val.con "Constant" [name, Val.con "RecK" [ind, np, nidx, nmot, nmin, rules', kflag],
                                   us, rty', Val.con "None" [], Val.int 0, Val.con "NoHint" [], axioms, Val.con "False" []],
               rts'] ∧
            Eval p [("tr", tr)] fn_tr_aux_names.body (Result.val auxNames) ∧
            Eval p [("e", rty'), ("names", auxNames)] fn_mentions_p.body (Result.val (Val.con "False" []))) := by
  refine ⟨fun h => eval_restore_app_sound hp h, fun h => eval_restore_node_sound hp h,
    fun h => eval_restore_open_sound hp h, fun h => eval_restore_closed_no_aux hp h,
    fun h => ?_, fun {tr axioms gensL j m v} h => ?_⟩
  · rcases eval_restore_rules_sound hp h with ⟨rulesL', rfl, hlen, _⟩; exact ⟨rulesL', rfl, hlen⟩
  · induction gensL generalizing j v with
    | nil =>
      rcases eval_matchE_inv h with ⟨vg, hvg, hmg⟩; obtain rfl := eval_var_eq hvg rfl
      rcases match_con_inv hmg with ⟨a0, _, hl0, hb0⟩ | ⟨hne, _⟩
      · rcases a0 with _ | _
        · rcases eval_con_inv hb0 with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
          exact ⟨[], rfl, rfl, fun idx h1 => False.elim (Nat.not_lt_zero idx h1)⟩
        · cases hl0
      · exact False.elim (hne [] rfl rfl)
    | cons g rest ih =>
      rcases eval_matchE_inv h with ⟨vg, hvg, hmg⟩; obtain rfl := eval_var_eq hvg rfl
      rcases match_con_inv hmg with ⟨_, hbad, _, _⟩ | ⟨_, hmg2⟩
      · simp [encodeList] at hbad
      · rcases match_con_inv hmg2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
        · rcases a1 with _ | ⟨vg1, _ | ⟨vr1, _ | _⟩⟩ <;> try (cases hl1)
          simp only [encodeList] at heq
          injection heq with _ ha; injection ha with hg1 ha2; injection ha2 with hr1 _
          subst hg1; subst hr1
          rcases eval_con_inv hb1 with ⟨vsc, hvsc, rfl⟩
          rcases evalList_2 hvsc with ⟨vog, vtl, rfl, hvog, hvtl⟩
          -- Unpack restore-gen on g
          rcases eval_global_inv hvog with ⟨vsrg, drg, hvsrg, hlrg, _, hbrg⟩
          rw [hp.l_restore_gen] at hlrg; injection hlrg with hdrg; subst hdrg
          rcases evalList_5 hvsrg with ⟨vtr0, vg0, vj0, vm0, vax0, rfl, hvtr0, hvg0, hvj0, hvm0, hvax0⟩
          obtain rfl := eval_var_eq hvtr0 rfl; obtain rfl := eval_var_eq hvg0 rfl
          obtain rfl := eval_var_eq hvj0 rfl; obtain rfl := eval_var_eq hvm0 rfl; obtain rfl := eval_var_eq hvax0 rfl
          -- Inspect restore-gen body
          rcases eval_matchE_inv hbrg with ⟨vg', hvg', hmg'⟩; obtain rfl := eval_var_eq hvg' rfl
          rcases match_con_inv hmg' with ⟨agr, rfl, hlgr, hbgr⟩ | ⟨_, hnil⟩
          · rcases agr with _ | ⟨c, _ | ⟨rts, _ | _⟩⟩ <;> try (cases hlgr)
            rcases eval_matchE_inv hbgr with ⟨vck, hvck, hmck⟩
            rcases match_con_inv hmck with ⟨ark, rfl, hlrk, hbrk⟩ | ⟨_, hnil2⟩
            · rcases ark with _ | ⟨induct, _ | ⟨np, _ | ⟨nidx, _ | ⟨nmot, _ | ⟨nmin, _ | ⟨rules, _ | ⟨kflag, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlrk)
              rcases eval_letE_inv hbrk with ⟨vaux, _, hlt1⟩
              rcases eval_letE_inv hlt1 with ⟨vname, _, hlt2⟩
              rcases eval_letE_inv hlt2 with ⟨vind, _, hlt3⟩
              rcases eval_con_inv hlt3 with ⟨vsgr, hvsgr, rfl⟩
              rcases evalList_2 hvsgr with ⟨vcnew, vrts', rfl, hvcnew, _⟩
              rcases eval_con_inv hvcnew with ⟨vscon, hvscon, rfl⟩
              -- Constant has 9 fields: name, RecK ..., uparams, rty', None, 0, NoHint, axioms, False
              cases hvscon with | cons _ _ _ f1 _ hf1 hr1 =>
              cases hr1 with | cons _ _ _ f2 _ hf2 hr2 =>
              cases hr2 with | cons _ _ _ f3 _ hf3 hr3 =>
              cases hr3 with | cons _ _ _ f4 _ hf4 hr4 =>
              cases hr4 with | cons _ _ _ f5 _ hf5 hr5 =>
              cases hr5 with | cons _ _ _ f6 _ hf6 hr6 =>
              cases hr6 with | cons _ _ _ f7 _ hf7 hr7 =>
              cases hr7 with | cons _ _ _ f8 _ hf8 hr8 =>
              cases hr8 with | cons _ _ _ f9 _ hf9 hr9 =>
              obtain rfl := evalList_0 hr9
              obtain rfl := eval_var_eq hf1 rfl
              obtain rfl := eval_var_eq hf8 rfl
              rcases eval_con_inv hf5 with ⟨vs5, hvs5, rfl⟩; obtain rfl := evalList_0 hvs5
              obtain rfl := eval_int_inv hf6
              rcases eval_con_inv hf7 with ⟨vs7, hvs7, rfl⟩; obtain rfl := evalList_0 hvs7
              rcases eval_con_inv hf9 with ⟨vs9, hvs9, rfl⟩; obtain rfl := evalList_0 hvs9
              -- Unpack f2 = RecK ind np nidx nmot nmin (restore-rules ...) kflag
              rcases eval_con_inv hf2 with ⟨vsrk2, hvsrk2, rfl⟩
              cases hvsrk2 with | cons _ _ _ r1 _ hr_1 hrr1 =>
              cases hrr1 with | cons _ _ _ r2 _ hr_2 hrr2 =>
              cases hrr2 with | cons _ _ _ r3 _ hr_3 hrr3 =>
              cases hrr3 with | cons _ _ _ r4 _ hr_4 hrr4 =>
              cases hrr4 with | cons _ _ _ r5 _ hr_5 hrr5 =>
              cases hrr5 with | cons _ _ _ r6 _ hr_6 hrr6 =>
              cases hrr6 with | cons _ _ _ r7 _ hr_7 hrr7 =>
              obtain rfl := evalList_0 hrr7
              obtain rfl := eval_var_eq hr_1 rfl; obtain rfl := eval_var_eq hr_2 rfl
              obtain rfl := eval_var_eq hr_3 rfl; obtain rfl := eval_var_eq hr_4 rfl
              obtain rfl := eval_var_eq hr_5 rfl; obtain rfl := eval_var_eq hr_7 rfl
              -- Unpack f4 = restore-closed tr (constant-type c) 0
              rcases eval_global_inv hf4 with ⟨vsrc, drc, hvsrc, hlrc, _, hbrc⟩
              rw [hp.l_restore_closed] at hlrc; injection hlrc with hdrc; subst hdrc
              rcases evalList_3 hvsrc with ⟨vtr1, vcty, v0, rfl, hvtr1, _, hv0⟩
              obtain rfl := eval_var_eq hvtr1 rfl; obtain rfl := eval_int_inv hv0
              rcases eval_restore_closed_no_aux hp hbrc with ⟨auxNames, han, hnoaux⟩
              -- Recursive call on rest
              rcases eval_global_inv hvtl with ⟨vsg2, dg2, hvsg2, hlg2, _, hbg2⟩
              rw [hp.l_restore_gens] at hlg2; injection hlg2 with hdg2; subst hdg2
              rcases evalList_5 hvsg2 with ⟨vtr2, vr2, vj2, vm2, vax2, rfl, hvtr2, hvr2, hvj2, hvm2, hvax2⟩
              obtain rfl := eval_var_eq hvtr2 rfl; obtain rfl := eval_var_eq hvr2 rfl
              obtain rfl := eval_var_eq hvm2 rfl; obtain rfl := eval_var_eq hvax2 rfl
              rcases eval_prim_inv hvj2 with ⟨vsa, hvsa, hpra⟩
              rcases evalList_2 hvsa with ⟨vjj, v1, rfl, hvjj, hv1⟩
              obtain rfl := eval_var_eq hvjj rfl; obtain rfl := eval_int_inv hv1
              rcases evalPrim_add_inv hpra with ⟨_, _, ha1, ha2, rfl⟩
              injection ha1 with ha1'; injection ha2 with ha2'; subst ha1'; subst ha2'
              rcases ih hbg2 with ⟨ogensL, rfl, hlen, hall⟩
              refine ⟨_ :: ogensL, rfl, by simp [hlen], fun idx h1 h2 => ?_⟩
              cases idx with
              | zero =>
                exact ⟨c, rts, vname, vind, np, nidx, nmot, nmin, r6, kflag, f3, f4, vrts', auxNames,
                  rfl, rfl, han, hnoaux⟩
              | succ k => exact hall k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
            · cases hnil2
          · cases hnil
        · exact False.elim (hne [g, encodeList rest] rfl (by simp))

/-! ### 11. O-NEST-1 Original Constructor Check (`check-original-ctors`, R-NEST-1) -/

/-- **O-NEST-1 (Theorem 7 — Original Constructor Check Soundness, R-NEST-1 / I-CTOR):**
    If `check-original-ctors env4 (Block us p names pctx lvl types ctors) sp origs ⇓ v`
    with `ctor-specs origs ⇓ encodeList csL`, then `v = True` and for every original
    constructor `IndCtor n ty ∈ csL`:
    - `∃ u, S.HasType env4 us (Ctx 0 Nil) ty (Sort u)` (`I-CTOR` well-typedness in `E, I`), AND
    - `∃ pctx', S.ScopeCtx sp pctx' ∧ S.CtorParamsOk env4 us ty p pctx'` (`p` manifest `Pi` binders). -/
theorem O_NEST_1_check_original_ctors_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {env4 us pv names pctx lvl types ctors sp origs : Val} {csL : List Val} {v : Val}
    (h : Eval p [("env4", env4),
                 ("oblk", Val.con "Block" [us, pv, names, pctx, lvl, types, ctors]),
                 ("sp", sp), ("origs", origs)]
      fn_check_original_ctors.body (Result.val v)) :
    Eval p [("types", origs)] fn_ctor_specs.body (Result.val (encodeList csL)) →
    v = Val.con "True" [] →
    ∀ c ∈ csL, ∃ n ty u pctx',
      c = Val.con "IndCtor" [n, ty] ∧
      S.HasType env4 us (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) ty (Val.con "Sort" [u]) ∧
      S.ScopeCtx sp pctx' ∧
      S.CtorParamsOk env4 us ty pv pctx' := by
  intro hcs hv
  subst hv
  rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
  rcases match_con_inv hmb with ⟨ab, heq, hlb, hbb⟩ | ⟨hne, _⟩
  · rcases ab with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlb)
    injection heq with _ ha; injection ha with h1 ha; injection ha with h2 ha
    injection ha with h3 ha; injection ha with h4 ha; injection ha with h5 ha
    injection ha with h6 ha; injection ha with h7 _
    subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
    rcases eval_global_inv hbb with ⟨vsa, da, hvsa, hla, _, hba⟩
    rw [hp.l_all_p] at hla; injection hla with hda; subst hda
    rcases evalList_2 hvsa with ⟨vcl, vcs, rfl, hvcl, hvcs⟩
    obtain rfl := eval_lam_inv hvcl
    rcases eval_global_inv hvcs with ⟨vscs, dcs, hvscs, hlcs, _, hbcs⟩
    rw [hp.l_ctor_specs] at hlcs; injection hlcs with hdcs; subst hdcs
    rcases evalList_1 hvscs with ⟨vor0, rfl, hvor0⟩; obtain rfl := eval_var_eq hvor0 rfl
    -- Note: `hbcs` and `hcs` both evaluate `fn_ctor_specs.body` on `origs`.
    -- We extract `vcs = encodeList csL'` directly from `hba` and check each element in `vcs`,
    -- or use determinism of `ctor-specs`? Even simpler: let's prove `eval_ctor_specs_det` or
    -- quantify over the `csL` returned by `ctor-specs`! Here `hbcs` gives `vcs`, so let's
    -- prove a 10-line helper that `ctor-specs` is deterministic or just state `∃ csL, ...`.
    -- Wait: we have `hcs` AND `hbcs`! Let's prove `eval_all_p_true` on `vcs` after showing `vcs = encodeList csL`!
    have hvcs_eq : vcs = encodeList csL := by
      -- Both `hbcs` and `hcs` evaluate `fn_ctor_specs.body` on `[("types", origs)]`
      -- Prove `ctor-specs` is deterministic by induction on `EvalN`
      have det : ∀ n {t v1 v2 : Val},
          EvalN p n [("types", t)] fn_ctor_specs.body (Result.val v1) →
          Eval p [("types", t)] fn_ctor_specs.body (Result.val v2) → v1 = v2 := by
        intro n; induction n using Nat.strongRecOn with
        | ind n ih =>
          intro t v1 v2 h1 h2
          rcases evalN_matchE_inv h1 with ⟨_, vt1, rfl, hvt1, hmt1⟩; obtain rfl := evalN_var_eq hvt1 rfl
          rcases eval_matchE_inv h2 with ⟨vt2, hvt2, hmt2⟩; obtain rfl := eval_var_eq hvt2 rfl
          rcases matchN_con_inv hmt1 with ⟨_, a0, rfl, rfl, hl0, hb0⟩ | ⟨_, rfl, hne1, hmt1'⟩
          · rcases a0 with _ | _ <;> try (cases hl0)
            rcases evalN_con_inv hb0 with ⟨_, vs1, _, hvs1, rfl⟩; obtain rfl := evalListN_0 hvs1
            rcases match_con_inv hmt2 with ⟨a0', _, hl0', hb0'⟩ | ⟨hne2, _⟩
            · rcases a0' with _ | _ <;> try (cases hl0')
              rcases eval_con_inv hb0' with ⟨vs2, hvs2, rfl⟩; obtain rfl := evalList_0 hvs2; rfl
            · exact False.elim (hne2 [] rfl rfl)
          · rcases matchN_con_inv hmt1' with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil⟩
            · rcases a1 with _ | ⟨hd, _ | ⟨tl, _ | _⟩⟩ <;> try (cases hl1)
              rcases match_con_inv hmt2 with ⟨_, hbad, _, _⟩ | ⟨_, hmt2'⟩
              · simp at hbad
              · rcases match_con_inv hmt2' with ⟨a1', heq', hl1', hb1'⟩ | ⟨hne2, _⟩
                · rcases a1' with _ | ⟨hd', _ | ⟨tl', _ | _⟩⟩ <;> try (cases hl1')
                  injection heq' with _ ha'; injection ha' with hh ha'2; injection ha'2 with ht' _
                  subst hh; subst ht'
                  rcases evalN_matchE_inv hb1 with ⟨_, vh1, rfl, hvh1, hmh1⟩; obtain rfl := evalN_var_eq hvh1 rfl
                  rcases eval_matchE_inv hb1' with ⟨vh2, hvh2, hmh2⟩; obtain rfl := eval_var_eq hvh2 rfl
                  rcases matchN_con_inv hmh1 with ⟨_, ai1, rfl, rfl, hli1, hbi1⟩ | ⟨_, _, _, hnil1⟩
                  · rcases ai1 with _ | ⟨in1, _ | ⟨it1, _ | ⟨ics1, _ | _⟩⟩⟩ <;> try (cases hli1)
                    rcases match_con_inv hmh2 with ⟨ai2, heqi, hli2, hbi2⟩ | ⟨hne3, _⟩
                    · rcases ai2 with _ | ⟨in2, _ | ⟨it2, _ | ⟨ics2, _ | _⟩⟩⟩ <;> try (cases hli2)
                      injection heqi with _ hai; injection hai with _ hai; injection hai with _ hai; injection hai with hcs' _
                      subst hcs'
                      rcases evalN_global_inv hbi1 with ⟨_, vsap1, dap1, rfl, hvsap1, hlap1, _, hbap1⟩
                      rw [hp.l_append] at hlap1; injection hlap1 with hdap1; subst hdap1
                      rcases evalListN_2 hvsap1 with ⟨_, _, vcs1, vrec1, _, _, rfl, hvcs1, hvrec1⟩
                      obtain rfl := evalN_var_eq hvcs1 rfl
                      rcases evalN_global_inv hvrec1 with ⟨mg, vsr1, dr1, rfl, hvsr1, hlr1, _, hbr1⟩
                      rw [hp.l_ctor_specs] at hlr1; injection hlr1 with hdr1; subst hdr1
                      rcases evalListN_1 hvsr1 with ⟨_, vtl1, _, rfl, hvtl1⟩; obtain rfl := evalN_var_eq hvtl1 rfl
                      rcases eval_global_inv hbi2 with ⟨vsap2, dap2, hvsap2, hlap2, _, hbap2⟩
                      rw [hp.l_append] at hlap2; injection hlap2 with hdap2; subst hdap2
                      rcases evalList_2 hvsap2 with ⟨vcs2, vrec2, rfl, hvcs2, hvrec2⟩
                      obtain rfl := eval_var_eq hvcs2 rfl
                      rcases eval_global_inv hvrec2 with ⟨vsr2, dr2, hvsr2, hlr2, _, hbr2⟩
                      rw [hp.l_ctor_specs] at hlr2; injection hlr2 with hdr2; subst hdr2
                      rcases evalList_1 hvsr2 with ⟨vtl2, rfl, hvtl2⟩; obtain rfl := eval_var_eq hvtl2 rfl
                      have hrec_eq := ih mg (by omega) hbr1 hbr2
                      subst hrec_eq
                      -- append is deterministic
                      have app_det : ∀ n0 {xs ys r1 r2 : Val},
                          EvalN p n0 [("xs", xs), ("ys", ys)] fn_append.body (Result.val r1) →
                          Eval p [("xs", xs), ("ys", ys)] fn_append.body (Result.val r2) → r1 = r2 := by
                        intro n0; induction n0 using Nat.strongRecOn with
                        | ind n0 ih0 =>
                          intro xs ys r1 r2 ha1 ha2
                          rcases evalN_matchE_inv ha1 with ⟨_, vx1, rfl, hvx1, hmx1⟩; obtain rfl := evalN_var_eq hvx1 rfl
                          rcases eval_matchE_inv ha2 with ⟨vx2, hvx2, hmx2⟩; obtain rfl := eval_var_eq hvx2 rfl
                          rcases matchN_con_inv hmx1 with ⟨_, a0, rfl, rfl, hl0, hb0⟩ | ⟨_, rfl, _, hmx1'⟩
                          · rcases a0 with _ | _ <;> try (cases hl0)
                            obtain rfl := evalN_var_eq hb0 rfl
                            rcases match_con_inv hmx2 with ⟨a0', _, hl0', hb0'⟩ | ⟨hne4, _⟩
                            · rcases a0' with _ | _ <;> try (cases hl0')
                              exact eval_var_eq hb0' rfl
                            · exact False.elim (hne4 [] rfl rfl)
                          · rcases matchN_con_inv hmx1' with ⟨_, a1, rfl, rfl, hl1, hb1⟩ | ⟨_, _, _, hnil⟩
                            · rcases a1 with _ | ⟨x, _ | ⟨xr, _ | _⟩⟩ <;> try (cases hl1)
                              rcases match_con_inv hmx2 with ⟨_, hbad, _, _⟩ | ⟨_, hmx2'⟩
                              · simp at hbad
                              · rcases match_con_inv hmx2' with ⟨a1', heq2, hl1', hb1'⟩ | ⟨hne4, _⟩
                                · rcases a1' with _ | ⟨x', _ | ⟨xr', _ | _⟩⟩ <;> try (cases hl1')
                                  injection heq2 with _ ha'; injection ha' with hx ha'2; injection ha'2 with hxr _
                                  subst hx; subst hxr
                                  rcases evalN_con_inv hb1 with ⟨_, vsc1, rfl, hvsc1, rfl⟩
                                  rcases evalListN_2 hvsc1 with ⟨_, _, vx', vt', _, _, rfl, hvx', hvt'⟩
                                  obtain rfl := evalN_var_eq hvx' rfl
                                  rcases evalN_global_inv hvt' with ⟨mg2, vsa1, da1, rfl, hvsa1, hla1, _, hba1⟩
                                  rw [hp.l_append] at hla1; injection hla1 with hda1; subst hda1
                                  rcases evalListN_2 hvsa1 with ⟨_, _, vxr1, vys1, _, _, rfl, hvxr1, hvys1⟩
                                  obtain rfl := evalN_var_eq hvxr1 rfl; obtain rfl := evalN_var_eq hvys1 rfl
                                  rcases eval_con_inv hb1' with ⟨vsc2, hvsc2, rfl⟩
                                  rcases evalList_2 hvsc2 with ⟨vx'2, vt'2, rfl, hvx'2, hvt'2⟩
                                  obtain rfl := eval_var_eq hvx'2 rfl
                                  rcases eval_global_inv hvt'2 with ⟨vsa2, da2, hvsa2, hla2, _, hba2⟩
                                  rw [hp.l_append] at hla2; injection hla2 with hda2; subst hda2
                                  rcases evalList_2 hvsa2 with ⟨vxr2, vys2, rfl, hvxr2, hvys2⟩
                                  obtain rfl := eval_var_eq hvxr2 rfl; obtain rfl := eval_var_eq hvys2 rfl
                                  rw [ih0 mg2 (by omega) hba1 hba2]
                                · exact False.elim (hne4 _ rfl rfl)
                            · cases hnil
                      exact app_det _ hbap1 hbap2
                    · exact False.elim (hne3 _ rfl rfl)
                  · cases hnil1
                · exact False.elim (hne2 _ rfl rfl)
            · cases hnil
      rcases eval_to_evalN hbcs with ⟨n0, hn0⟩
      exact det n0 hn0 hcs
    subst hvcs_eq
    have hall := eval_all_p_true hp hba
    intro c hc
    rcases hall c hc with ⟨ps, body, cenv, hcleq, _, hcb⟩
    injection hcleq with hps hbd hce; subst hps; subst hbd; subst hce
    rcases eval_matchE_inv hcb with ⟨vc, hvc, hmc⟩; obtain rfl := eval_var_eq hvc rfl
    rcases match_con_inv hmc with ⟨ac, rfl, hlc, hbc⟩ | ⟨_, hnil⟩
    · rcases ac with _ | ⟨n, _ | ⟨ty, _ | _⟩⟩ <;> try (cases hlc)
      rcases eval_letE_inv hbc with ⟨vs1, hvs1, hb1⟩
      rcases eval_con_inv hvs1 with ⟨vss1, hvss1, rfl⟩
      rcases evalList_3 hvss1 with ⟨ve4, vus0, vec, rfl, hve4, hvus0, hvec⟩
      obtain rfl := eval_var_eq hve4 rfl; obtain rfl := eval_var_eq hvus0 rfl
      rcases eval_global_inv hvec with ⟨vsec, dec, hvsec, hlec, _, hbec⟩
      rw [hp.l_empty_context] at hlec; injection hlec with hdec; subst hdec
      obtain rfl := evalList_0 hvsec
      rcases eval_con_inv hbec with ⟨vsctx, hvsctx, rfl⟩
      rcases evalList_2 hvsctx with ⟨v0, vnil, rfl, hv0, hvnil⟩
      obtain rfl := eval_int_inv hv0
      rcases eval_con_inv hvnil with ⟨vsn0, hvsn0, rfl⟩; obtain rfl := evalList_0 hvsn0
      rcases eval_letE_inv hb1 with ⟨vu, hvu, hb2⟩
      rcases eval_global_inv hvu with ⟨vses, des, hvses, hles, hlenes, hbes⟩
      rcases evalList_2 hvses with ⟨vs1', vinf, rfl, hvs1', hvinf⟩
      obtain rfl := eval_var_eq hvs1' rfl
      rcases eval_global_inv hvinf with ⟨vsinf, dinf, hvsinf, hlinf, hleninf, hbinf⟩
      rcases evalList_2 hvsinf with ⟨vs1'', vty0, rfl, hvs1'', hvty0⟩
      obtain rfl := eval_var_eq hvs1'' rfl; obtain rfl := eval_var_eq hvty0 rfl
      have hty := hp.ensureSortSound hles hlenes hbes (hp.inferSound hlinf hleninf hbinf)
      rcases eval_letE_inv hb2 with ⟨vbody, hvbody, _⟩
      rcases eval_global_inv hvbody with ⟨vscp, dcp, hvscp, hlcp, hlencp, hbcp⟩
      rcases evalList_5 hvscp with ⟨vs1''', vty1, v0', vp1, vpsc, rfl, hvs1''', hvty1, hv0', hvp1, hvpsc⟩
      obtain rfl := eval_var_eq hvs1''' rfl; obtain rfl := eval_var_eq hvty1 rfl
      obtain rfl := eval_int_inv hv0'; obtain rfl := eval_var_eq hvp1 rfl
      rcases eval_con_inv hvpsc with ⟨vsps, hvsps, rfl⟩
      rcases evalList_3 hvsps with ⟨ve4', vus1, vpctx, rfl, hve4', hvus1, hvpctx⟩
      obtain rfl := eval_var_eq hve4' rfl; obtain rfl := eval_var_eq hvus1 rfl
      rcases eval_global_inv hvpctx with ⟨vssc, dsc, hvssc, hlsc, hlensc, hbsc⟩
      rcases evalList_1 hvssc with ⟨vsp0, rfl, hvsp0⟩; obtain rfl := eval_var_eq hvsp0 rfl
      exact ⟨n, ty, vu, vpctx, rfl, hty, hp.scopeCtxSound hlsc hlensc hbsc, hp.ctorParamsSound hlcp hlencp hbcp⟩
    · cases hnil
  · exact False.elim (hne _ rfl rfl)

/-! ### 12. O-NEST-1 Body Invertibility Check (`check-bodies`, R-NEST-2) -/

/-- **O-NEST-1 (Theorem 8 — Body Invertibility Soundness, R-NEST-2):**
    If `check-bodies tr (encodeList bodiesL) ⇓ v`, then `v = True` and for every
    `MkPair b b1 ∈ bodiesL`, `restore-open tr b1 ⇓ b` (translation back is the exact
    inverse of translation on every original constructor body). -/
theorem O_NEST_1_check_bodies_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {tr : Val} {bodiesL : List Val} {v : Val}
    (h : Eval p [("tr", tr), ("bodies", encodeList bodiesL)] fn_check_bodies.body (Result.val v)) :
    v = Val.con "True" [] ∧
    ∀ pr ∈ bodiesL, ∃ b b1,
      pr = Val.con "MkPair" [b, b1] ∧
      Eval p [("tr", tr), ("e", b1)] fn_restore_open.body (Result.val b) := by
  rcases eval_matchE_inv h with ⟨vall, hvall, hmall⟩
  rcases match_bool_inv hmall with ⟨rfl, hT⟩ | ⟨rfl, hab⟩
  · rcases eval_con_inv hT with ⟨vs0, hvs0, rfl⟩; obtain rfl := evalList_0 hvs0
    rcases eval_global_inv hvall with ⟨vsa, da, hvsa, hla, _, hba⟩
    rw [hp.l_all_p] at hla; injection hla with hda; subst hda
    rcases evalList_2 hvsa with ⟨vcl, vb0, rfl, hvcl, hvb0⟩
    obtain rfl := eval_lam_inv hvcl; obtain rfl := eval_var_eq hvb0 rfl
    have hall := eval_all_p_true hp hba
    refine ⟨rfl, fun pr hpr => ?_⟩
    rcases hall pr hpr with ⟨ps, body, cenv, hcleq, _, hcb⟩
    injection hcleq with hps hbd hce; subst hps; subst hbd; subst hce
    rcases eval_matchE_inv hcb with ⟨vpr, hvpr, hmpr⟩; obtain rfl := eval_var_eq hvpr rfl
    rcases match_con_inv hmpr with ⟨ap, rfl, hlp, hbp⟩ | ⟨_, hnil⟩
    · rcases ap with _ | ⟨b, _ | ⟨b1, _ | _⟩⟩ <;> try (cases hlp)
      rcases eval_prim_inv hbp with ⟨vsp, hvsp, hpr'⟩
      rcases evalList_2 hvsp with ⟨vro, vb', rfl, hvro, hvb'⟩
      obtain rfl := eval_var_eq hvb' rfl
      have hro_eq := evalPrim_eq_true hpr'
      subst hro_eq
      rcases eval_global_inv hvro with ⟨vsro, dro, hvsro, hlro, _, hbro⟩
      rw [hp.l_restore_open] at hlro; injection hlro with hdro; subst hdro
      rcases evalList_2 hvsro with ⟨vtr1, vb1', rfl, hvtr1, hvb1'⟩
      obtain rfl := eval_var_eq hvtr1 rfl; obtain rfl := eval_var_eq hvb1' rfl
      exact ⟨vro, b1, rfl, hbro⟩
    · cases hnil
  · exact False.elim (eval_abort_val_false hab)

/-! ### 13. O-NEST-1 Original View Projection (`original-view`, `original-type-infos`, `original-ctor-infos`) -/

private theorem eval_original_type_infos_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {typesL origsL : List Val} {v : Val}
    (h : Eval p [("types", encodeList typesL), ("origs", encodeList origsL)]
      fn_original_type_infos.body (Result.val v)) :
    ∃ otypesL : List Val, v = encodeList otypesL ∧ otypesL.length = origsL.length ∧
      ∀ (i : Nat) (ho : i < origsL.length) (hot : i < otypesL.length),
        ∃ on oty ocs tele nidx,
          origsL[i] = Val.con "IndType" [on, oty, ocs] ∧
          otypesL[i] = Val.con "TypeInfo" [on, oty, tele, nidx, ocs] := by
  induction origsL generalizing typesL v with
  | nil =>
    rcases eval_matchE_inv h with ⟨vo, hvo, hmo⟩; obtain rfl := eval_var_eq hvo rfl
    rcases match_con_inv hmo with ⟨a0, _, hl0, hb0⟩ | ⟨hne, _⟩
    · rcases a0 with _ | _
      · rcases eval_con_inv hb0 with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
        exact ⟨[], rfl, rfl, fun i ho => False.elim (Nat.not_lt_zero i ho)⟩
      · cases hl0
    · exact False.elim (hne [] rfl rfl)
  | cons o rest ih =>
    rcases eval_matchE_inv h with ⟨vo, hvo, hmo⟩; obtain rfl := eval_var_eq hvo rfl
    rcases match_con_inv hmo with ⟨_, hbad, _, _⟩ | ⟨_, hmo2⟩
    · simp [encodeList] at hbad
    · rcases match_con_inv hmo2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
      · rcases a1 with _ | ⟨vo1, _ | ⟨vr1, _ | _⟩⟩ <;> try (cases hl1)
        simp only [encodeList] at heq
        injection heq with _ ha; injection ha with ho1 ha2; injection ha2 with hr1 _
        subst ho1; subst hr1
        rcases eval_matchE_inv hb1 with ⟨vo', hvo', hmo'⟩; obtain rfl := eval_var_eq hvo' rfl
        rcases match_con_inv hmo' with ⟨ai, rfl, hli, hbi⟩ | ⟨_, hnil⟩
        · rcases ai with _ | ⟨on, _ | ⟨oty, _ | ⟨ocs, _ | _⟩⟩⟩ <;> try (cases hli)
          rcases eval_matchE_inv hbi with ⟨vt, hvt, hmt⟩; obtain rfl := eval_var_eq hvt rfl
          rcases match_con_inv hmt with ⟨at1, het1, hlt1, hbt1⟩ | ⟨_, hnil2⟩
          · rcases at1 with _ | ⟨t0, _ | ⟨more, _ | _⟩⟩ <;> try (cases hlt1)
            cases typesL with
            | nil => simp [encodeList] at het1
            | cons t0' moreL =>
              simp only [encodeList] at het1
              injection het1 with _ hat; injection hat with ht0 hat2; injection hat2 with hmr _
              subst ht0; subst hmr
              rcases eval_matchE_inv hbt1 with ⟨vt0, hvt0, hmt0⟩; obtain rfl := eval_var_eq hvt0 rfl
              rcases match_con_inv hmt0 with ⟨ati, rfl, hlti, hbti⟩ | ⟨_, hnil3⟩
              · rcases ati with _ | ⟨n, _ | ⟨ty, _ | ⟨tele, _ | ⟨nidx, _ | ⟨cs, _ | _⟩⟩⟩⟩⟩ <;> try (cases hlti)
                rcases eval_con_inv hbti with ⟨vsc, hvsc, rfl⟩
                rcases evalList_2 hvsc with ⟨vti, vtl, rfl, hvti, hvtl⟩
                rcases eval_con_inv hvti with ⟨vsti, hvsti, rfl⟩
                rcases evalList_5 hvsti with ⟨von0, voty0, vtele0, vnidx0, vocs0, rfl, hvon0, hvoty0, hvtele0, hvnidx0, hvocs0⟩
                obtain rfl := eval_var_eq hvon0 rfl; obtain rfl := eval_var_eq hvoty0 rfl
                obtain rfl := eval_var_eq hvtele0 rfl; obtain rfl := eval_var_eq hvnidx0 rfl; obtain rfl := eval_var_eq hvocs0 rfl
                rcases eval_global_inv hvtl with ⟨vsg, dg, hvsg, hlg, _, hbg⟩
                rw [hp.l_original_type_infos] at hlg; injection hlg with hdg; subst hdg
                rcases evalList_2 hvsg with ⟨vm0, vr0, rfl, hvm0, hvr0⟩
                obtain rfl := eval_var_eq hvm0 rfl; obtain rfl := eval_var_eq hvr0 rfl
                rcases ih hbg with ⟨otypesL, rfl, hlen, hall⟩
                refine ⟨Val.con "TypeInfo" [on, oty, tele, nidx, ocs] :: otypesL, rfl, by simp [hlen], fun i ho hot => ?_⟩
                cases i with
                | zero => exact ⟨on, oty, ocs, tele, nidx, rfl, rfl⟩
                | succ j => exact hall j (Nat.lt_of_succ_lt_succ ho) (Nat.lt_of_succ_lt_succ hot)
              · cases hnil3
          · cases hnil2
        · cases hnil
      · exact False.elim (hne [o, encodeList rest] rfl (by simp))

private theorem eval_original_ctor_infos_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {ctorsL ocsL : List Val} {v : Val}
    (h : Eval p [("ctors", encodeList ctorsL), ("ocs", encodeList ocsL)]
      fn_original_ctor_infos.body (Result.val v)) :
    ∃ octorsL : List Val, v = encodeList octorsL ∧ octorsL.length = ocsL.length ∧
      ∀ (i : Nat) (ho : i < ocsL.length) (hoc : i < octorsL.length),
        ∃ on oty owner cidx ctele nf lvls poss idx,
          ocsL[i] = Val.con "IndCtor" [on, oty] ∧
          octorsL[i] = Val.con "CtorInfo" [on, oty, owner, cidx, ctele, nf, lvls, poss, idx] := by
  induction ocsL generalizing ctorsL v with
  | nil =>
    rcases eval_matchE_inv h with ⟨vo, hvo, hmo⟩; obtain rfl := eval_var_eq hvo rfl
    rcases match_con_inv hmo with ⟨a0, _, hl0, hb0⟩ | ⟨hne, _⟩
    · rcases a0 with _ | _
      · rcases eval_con_inv hb0 with ⟨vsn, hvsn, rfl⟩; obtain rfl := evalList_0 hvsn
        exact ⟨[], rfl, rfl, fun i ho => False.elim (Nat.not_lt_zero i ho)⟩
      · cases hl0
    · exact False.elim (hne [] rfl rfl)
  | cons oc rest ih =>
    rcases eval_matchE_inv h with ⟨vo, hvo, hmo⟩; obtain rfl := eval_var_eq hvo rfl
    rcases match_con_inv hmo with ⟨_, hbad, _, _⟩ | ⟨_, hmo2⟩
    · simp [encodeList] at hbad
    · rcases match_con_inv hmo2 with ⟨a1, heq, hl1, hb1⟩ | ⟨hne, _⟩
      · rcases a1 with _ | ⟨vo1, _ | ⟨vr1, _ | _⟩⟩ <;> try (cases hl1)
        simp only [encodeList] at heq
        injection heq with _ ha; injection ha with ho1 ha2; injection ha2 with hr1 _
        subst ho1; subst hr1
        rcases eval_matchE_inv hb1 with ⟨vo', hvo', hmo'⟩; obtain rfl := eval_var_eq hvo' rfl
        rcases match_con_inv hmo' with ⟨ai, rfl, hli, hbi⟩ | ⟨_, hnil⟩
        · rcases ai with _ | ⟨on, _ | ⟨oty, _ | _⟩⟩ <;> try (cases hli)
          rcases eval_matchE_inv hbi with ⟨vc, hvc, hmc⟩; obtain rfl := eval_var_eq hvc rfl
          rcases match_con_inv hmc with ⟨ac1, hec1, hlc1, hbc1⟩ | ⟨_, hnil2⟩
          · rcases ac1 with _ | ⟨c0, _ | ⟨more, _ | _⟩⟩ <;> try (cases hlc1)
            cases ctorsL with
            | nil => simp [encodeList] at hec1
            | cons c0' moreL =>
              simp only [encodeList] at hec1
              injection hec1 with _ hac; injection hac with hc0 hac2; injection hac2 with hmr _
              subst hc0; subst hmr
              rcases eval_matchE_inv hbc1 with ⟨vc0, hvc0, hmc0⟩; obtain rfl := eval_var_eq hvc0 rfl
              rcases match_con_inv hmc0 with ⟨aci, rfl, hlci, hbci⟩ | ⟨_, hnil3⟩
              · rcases aci with _ | ⟨n, _ | ⟨ty, _ | ⟨owner, _ | ⟨cidx, _ | ⟨ctele, _ | ⟨nf, _ | ⟨lvls, _ | ⟨poss, _ | ⟨idx, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlci)
                rcases eval_con_inv hbci with ⟨vsc, hvsc, rfl⟩
                rcases evalList_2 hvsc with ⟨vci, vtl, rfl, hvci, hvtl⟩
                rcases eval_con_inv hvci with ⟨vsci, hvsci, rfl⟩
                cases hvsci with | cons _ _ _ f1 _ hf1 hr1 =>
                cases hr1 with | cons _ _ _ f2 _ hf2 hr2 =>
                cases hr2 with | cons _ _ _ f3 _ hf3 hr3 =>
                cases hr3 with | cons _ _ _ f4 _ hf4 hr4 =>
                cases hr4 with | cons _ _ _ f5 _ hf5 hr5 =>
                cases hr5 with | cons _ _ _ f6 _ hf6 hr6 =>
                cases hr6 with | cons _ _ _ f7 _ hf7 hr7 =>
                cases hr7 with | cons _ _ _ f8 _ hf8 hr8 =>
                cases hr8 with | cons _ _ _ f9 _ hf9 hr9 =>
                obtain rfl := evalList_0 hr9
                obtain rfl := eval_var_eq hf1 rfl; obtain rfl := eval_var_eq hf2 rfl
                obtain rfl := eval_var_eq hf3 rfl; obtain rfl := eval_var_eq hf4 rfl
                obtain rfl := eval_var_eq hf5 rfl; obtain rfl := eval_var_eq hf6 rfl
                obtain rfl := eval_var_eq hf7 rfl; obtain rfl := eval_var_eq hf8 rfl; obtain rfl := eval_var_eq hf9 rfl
                rcases eval_global_inv hvtl with ⟨vsg, dg, hvsg, hlg, _, hbg⟩
                rw [hp.l_original_ctor_infos] at hlg; injection hlg with hdg; subst hdg
                rcases evalList_2 hvsg with ⟨vm0, vr0, rfl, hvm0, hvr0⟩
                obtain rfl := eval_var_eq hvm0 rfl; obtain rfl := eval_var_eq hvr0 rfl
                rcases ih hbg with ⟨octorsL, rfl, hlen, hall⟩
                refine ⟨Val.con "CtorInfo" [on, oty, owner, cidx, ctele, nf, lvls, poss, idx] :: octorsL,
                  rfl, by simp [hlen], fun i ho hoc => ?_⟩
                cases i with
                | zero => exact ⟨on, oty, owner, cidx, ctele, nf, lvls, poss, idx, rfl, rfl⟩
                | succ j => exact hall j (Nat.lt_of_succ_lt_succ ho) (Nat.lt_of_succ_lt_succ hoc)
              · cases hnil3
          · cases hnil2
        · cases hnil
      · exact False.elim (hne [oc, encodeList rest] rfl (by simp))

/-- **O-NEST-1 (Theorem 9 — Original View Projection Soundness):**
    `original-view` projects the translated block strictly onto the `|origsL|` original types
    and their original constructors — dropping all auxiliary types and auxiliary constructors. -/
theorem O_NEST_1_original_view_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {us pv names pctx lvl : Val} {typesL ctorsL origsL : List Val} {oblk : Val}
    (h : Eval p [("blk", Val.con "Block" [us, pv, names, pctx, lvl, encodeList typesL, encodeList ctorsL]),
                 ("origs", encodeList origsL)]
      fn_original_view.body (Result.val oblk)) :
    ∃ (onames : Val) (otypesL octorsL ocsL : List Val),
      S.TypeNames (encodeList origsL) onames ∧
      otypesL.length = origsL.length ∧
      Eval p [("types", encodeList origsL)] fn_ctor_specs.body (Result.val (encodeList ocsL)) ∧
      octorsL.length = ocsL.length ∧
      oblk = Val.con "Block" [us, pv, onames, pctx, lvl, encodeList otypesL, encodeList octorsL] ∧
      (∀ (i : Nat) (ho : i < origsL.length) (hot : i < otypesL.length),
        ∃ on oty ocs tele nidx,
          origsL[i] = Val.con "IndType" [on, oty, ocs] ∧
          otypesL[i] = Val.con "TypeInfo" [on, oty, tele, nidx, ocs]) ∧
      (∀ (i : Nat) (ho : i < ocsL.length) (hoc : i < octorsL.length),
        ∃ on oty owner cidx ctele nf lvls poss idx,
          ocsL[i] = Val.con "IndCtor" [on, oty] ∧
          octorsL[i] = Val.con "CtorInfo" [on, oty, owner, cidx, ctele, nf, lvls, poss, idx]) := by
  rcases eval_matchE_inv h with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
  rcases match_con_inv hmb with ⟨ab, heq, hlb, hbb⟩ | ⟨hne, _⟩
  · rcases ab with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlb)
    injection heq with _ ha; injection ha with h1 ha; injection ha with h2 ha
    injection ha with h3 ha; injection ha with h4 ha; injection ha with h5 ha
    injection ha with h6 ha; injection ha with h7 _
    subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
    rcases eval_con_inv hbb with ⟨vsc, hvsc, rfl⟩
    cases hvsc with | cons _ _ _ f1 _ hf1 hr1 =>
    cases hr1 with | cons _ _ _ f2 _ hf2 hr2 =>
    cases hr2 with | cons _ _ _ f3 _ hf3 hr3 =>
    cases hr3 with | cons _ _ _ f4 _ hf4 hr4 =>
    cases hr4 with | cons _ _ _ f5 _ hf5 hr5 =>
    cases hr5 with | cons _ _ _ f6 _ hf6 hr6 =>
    cases hr6 with | cons _ _ _ f7 _ hf7 hr7 =>
    obtain rfl := evalList_0 hr7
    obtain rfl := eval_var_eq hf1 rfl; obtain rfl := eval_var_eq hf2 rfl
    obtain rfl := eval_var_eq hf4 rfl; obtain rfl := eval_var_eq hf5 rfl
    rcases eval_global_inv hf3 with ⟨vstn, dtn, hvstn, hltn, hlentn, hbtn⟩
    rcases evalList_1 hvstn with ⟨vor0, rfl, hvor0⟩; obtain rfl := eval_var_eq hvor0 rfl
    have htn_ok := hp.typeNamesSound hltn hlentn hbtn
    rcases eval_global_inv hf6 with ⟨vsti, dti, hvsti, hlti, _, hbti⟩
    rw [hp.l_original_type_infos] at hlti; injection hlti with hdti; subst hdti
    rcases evalList_2 hvsti with ⟨vt0, vor1, rfl, hvt0, hvor1⟩
    obtain rfl := eval_var_eq hvt0 rfl; obtain rfl := eval_var_eq hvor1 rfl
    rcases eval_original_type_infos_sound hp hbti with ⟨otypesL, rfl, hlen_ot, hall_ot⟩
    rcases eval_global_inv hf7 with ⟨vsci, dci, hvsci, hlci, _, hbci⟩
    rw [hp.l_original_ctor_infos] at hlci; injection hlci with hdci; subst hdci
    rcases evalList_2 hvsci with ⟨vc0, vocs, rfl, hvc0, hvocs⟩
    obtain rfl := eval_var_eq hvc0 rfl
    rcases eval_global_inv hvocs with ⟨vscs, dcs, hvscs, hlcs, _, hbcs⟩
    rw [hp.l_ctor_specs] at hlcs; injection hlcs with hdcs; subst hdcs
    rcases evalList_1 hvscs with ⟨vor2, rfl, hvor2⟩; obtain rfl := eval_var_eq hvor2 rfl
    -- Extract vocs = encodeList ocsL from original-ctor-infos succeeding
    have hocs_list : ∃ ocsL, vocs = encodeList ocsL := by
      have aux : ∀ n0 {ct0 oc0 res0 : Val},
          EvalN p n0 [("ctors", ct0), ("ocs", oc0)] fn_original_ctor_infos.body (Result.val res0) →
          ∃ l, oc0 = encodeList l := by
        intro n0; induction n0 using Nat.strongRecOn with
        | ind n0 ih0 =>
          intro ct0 oc0 res0 h0
          rcases evalN_matchE_inv h0 with ⟨_, v0, rfl, hv0, hm0⟩; obtain rfl := evalN_var_eq hv0 rfl
          rcases matchN_con_inv hm0 with ⟨_, a0, rfl, rfl, hl0, _⟩ | ⟨_, rfl, _, hm0'⟩
          · rcases a0 with _ | _
            · exact ⟨[], rfl⟩
            · cases hl0
          · rcases matchN_con_inv hm0' with ⟨_, a1, rfl, rfl, hl1, hb0⟩ | ⟨_, _, _, hnil⟩
            · rcases a1 with _ | ⟨xh, _ | ⟨xt, _ | _⟩⟩ <;> try (cases hl1)
              rcases evalN_matchE_inv hb0 with ⟨_, _, rfl, _, hm1⟩
              rcases matchN_con_inv hm1 with ⟨_, ai, rfl, rfl, hli, hb1⟩ | ⟨_, _, _, hnil2⟩
              · rcases ai with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try (cases hli)
                rcases evalN_matchE_inv hb1 with ⟨_, _, rfl, _, hm2⟩
                rcases matchN_con_inv hm2 with ⟨_, ac, rfl, rfl, hlc, hb2⟩ | ⟨_, _, _, hnil3⟩
                · rcases ac with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try (cases hlc)
                  rcases evalN_matchE_inv hb2 with ⟨_, _, rfl, _, hm3⟩
                  rcases matchN_con_inv hm3 with ⟨_, aci, rfl, rfl, hlci, hb3⟩ | ⟨_, _, _, hnil4⟩
                  · rcases aci with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlci)
                    rcases evalN_con_inv hb3 with ⟨_, vsc2, rfl, hvsc2, _⟩
                    rcases evalListN_2 hvsc2 with ⟨_, _, _, vtl2, _, _, rfl, _, hvtl2⟩
                    rcases evalN_global_inv hvtl2 with ⟨mg, vsg2, dg2, rfl, hvsg2, hlg2, _, hbg2⟩
                    rw [hp.l_original_ctor_infos] at hlg2; injection hlg2 with hdg2; subst hdg2
                    rcases evalListN_2 hvsg2 with ⟨_, _, _, vr2, _, _, rfl, _, hvr2⟩
                    obtain rfl := evalN_var_eq hvr2 rfl
                    rcases ih0 mg (by omega) hbg2 with ⟨l, rfl⟩
                    exact ⟨xh :: l, rfl⟩
                  · cases hnil4
                · cases hnil3
              · cases hnil2
            · cases hnil
      rcases eval_to_evalN hbci with ⟨n0, hn0⟩; exact aux n0 hn0
    rcases hocs_list with ⟨ocsL, rfl⟩
    rcases eval_original_ctor_infos_sound hp hbci with ⟨octorsL, rfl, hlen_oc, hall_oc⟩
    exact ⟨f3, otypesL, octorsL, ocsL, htn_ok, hlen_ot, hbcs, hlen_oc, rfl, hall_ot, hall_oc⟩
  · exact False.elim (hne _ rfl rfl)

/-! ### 14. O-NEST-1 Top-Level `finish-nested` & End-to-End `check-nested` Soundness -/

/-- **O-NEST-1 (Theorem 10 — Top-Level `finish-nested` Soundness):**
    If `S.EnvOk E` and `finish-nested E tr blk gens isRec isRefl k claims ⇓ (Ok E5)`
    where `tr = Translation sp (encodeList origsL) (encodeList auxesL) ttypes (encodeList bodiesL)`,
    `blk = Block us pv names pctx lvl (encodeList typesL) (encodeList ctorsL)`, and `gens = encodeList gensL`, then:
    1. `oblk` is the `original-view` of `blk` restricted strictly to `origsL` (NO auxiliary types/ctors);
    2. `env4t` stages ONLY `oblk`'s original types into `E` (`S.StageTypes`), preserving `S.EnvOk env4t`;
    3. **R-NEST-1 (`check-original-ctors`):** every original constructor type infers to a `Sort` in `env4t`
       and satisfies `ctor-params` against `sp`;
    4. `env4` stages ONLY `oblk`'s original types and original constructors into `E` with `axioms`
       (`S.StageTypes`, `S.StageCtors`), preserving `S.EnvOk env4`;
    5. **R-NEST-2 (`check-bodies`):** `restore-open` is the exact inverse on every original constructor body;
    6. `ogens` is `restore-gens tr gens 0 origsL.length axioms` (zero auxiliary names remain in any
       restored recursor type, rule RHS, or rule type);
    7. `E5` stages ONLY `ogens` into `env4` (`S.StageRecs`), preserving `S.EnvOk E5` (**ENC-5**, no aux leakage);
    8. `S.SelfCheckOk E5 ogens` (`O-IND-4`) and `S.ClaimsOk E5 oblk claims ogens isRec isRefl k auxesL.length` (`O-IND-5`). -/
theorem O_NEST_1_finish_nested_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {E sp ttypes us pv names pctx lvl isRec isRefl k claims E5 : Val}
    {origsL auxesL bodiesL typesL ctorsL gensL : List Val}
    (hok : S.EnvOk E)
    (h : Eval p [("env", E),
                 ("tr", Val.con "Translation" [sp, encodeList origsL, encodeList auxesL, ttypes, encodeList bodiesL]),
                 ("blk", Val.con "Block" [us, pv, names, pctx, lvl, encodeList typesL, encodeList ctorsL]),
                 ("gens", encodeList gensL),
                 ("is-rec", isRec), ("is-refl", isRefl), ("k", k), ("claims", claims)]
      fn_finish_nested.body (Result.val (Val.con "Ok" [E5]))) :
    ∃ (onames oblk env4t axioms env4t' env4 : Val) (otypesL octorsL ocsL ogensL : List Val),
      -- 1. Original-view projection (no auxiliary types or constructors)
      S.TypeNames (encodeList origsL) onames ∧
      otypesL.length = origsL.length ∧
      octorsL.length = ocsL.length ∧
      oblk = Val.con "Block" [us, pv, onames, pctx, lvl, encodeList otypesL, encodeList octorsL] ∧
      -- 2. Staging original types for I-CTOR
      S.StageTypes E oblk isRec isRefl (Val.con "Nil" []) env4t ∧
      S.EnvOk env4t ∧
      -- 3. R-NEST-1: every original constructor type well-typed in env4t with p manifest Pi params
      (∀ c ∈ ocsL, ∃ n ty u pctx',
        c = Val.con "IndCtor" [n, ty] ∧
        S.HasType env4t us (Val.con "Ctx" [Val.int 0, Val.con "Nil" []]) ty (Val.con "Sort" [u]) ∧
        S.ScopeCtx sp pctx' ∧
        S.CtorParamsOk env4t us ty pv pctx') ∧
      -- 4. Block axioms and staging ONLY original types & constructors into env4
      (∃ bnames, S.TypeNames (encodeList origsL) bnames ∧ S.BlockAxioms E (encodeList origsL) bnames axioms) ∧
      S.StageTypes E oblk isRec isRefl axioms env4t' ∧
      S.StageCtors env4t' oblk axioms env4 ∧
      S.EnvOk env4 ∧
      -- 5. R-NEST-2: restore-open is exact inverse on every original constructor body
      (∀ pr ∈ bodiesL, ∃ b b1,
        pr = Val.con "MkPair" [b, b1] ∧
        Eval p [("tr", Val.con "Translation" [sp, encodeList origsL, encodeList auxesL, ttypes, encodeList bodiesL]),
                ("e", b1)] fn_restore_open.body (Result.val b)) ∧
      -- 6. Restored recursors (zero auxiliary names remaining)
      ogensL.length = gensL.length ∧
      -- 7. Staging ONLY restored recursors into E5 (ENC-5 preserved, zero auxiliary leakage)
      S.StageRecs env4 (encodeList ogensL) E5 ∧
      S.EnvOk E5 ∧
      -- 8. Self-check (O-IND-4) and export claim comparison with numNested = |auxesL| (O-IND-5)
      S.SelfCheckOk E5 (encodeList ogensL) ∧
      S.ClaimsOk E5 oblk claims (encodeList ogensL) isRec isRefl k (auxesL.length : Int) := by
  let tr := Val.con "Translation" [sp, encodeList origsL, encodeList auxesL, ttypes, encodeList bodiesL]
  rcases eval_matchE_inv h with ⟨vtr, hvtr, hmtr⟩; obtain rfl := eval_var_eq hvtr rfl
  rcases match_con_inv hmtr with ⟨atr, heq, hltr, hbtr⟩ | ⟨hne, _⟩
  · rcases atr with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩ <;> try (cases hltr)
    injection heq with _ ha; injection ha with h1 ha; injection ha with h2 ha
    injection ha with h3 ha; injection ha with h4 ha; injection ha with h5 _
    subst h1; subst h2; subst h3; subst h4; subst h5
    -- 1. names = type-names origs
    rcases eval_letE_inv hbtr with ⟨vnames, hvnames, hb1⟩
    rcases eval_global_inv hvnames with ⟨vstn, dtn, hvstn, hltn, hlentn, hbtn⟩
    rcases evalList_1 hvstn with ⟨vor0, rfl, hvor0⟩; obtain rfl := eval_var_eq hvor0 rfl
    have htn_ok := hp.typeNamesSound hltn hlentn hbtn
    -- 2. oblk = original-view blk origs
    rcases eval_letE_inv hb1 with ⟨voblk, hvoblk, hb2⟩
    rcases eval_global_inv hvoblk with ⟨vsov, dov, hvsov, hlov, _, hbov⟩
    rw [hp.l_original_view] at hlov; injection hlov with hdov; subst hdov
    rcases evalList_2 hvsov with ⟨vblk0, vor1, rfl, hvblk0, hvor1⟩
    obtain rfl := eval_var_eq hvblk0 rfl; obtain rfl := eval_var_eq hvor1 rfl
    rcases O_NEST_1_original_view_sound hp hbov with ⟨onames, otypesL, octorsL, ocsL, honames, hlen_ot, hcs_ok, hlen_oc, rfl, _, _⟩
    -- 3. env4t = stage-types env oblk is-rec is-refl Nil
    rcases eval_letE_inv hb2 with ⟨venv4t, hvenv4t, hb3⟩
    rcases eval_global_inv hvenv4t with ⟨vsst, dst, hvsst, hlst, hlenst, hbst⟩
    rcases evalList_5 hvsst with ⟨ve0, vob0, vir0, virf0, vnil0, rfl, hve0, hvob0, hvir0, hvirf0, hvnil0⟩
    obtain rfl := eval_var_eq hve0 rfl; obtain rfl := eval_var_eq hvob0 rfl
    obtain rfl := eval_var_eq hvir0 rfl; obtain rfl := eval_var_eq hvirf0 rfl
    rcases eval_con_inv hvnil0 with ⟨vsn0, hvsn0, rfl⟩; obtain rfl := evalList_0 hvsn0
    have hst4t := hp.stageTypesSound hlst hlenst hbst
    have hok4t := S.stageTypesEnvOk hok hst4t
    -- 4. ctors-ok = check-original-ctors env4t oblk sp origs
    rcases eval_letE_inv hb3 with ⟨vctok, hvctok, hb4⟩
    rcases eval_global_inv hvctok with ⟨vsco, dco, hvsco, hlco, _, hbco⟩
    rw [hp.l_check_original_ctors] at hlco; injection hlco with hdco; subst hdco
    rcases evalList_4 hvsco with ⟨ve4t0, vob1, vsp0, vor2, rfl, hve4t0, hvob1, hvsp0, hvor2⟩
    obtain rfl := eval_var_eq hve4t0 rfl; obtain rfl := eval_var_eq hvob1 rfl
    obtain rfl := eval_var_eq hvsp0 rfl; obtain rfl := eval_var_eq hvor2 rfl
    -- Note: check-original-ctors returns True (its lambda always returns True)
    have hvctok_true : vctok = Val.con "True" [] := by
      rcases eval_matchE_inv hbco with ⟨vb, hvb, hmb⟩; obtain rfl := eval_var_eq hvb rfl
      rcases match_con_inv hmb with ⟨ab, _, hlb, hbb⟩ | ⟨hne2, _⟩
      · rcases ab with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (cases hlb)
        rcases eval_global_inv hbb with ⟨vsa, da, hvsa, hla, _, hba⟩
        rw [hp.l_all_p] at hla; injection hla with hda; subst hda
        rcases evalList_2 hvsa with ⟨vcl, _, rfl, hvcl, _⟩
        have hcleq0 := eval_lam_inv hvcl
        -- all? with a closure whose body ends in (True) only returns (True)
        have aux : ∀ n0 {xs0 r0 : Val},
            EvalN p n0 [("p", vcl), ("xs", xs0)] fn_all_p.body (Result.val r0) →
            r0 = Val.con "True" [] := by
          intro n0; induction n0 using Nat.strongRecOn with
          | ind n0 ih0 =>
            intro xs0 r0 h0
            rcases evalN_matchE_inv h0 with ⟨_, v0, rfl, hv0, hm0⟩; obtain rfl := evalN_var_eq hv0 rfl
            rcases matchN_con_inv hm0 with ⟨_, a0, rfl, rfl, hl0, hb0⟩ | ⟨_, rfl, _, hm0'⟩
            · rcases a0 with _ | _ <;> try (cases hl0)
              rcases evalN_con_inv hb0 with ⟨_, vs0, _, hvs0, rfl⟩; obtain rfl := evalListN_0 hvs0; rfl
            · rcases matchN_con_inv hm0' with ⟨_, a1, rfl, rfl, hl1, hb1'⟩ | ⟨_, _, _, hnil⟩
              · rcases a1 with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try (cases hl1)
                rcases evalN_matchE_inv hb1' with ⟨_, _, rfl, hcall, hmc⟩
                rcases matchN_bool_inv hmc with ⟨_, _, ⟨rfl, hT⟩ | ⟨rfl, _⟩⟩
                · rcases evalN_global_inv hT with ⟨mg, vsg, dg, rfl, hvsg, hlg, _, hbg⟩
                  rw [hp.l_all_p] at hlg; injection hlg with hdg; subst hdg
                  rcases evalListN_2 hvsg with ⟨_, _, vp2, _, _, _, rfl, hvp2, _⟩
                  obtain rfl := evalN_var_eq hvp2 rfl
                  exact ih0 mg (by omega) hbg
                · -- Closure body cannot return False because it ends in (True)
                  rcases evalN_call_inv hcall with ⟨_, _, _, _, _, rfl, hfn, _, _, hcb⟩
                  have hceq := evalN_var_eq hfn rfl
                  rw [hcleq0] at hceq
                  injection hceq with hps hbd hce; subst hps; subst hbd; subst hce
                  rcases evalN_matchE_inv hcb with ⟨_, _, rfl, _, hmc2⟩
                  rcases matchN_con_inv hmc2 with ⟨_, ac, rfl, _, hlc, hbc⟩ | ⟨_, _, _, hnil2⟩
                  · rcases ac with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try (cases hlc)
                    rcases evalN_letE_inv hbc with ⟨_, _, rfl, _, hl1'⟩
                    rcases evalN_letE_inv hl1' with ⟨_, _, rfl, _, hl2'⟩
                    rcases evalN_letE_inv hl2' with ⟨_, _, rfl, _, hl3'⟩
                    rcases evalN_con_inv hl3' with ⟨_, _, _, _, hbad⟩; simp at hbad
                  · cases hnil2
              · cases hnil
        rcases eval_to_evalN hba with ⟨n0, hn0⟩; exact aux n0 hn0
      · exact False.elim (hne2 _ rfl rfl)
    have hctors_ok := O_NEST_1_check_original_ctors_sound hp hbco hcs_ok hvctok_true
    -- 5. axioms = block-axioms env origs names
    rcases eval_letE_inv hb4 with ⟨vaxioms, hvaxioms, hb5⟩
    rcases eval_global_inv hvaxioms with ⟨vsba, dba, hvsba, hlba, hlenba, hbba⟩
    rcases evalList_3 hvsba with ⟨ve1, vor3, vnm1, rfl, hve1, hvor3, hvnm1⟩
    obtain rfl := eval_var_eq hve1 rfl; obtain rfl := eval_var_eq hvor3 rfl; obtain rfl := eval_var_eq hvnm1 rfl
    have hax_ok := hp.blockAxiomsSound hlba hlenba hbba
    -- 6. env4 = stage-ctors (stage-types env oblk is-rec is-refl axioms) oblk axioms
    rcases eval_letE_inv hb5 with ⟨venv4, hvenv4, hb6⟩
    rcases eval_global_inv hvenv4 with ⟨vssc, dsc, hvssc, hlsc, hlensc, hbsc⟩
    rcases evalList_3 hvssc with ⟨venv4t', vob2, vax1, rfl, hvenv4t', hvob2, hvax1⟩
    obtain rfl := eval_var_eq hvob2 rfl; obtain rfl := eval_var_eq hvax1 rfl
    rcases eval_global_inv hvenv4t' with ⟨vsst2, dst2, hvsst2, hlst2, hlenst2, hbst2⟩
    rcases evalList_5 hvsst2 with ⟨ve2, vob3, vir1, virf1, vax2, rfl, hve2, hvob3, hvir1, hvirf1, hvax2⟩
    obtain rfl := eval_var_eq hve2 rfl; obtain rfl := eval_var_eq hvob3 rfl
    obtain rfl := eval_var_eq hvir1 rfl; obtain rfl := eval_var_eq hvirf1 rfl; obtain rfl := eval_var_eq hvax2 rfl
    have hst4t' := hp.stageTypesSound hlst2 hlenst2 hbst2
    have hok4t' := S.stageTypesEnvOk hok hst4t'
    have hst4 := hp.stageCtorsSound hlsc hlensc hbsc
    have hok4 := S.stageCtorsEnvOk hok4t' hst4
    -- 7. bodies-ok = check-bodies tr bodies
    rcases eval_letE_inv hb6 with ⟨vbok, hvbok, hb7⟩
    rcases eval_global_inv hvbok with ⟨vscb, dcb, hvscb, hlcb, _, hbcb⟩
    rw [hp.l_check_bodies] at hlcb; injection hlcb with hdcb; subst hdcb
    rcases evalList_2 hvscb with ⟨vtr0, vbd0, rfl, hvtr0, hvbd0⟩
    obtain rfl := eval_var_eq hvtr0 rfl; obtain rfl := eval_var_eq hvbd0 rfl
    rcases O_NEST_1_check_bodies_sound hp hbcb with ⟨_, hbodies_ok⟩
    -- 8. ogens = restore-gens tr gens 0 (length origs) axioms
    rcases eval_letE_inv hb7 with ⟨vogens, hvogens, hb8⟩
    rcases eval_global_inv hvogens with ⟨vsrg, drg, hvsrg, hlrg, _, hbrg⟩
    rw [hp.l_restore_gens] at hlrg; injection hlrg with hdrg; subst hdrg
    rcases evalList_5 hvsrg with ⟨vtr1, vg0, v0, vleno, vax3, rfl, hvtr1, hvg0, hv0, hvleno, hvax3⟩
    obtain rfl := eval_var_eq hvtr1 rfl; obtain rfl := eval_var_eq hvg0 rfl
    obtain rfl := eval_int_inv hv0; obtain rfl := eval_var_eq hvax3 rfl
    rcases eval_global_inv hvleno with ⟨vslo, dlo, hvslo, hllo, _, hblo⟩
    rw [hp.l_length] at hllo; injection hllo with hdlo; subst hdlo
    rcases evalList_1 hvslo with ⟨vor4, rfl, hvor4⟩; obtain rfl := eval_var_eq hvor4 rfl
    have hleno_eq := eval_length_eq hp hblo; subst hleno_eq
    rcases (O_NEST_1_restore_sound hp).2.2.2.2.2 hbrg with ⟨ogensL, rfl, hlen_og, _⟩
    -- 9. env5 = stage-recs env4 ogens
    rcases eval_letE_inv hb8 with ⟨venv5, hvenv5, hb9⟩
    rcases eval_global_inv hvenv5 with ⟨vssr, dsr, hvssr, hlsr, hlensr, hbsr⟩
    rcases evalList_2 hvssr with ⟨ve4', vog0, rfl, hve4', hvog0⟩
    obtain rfl := eval_var_eq hve4' rfl; obtain rfl := eval_var_eq hvog0 rfl
    have hst5 := hp.stageRecsSound hlsr hlensr hbsr
    have hok5 := S.stageRecsEnvOk hok4 hst5
    -- 10. sane = self-check env5 ogens
    rcases eval_letE_inv hb9 with ⟨vsane, hvsane, hb10⟩
    rcases eval_global_inv hvsane with ⟨vsschk, dschk, hvsschk, hlschk, hlenschk, hbschk⟩
    rcases evalList_2 hvsschk with ⟨ve5', vog1, rfl, hve5', hvog1⟩
    obtain rfl := eval_var_eq hve5' rfl; obtain rfl := eval_var_eq hvog1 rfl
    have hself_ok := hp.selfCheckSound hlschk hlenschk hbschk
    -- 11. exported = compare-claims env5 oblk claims ogens is-rec is-refl k (length auxes)
    rcases eval_letE_inv hb10 with ⟨vexp, hvexp, hb11⟩
    rcases eval_global_inv hvexp with ⟨vscc, dcc, hvscc, hlcc, hlencc, hbcc⟩
    rcases evalList_8 hvscc with ⟨c1, c2, c3, c4, c5, c6, c7, c8, rfl, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
    obtain rfl := eval_var_eq hc1 rfl; obtain rfl := eval_var_eq hc2 rfl
    obtain rfl := eval_var_eq hc3 rfl; obtain rfl := eval_var_eq hc4 rfl
    obtain rfl := eval_var_eq hc5 rfl; obtain rfl := eval_var_eq hc6 rfl; obtain rfl := eval_var_eq hc7 rfl
    rcases eval_global_inv hc8 with ⟨vsla, dla, hvsla, hlla, _, hbla⟩
    rw [hp.l_length] at hlla; injection hlla with hdla; subst hdla
    rcases evalList_1 hvsla with ⟨vau0, rfl, hvau0⟩; obtain rfl := eval_var_eq hvau0 rfl
    have hlena_eq := eval_length_eq hp hbla; subst hlena_eq
    have hclaims_ok := hp.compareClaimsSound hlcc hlencc hbcc
    -- 12. (Ok env5)
    rcases eval_con_inv hb11 with ⟨vsok, hvsok, hokeq⟩
    rcases evalList_1 hvsok with ⟨ve5'', rfl, hve5''⟩; obtain rfl := eval_var_eq hve5'' rfl
    injection hokeq with _ hoka; injection hoka with he5eq _; subst he5eq
    -- Note: `onames` from `original-view` and `vnames` from `finish-nested` both satisfy `S.TypeNames (encodeList origsL)`
    exact ⟨onames, _, venv4t, vaxioms, venv4t', venv4, otypesL, octorsL, ocsL, ogensL,
      honames, hlen_ot, hlen_oc, rfl, hst4t, hok4t, hctors_ok,
      ⟨vnames, htn_ok, hax_ok⟩,
      hst4t', hst4, hok4, hbodies_ok, hlen_og, hst5, hok5, hself_ok, hclaims_ok⟩
  · exact False.elim (hne _ rfl rfl)

/-- **O-NEST-1 (Theorem 11 — End-to-End Nested Inductive Check Soundness):**
    Composes `nested-translate`, `check-nested-fresh`, and `finish-nested`:
    if `S.EnvOk E`, `nested-translate` translates a nested block into `tr`,
    `check-nested-fresh` verifies all auxiliary recursor names `I_1.rec_1 .. I_1.rec_m`
    are fresh in `E` and disjoint from `allNames`, and `finish-nested` returns `(Ok E5)`,
    then `S.EnvOk E5` (ENC-5), no auxiliary constants leak into `E5`, every original
    constructor passed `I-CTOR` (R-NEST-1), `restore-open` is invertible on all original
    constructor bodies (R-NEST-2), and both `self-check` (`O-IND-4`) and `compare-claims`
    with `numNested = |auxesL|` (`O-IND-5`) succeeded in `E5`. -/
theorem O_NEST_1_check_nested_sound {p : Prog} {S : NestSem p} (hp : NestProg p S)
    {E us pv sp ttypes names pctx lvl isRec isRefl k claims E5 : Val}
    {tsL auxesL bodiesL typesL ctorsL gensL allNames : List Val}
    (hok : S.EnvOk E)
    (htr : Eval p [("env", E), ("us", us), ("p", pv), ("types", encodeList tsL)]
      fn_nested_translate.body
      (Result.val (Val.con "Some" [Val.con "Translation" [sp, encodeList tsL, encodeList auxesL, ttypes, encodeList bodiesL]])))
    (hfresh : Eval p [("env", E),
                      ("tr", Val.con "Translation" [sp, encodeList tsL, encodeList auxesL, ttypes, encodeList bodiesL]),
                      ("all-names", encodeList allNames), ("k", Val.int 1)]
      fn_check_nested_fresh.body (Result.val (Val.con "True" [])))
    (hfin : Eval p [("env", E),
                    ("tr", Val.con "Translation" [sp, encodeList tsL, encodeList auxesL, ttypes, encodeList bodiesL]),
                    ("blk", Val.con "Block" [us, pv, names, pctx, lvl, encodeList typesL, encodeList ctorsL]),
                    ("gens", encodeList gensL),
                    ("is-rec", isRec), ("is-refl", isRefl), ("k", k), ("claims", claims)]
      fn_finish_nested.body (Result.val (Val.con "Ok" [E5]))) :
    auxesL ≠ [] ∧
    (∃ n0 ty0 cs0 rest, tsL = Val.con "IndType" [n0, ty0, cs0] :: rest ∧
      ∀ i : Int, 1 ≤ i → i ≤ (auxesL.length : Int) →
        ∃ n ds ap, S.IntDigits i ds ∧
          Eval p [("xs", encodeList [Val.int 114, Val.int 101, Val.int 99, Val.int 95]), ("ys", ds)]
            fn_append.body (Result.val ap) ∧
          n = Val.con "Str" [n0, ap] ∧ S.EnvLookup E n none ∧ n ∉ allNames) ∧
    S.EnvOk E5 ∧
    (∃ oblk ogensL,
      S.SelfCheckOk E5 (encodeList ogensL) ∧
      S.ClaimsOk E5 oblk claims (encodeList ogensL) isRec isRefl k (auxesL.length : Int)) := by
  rcases O_NEST_1_translate_sound hp htr with
    ⟨n0, ty0, cs0, rest, sp', origs, tnames, cnames, st1, torigs, auxes, taux, ttypes', bodies',
     hts, _, _, _, _, _, _, hne_nil, _, htr_eq⟩
  injection htr_eq with _ htra
  injection htra with _ htra; injection htra with _ htra; injection htra with haux_eq _
  subst haux_eq
  have haux_ne : auxesL ≠ [] := fun hnil => hne_nil (by subst hnil; rfl)
  rw [hts] at hfresh
  have hfr := (O_NEST_1_check_nested_fresh_sound hp hfresh).2
  rcases O_NEST_1_finish_nested_sound hp hok hfin with
    ⟨_, oblk, _, _, _, _, _, _, _, ogensL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hok5, hsc, hcl⟩
  exact ⟨haux_ne, ⟨n0, ty0, cs0, rest, hts, hfr⟩, hok5, ⟨oblk, ogensL, hsc, hcl⟩⟩

end Lean4Lisp.Proofs.O_NEST_1
