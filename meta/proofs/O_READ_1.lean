-- meta/proofs/O_READ_1.lean -- Mechanised Lean 4 proof of obligation O-READ-1
-- directly over the auto-exported KC AST of kernel/export.kc (KCReadSlice).
--
-- Proves (sorry-free, checked against Lean4Lisp.Kernel.prog):
--   1. O_READ_1_rd_json_sound (kernel/export.kc, RD-13):
--        rd-json returns v only if v ≠ (JBad) and every nested JSON object has
--        pairwise distinct keys (JsonKeysOk); (JBad) and duplicate-key objects
--        abort with (Malformed).
--   2. O_READ_1_rd_header_sound (kernel/export.kc, RD-1, RD-2):
--        rd-header returns (True) only if line 1 is a single-field {"meta": ...}
--        object whose format.version is a string "M.m.p" of ASCII digits with
--        M = 3 and m = 1; malformed headers abort (Malformed), unsupported
--        versions abort (Unsupported).
--   3. O_READ_1_rd_object_sound (kernel/export.kc, RD-6):
--        rd-object returns fields only if v is a JObj whose key set equals the
--        exact required key list (no missing, duplicate, or unknown keys).
--   4. O_READ_1_index_tables_sound (kernel/export.kc, RD-8, RD-9, RD-10, M-1):
--        rd-index, rd-define, rd-ref, and the name/level/expr record decoders
--        preserve well-formed ENC-1/2/3 tables, reject negative/duplicate/
--        undefined/forward-referenced indices with (Malformed), and extend
--        tables monotonically.
--   5. O_READ_1_read_lines_fold (kernel/export.kc, Theorem 3.1):
--        chunking equivalence (left-fold property) of read-lines over append.
--   6. O_READ_1_read_export_sound (kernel/export.kc, RD-1..RD-13, M-1..M-7):
--        if read-export returns (Items items), line 1 satisfies RD-1/RD-2/RD-13,
--        all subsequent lines satisfy RD-13, every decoded item satisfies
--        ENC-1..ENC-4 well-formedness (WFInputItem), AND the output satisfies the
--        independent declarative denotational specification `DenotesExport lines items`
--        (with non-triviality lemmas `DenotesExport_preserves_decl_count` and
--        `DenotesExport_decl_nonempty` ruling out dropped/fabricated declarations);
--        empty files abort (Malformed).

import KCReadSlice

namespace Lean4Lisp.Proofs.O_READ_1

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.ReadSlice

/-! ### 1. Program lookup lemmas (by reflection on `Lean4Lisp.Kernel.prog`) -/

section Lookups
set_option maxRecDepth 4096

theorem lookup_not : lookupProg prog "not" = some fn_not := rfl
theorem lookup_length : lookupProg prog "length" = some fn_length := rfl
theorem lookup_member_p : lookupProg prog "member?" = some fn_member_p := rfl
theorem lookup_distinct_p : lookupProg prog "distinct?" = some fn_distinct_p := rfl
theorem lookup_append : lookupProg prog "append" = some fn_append := rfl
theorem lookup_reverse_onto : lookupProg prog "reverse-onto" = some fn_reverse_onto := rfl
theorem lookup_reverse : lookupProg prog "reverse" = some fn_reverse := rfl
theorem lookup_adjoin : lookupProg prog "adjoin" = some fn_adjoin := rfl
theorem lookup_position_from : lookupProg prog "position-from" = some fn_position_from := rfl
theorem lookup_position : lookupProg prog "position" = some fn_position := rfl
theorem lookup_nth : lookupProg prog "nth" = some fn_nth := rfl
theorem lookup_take : lookupProg prog "take" = some fn_take := rfl
theorem lookup_drop : lookupProg prog "drop" = some fn_drop := rfl
theorem lookup_tree_insert : lookupProg prog "tree-insert" = some fn_tree_insert := rfl
theorem lookup_tree_lookup : lookupProg prog "tree-lookup" = some fn_tree_lookup := rfl
theorem lookup_read_export : lookupProg prog "read-export" = some fn_read_export := rfl
theorem lookup_read_header : lookupProg prog "read-header" = some fn_read_header := rfl
theorem lookup_read_lines : lookupProg prog "read-lines" = some fn_read_lines := rfl
theorem lookup_read_items : lookupProg prog "read-items" = some fn_read_items := rfl
theorem lookup_rd_bad : lookupProg prog "rd-bad" = some fn_rd_bad := rfl
theorem lookup_rd_json : lookupProg prog "rd-json" = some fn_rd_json := rfl
theorem lookup_json_keys_ok_p : lookupProg prog "json-keys-ok?" = some fn_json_keys_ok_p := rfl
theorem lookup_json_fields_ok_p : lookupProg prog "json-fields-ok?" = some fn_json_fields_ok_p := rfl
theorem lookup_json_items_ok_p : lookupProg prog "json-items-ok?" = some fn_json_items_ok_p := rfl
theorem lookup_field_keys : lookupProg prog "field-keys" = some fn_field_keys := rfl
theorem lookup_rd_header : lookupProg prog "rd-header" = some fn_rd_header := rfl
theorem lookup_rd_member : lookupProg prog "rd-member" = some fn_rd_member := rfl
theorem lookup_rd_parse_version : lookupProg prog "rd-parse-version" = some fn_rd_parse_version := rfl
theorem lookup_rd_version_ok_p : lookupProg prog "rd-version-ok?" = some fn_rd_version_ok_p := rfl
theorem lookup_rd_fmt32_p : lookupProg prog "rd-fmt32?" = some fn_rd_fmt32_p := rfl
theorem lookup_rd_hex_digit : lookupProg prog "rd-hex-digit" = some fn_rd_hex_digit := rfl
theorem lookup_rd_hex_bytes : lookupProg prog "rd-hex-bytes" = some fn_rd_hex_bytes := rfl
theorem lookup_rd_split_dot : lookupProg prog "rd-split-dot" = some fn_rd_split_dot := rfl
theorem lookup_digits_p : lookupProg prog "digits?" = some fn_digits_p := rfl
theorem lookup_all_digits_p : lookupProg prog "all-digits?" = some fn_all_digits_p := rfl
theorem lookup_digits_value : lookupProg prog "digits-value" = some fn_digits_value := rfl
theorem lookup_digits_small : lookupProg prog "digits-small" = some fn_digits_small := rfl
theorem lookup_rd_record : lookupProg prog "rd-record" = some fn_rd_record := rfl
theorem lookup_rd_add_item : lookupProg prog "rd-add-item" = some fn_rd_add_item := rfl
theorem lookup_rd_has_p : lookupProg prog "rd-has?" = some fn_rd_has_p := rfl
theorem lookup_rd_field : lookupProg prog "rd-field" = some fn_rd_field := rfl
theorem lookup_rd_get : lookupProg prog "rd-get" = some fn_rd_get := rfl
theorem lookup_rd_object : lookupProg prog "rd-object" = some fn_rd_object := rfl
theorem lookup_all_members_p : lookupProg prog "all-members?" = some fn_all_members_p := rfl
theorem lookup_rd_index_record : lookupProg prog "rd-index-record" = some fn_rd_index_record := rfl
theorem lookup_rd_other_field : lookupProg prog "rd-other-field" = some fn_rd_other_field := rfl
theorem lookup_rd_key : lookupProg prog "rd-key" = some fn_rd_key := rfl
theorem lookup_rd_index : lookupProg prog "rd-index" = some fn_rd_index := rfl
theorem lookup_rd_define : lookupProg prog "rd-define" = some fn_rd_define := rfl
theorem lookup_rd_ref : lookupProg prog "rd-ref" = some fn_rd_ref := rfl
theorem lookup_rd_name_ref : lookupProg prog "rd-name-ref" = some fn_rd_name_ref := rfl
theorem lookup_rd_level_ref : lookupProg prog "rd-level-ref" = some fn_rd_level_ref := rfl
theorem lookup_rd_expr_ref : lookupProg prog "rd-expr-ref" = some fn_rd_expr_ref := rfl
theorem lookup_rd_nat : lookupProg prog "rd-nat" = some fn_rd_nat := rfl
theorem lookup_rd_bool : lookupProg prog "rd-bool" = some fn_rd_bool := rfl
theorem lookup_rd_string : lookupProg prog "rd-string" = some fn_rd_string := rfl
theorem lookup_rd_array : lookupProg prog "rd-array" = some fn_rd_array := rfl
theorem lookup_rd_names : lookupProg prog "rd-names" = some fn_rd_names := rfl
theorem lookup_rd_name_refs : lookupProg prog "rd-name-refs" = some fn_rd_name_refs := rfl
theorem lookup_rd_level_refs : lookupProg prog "rd-level-refs" = some fn_rd_level_refs := rfl
theorem lookup_rd_enum : lookupProg prog "rd-enum" = some fn_rd_enum := rfl
theorem lookup_rd_binder_info : lookupProg prog "rd-binder-info" = some fn_rd_binder_info := rfl
theorem lookup_rd_nat_string : lookupProg prog "rd-nat-string" = some fn_rd_nat_string := rfl
theorem lookup_rd_name_record : lookupProg prog "rd-name-record" = some fn_rd_name_record := rfl
theorem lookup_rd_level_record : lookupProg prog "rd-level-record" = some fn_rd_level_record := rfl
theorem lookup_rd_level_pair : lookupProg prog "rd-level-pair" = some fn_rd_level_pair := rfl
theorem lookup_rd_expr_record : lookupProg prog "rd-expr-record" = some fn_rd_expr_record := rfl
theorem lookup_rd_expr : lookupProg prog "rd-expr" = some fn_rd_expr := rfl
theorem lookup_rd_binder : lookupProg prog "rd-binder" = some fn_rd_binder := rfl
theorem lookup_rd_decl : lookupProg prog "rd-decl" = some fn_rd_decl := rfl
theorem lookup_rd_plain : lookupProg prog "rd-plain" = some fn_rd_plain := rfl
theorem lookup_rd_hints : lookupProg prog "rd-hints" = some fn_rd_hints := rfl
theorem lookup_rd_safety : lookupProg prog "rd-safety" = some fn_rd_safety := rfl
theorem lookup_rd_quot_kind : lookupProg prog "rd-quot-kind" = some fn_rd_quot_kind := rfl
theorem lookup_rd_inductive : lookupProg prog "rd-inductive" = some fn_rd_inductive := rfl
theorem lookup_rd_type_records : lookupProg prog "rd-type-records" = some fn_rd_type_records := rfl
theorem lookup_rd_ctor_records : lookupProg prog "rd-ctor-records" = some fn_rd_ctor_records := rfl
theorem lookup_rd_rec_records : lookupProg prog "rd-rec-records" = some fn_rd_rec_records := rfl
theorem lookup_rd_rules : lookupProg prog "rd-rules" = some fn_rd_rules := rfl
theorem lookup_rd_any_unsafe_p : lookupProg prog "rd-any-unsafe?" = some fn_rd_any_unsafe_p := rfl
theorem lookup_rd_claims : lookupProg prog "rd-claims" = some fn_rd_claims := rfl
theorem lookup_rd_pending_names : lookupProg prog "rd-pending-names" = some fn_rd_pending_names := rfl
theorem lookup_rd_type_names_lists : lookupProg prog "rd-type-names-lists" = some fn_rd_type_names_lists := rfl
theorem lookup_rd_claim_names : lookupProg prog "rd-claim-names" = some fn_rd_claim_names := rfl
theorem lookup_rd_dedup : lookupProg prog "rd-dedup" = some fn_rd_dedup := rfl
theorem lookup_rd_dedup_onto : lookupProg prog "rd-dedup-onto" = some fn_rd_dedup_onto := rfl
theorem lookup_rd_inductive_item : lookupProg prog "rd-inductive-item" = some fn_rd_inductive_item := rfl
theorem lookup_rd_ind_types : lookupProg prog "rd-ind-types" = some fn_rd_ind_types := rfl
theorem lookup_rd_ind_ctors : lookupProg prog "rd-ind-ctors" = some fn_rd_ind_ctors := rfl
theorem lookup_rd_ind_names : lookupProg prog "rd-ind-names" = some fn_rd_ind_names := rfl
theorem lookup_rd_input_names : lookupProg prog "rd-input-names" = some fn_rd_input_names := rfl
theorem lookup_rd_ctor_input_names : lookupProg prog "rd-ctor-input-names" = some fn_rd_ctor_input_names := rfl
theorem lookup_rd_type_claim_names : lookupProg prog "rd-type-claim-names" = some fn_rd_type_claim_names := rfl
theorem lookup_rd_claim_list_names : lookupProg prog "rd-claim-list-names" = some fn_rd_claim_list_names := rfl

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

private theorem eval_int_eq {p : Prog} {env : Env} {n m : Int}
    (h : Eval p env (Expr.int n) (Result.val (Val.int m))) : m = n := by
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

private theorem eval_abort_inv {p : Prog} {env : Env} {te pe : Expr} {r : Result}
    (h : Eval p env (Expr.abort te pe) r) :
    ∃ tv pv, Eval p env te (Result.val tv) ∧ Eval p env pe (Result.val pv) ∧
      r = Result.abort tv pv := by
  cases h with
  | abort _ _ _ tv pv ht hp => exact ⟨tv, pv, ht, hp, rfl⟩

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
      Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧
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

private theorem evalList_6_inv {p : Prog} {env : Env} {e1 e2 e3 e4 e5 e6 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4, e5, e6] vs) :
    ∃ v1 v2 v3 v4 v5 v6, vs = [v1, v2, v3, v4, v5, v6] ∧
      Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧
      Eval p env e3 (Result.val v3) ∧ Eval p env e4 (Result.val v4) ∧
      Eval p env e5 (Result.val v5) ∧ Eval p env e6 (Result.val v6) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rcases evalList_5_inv hrest with ⟨v2, v3, v4, v5, v6, rfl, h2, h3, h4, h5, h6⟩
  exact ⟨v1, v2, v3, v4, v5, v6, rfl, h1, h2, h3, h4, h5, h6⟩

private theorem evalList_7_inv {p : Prog} {env : Env} {e1 e2 e3 e4 e5 e6 e7 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4, e5, e6, e7] vs) :
    ∃ v1 v2 v3 v4 v5 v6 v7, vs = [v1, v2, v3, v4, v5, v6, v7] ∧
      Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧
      Eval p env e3 (Result.val v3) ∧ Eval p env e4 (Result.val v4) ∧
      Eval p env e5 (Result.val v5) ∧ Eval p env e6 (Result.val v6) ∧
      Eval p env e7 (Result.val v7) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rcases evalList_6_inv hrest with ⟨v2, v3, v4, v5, v6, v7, rfl, h2, h3, h4, h5, h6, h7⟩
  exact ⟨v1, v2, v3, v4, v5, v6, v7, rfl, h1, h2, h3, h4, h5, h6, h7⟩

private theorem evalList_10_inv {p : Prog} {env : Env}
    {e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : Expr} {vs : List Val}
    (h : EvalList p env [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] vs) :
    ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9 v10, vs = [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] ∧
      Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧
      Eval p env e3 (Result.val v3) ∧ Eval p env e4 (Result.val v4) ∧
      Eval p env e5 (Result.val v5) ∧ Eval p env e6 (Result.val v6) ∧
      Eval p env e7 (Result.val v7) ∧ Eval p env e8 (Result.val v8) ∧
      Eval p env e9 (Result.val v9) ∧ Eval p env e10 (Result.val v10) := by
  rcases evalList_cons_inv h with ⟨v1, r1, rfl, h1, hr1⟩
  rcases evalList_cons_inv hr1 with ⟨v2, r2, rfl, h2, hr2⟩
  rcases evalList_cons_inv hr2 with ⟨v3, r3, rfl, h3, hr3⟩
  rcases evalList_7_inv hr3 with ⟨v4, v5, v6, v7, v8, v9, v10, rfl, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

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

private theorem vargs_3_of_len3 {a b c : String} {vargs : List Val}
    (h : ([a, b, c] : List String).length = vargs.length) :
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

private theorem vargs_10_of_len10 {a b c d e f g h1 i j : String} {vargs : List Val}
    (h : ([a, b, c, d, e, f, g, h1, i, j] : List String).length = vargs.length) :
    ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9 v10, vargs = [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] := by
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
                    | nil => simp at h
                    | cons v10 r10 =>
                      cases r10 with
                      | nil => exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, rfl⟩
                      | cons _ _ => simp at h

/-! ### `valEq` soundness -/

mutual
  theorem valEq_eq_some_true : ∀ (a b : Val), valEq a b = some true → a = b
    | Val.int m, Val.int n, h => by
        simp [valEq] at h; rw [h]
    | Val.con t1 a1, Val.con t2 a2, h => by
        simp only [valEq] at h
        split at h
        · simp at h
        · rename_i hne
          simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hne
          rw [Decidable.of_not_not hne.1, valListEq_eq_some_true a1 a2 h]
    | Val.closure _ _ _, _, h => by simp [valEq] at h
    | _, Val.closure _ _ _, h => by cases ‹Val› <;> simp [valEq] at h
    | Val.int _, Val.con _ _, h => by simp [valEq] at h
    | Val.con _ _, Val.int _, h => by simp [valEq] at h

  theorem valListEq_eq_some_true : ∀ (xs ys : List Val), valListEq xs ys = some true → xs = ys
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

mutual
  theorem valEq_eq_some_false : ∀ (a b : Val), valEq a b = some false → a ≠ b
    | Val.int m, Val.int n, h => by
        simp [valEq] at h; intro heq; injection heq with heq'; exact h heq'
    | Val.con t1 a1, Val.con t2 a2, h => by
        simp only [valEq] at h
        split at h
        · rename_i hne
          intro heq; injection heq with ht ha; subst ht; subst ha
          simp at hne
        · intro heq; injection heq with _ ha; subst ha
          exact valListEq_eq_some_false a1 a1 h rfl
    | Val.closure _ _ _, _, h => by simp [valEq] at h
    | _, Val.closure _ _ _, h => by cases ‹Val› <;> simp [valEq] at h
    | Val.int _, Val.con _ _, _ => by intro heq; cases heq
    | Val.con _ _, Val.int _, _ => by intro heq; cases heq

  theorem valListEq_eq_some_false : ∀ (xs ys : List Val), valListEq xs ys = some false → xs ≠ ys
    | [], [], h => by simp [valListEq] at h
    | x :: xs, y :: ys, h => by
        simp only [valListEq] at h
        cases hx : valEq x y with
        | none => rw [hx] at h; simp at h
        | some b =>
          rw [hx] at h
          cases b with
          | false =>
            intro heq; injection heq with hxy _
            exact valEq_eq_some_false x y hx hxy
          | true =>
            intro heq; injection heq with _ hxs
            exact valListEq_eq_some_false xs ys h hxs
    | [], _ :: _, _ => by intro heq; cases heq
    | _ :: _, [], _ => by intro heq; cases heq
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

private theorem eval_equal_inv {p : Prog} {env : Env} {e1 e2 : Expr} {w : Val}
    (h : Eval p env (Expr.prim "equal" [e1, e2]) (Result.val w)) :
    ∃ v1 v2 b, Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧
      w = boolVal b ∧ (b = true → v1 = v2) ∧ (b = false → v1 ≠ v2) := by
  rcases eval_prim_inv h with ⟨vs, hvs, hp⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  simp only [evalPrim] at hp
  cases heq : valEq v1 v2 with
  | none => rw [heq] at hp; simp [typeError] at hp
  | some b =>
    rw [heq] at hp; injection hp with hw
    refine ⟨v1, v2, b, h1, h2, hw.symm, ?_, ?_⟩
    · intro hb; subst hb; exact valEq_eq_some_true v1 v2 heq
    · intro hb; subst hb; exact valEq_eq_some_false v1 v2 heq

private theorem eval_equal_true_inv {p : Prog} {env : Env} {e1 e2 : Expr}
    (h : Eval p env (Expr.prim "equal" [e1, e2]) (Result.val (Val.con "True" []))) :
    ∃ v1 v2, Eval p env e1 (Result.val v1) ∧ Eval p env e2 (Result.val v2) ∧ v1 = v2 := by
  rcases eval_equal_inv h with ⟨v1, v2, b, h1, h2, hw, ht, _⟩
  cases b with
  | false => simp [boolVal] at hw
  | true => exact ⟨v1, v2, h1, h2, ht rfl⟩

private theorem eval_int_eq_true_inv {p : Prog} {env : Env} {e1 e2 : Expr}
    (h : Eval p env (Expr.prim "=" [e1, e2]) (Result.val (Val.con "True" []))) :
    ∃ a b : Int, Eval p env e1 (Result.val (Val.int a)) ∧
      Eval p env e2 (Result.val (Val.int b)) ∧ a = b := by
  rcases eval_prim_inv h with ⟨vs, hvs, hp⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases v1 with
  | int a =>
    cases v2 with
    | int b =>
      simp only [evalPrim] at hp
      cases hab : (a == b) with
      | false => rw [hab] at hp; simp [boolVal] at hp
      | true => exact ⟨a, b, h1, h2, beq_iff_eq.mp hab⟩
    | _ => simp [evalPrim, typeError] at hp
  | _ => simp [evalPrim, typeError] at hp

private theorem eval_int_lt_inv {p : Prog} {env : Env} {e1 e2 : Expr} {w : Val}
    (h : Eval p env (Expr.prim "<" [e1, e2]) (Result.val w)) :
    ∃ a b : Int, Eval p env e1 (Result.val (Val.int a)) ∧
      Eval p env e2 (Result.val (Val.int b)) ∧ w = boolVal (decide (a < b)) := by
  rcases eval_prim_inv h with ⟨vs, hvs, hp⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases v1 with
  | int a =>
    cases v2 with
    | int b =>
      simp only [evalPrim] at hp; injection hp with hw
      exact ⟨a, b, h1, h2, hw.symm⟩
    | _ => simp [evalPrim, typeError] at hp
  | _ => simp [evalPrim, typeError] at hp

private theorem eval_int_lt_true_inv {p : Prog} {env : Env} {e1 e2 : Expr}
    (h : Eval p env (Expr.prim "<" [e1, e2]) (Result.val (Val.con "True" []))) :
    ∃ a b : Int, Eval p env e1 (Result.val (Val.int a)) ∧
      Eval p env e2 (Result.val (Val.int b)) ∧ a < b := by
  rcases eval_int_lt_inv h with ⟨a, b, h1, h2, hw⟩
  cases hd : decide (a < b) with
  | false => rw [hd] at hw; simp [boolVal] at hw
  | true => exact ⟨a, b, h1, h2, of_decide_eq_true hd⟩

private theorem eval_int_lt_false_inv {p : Prog} {env : Env} {e1 e2 : Expr}
    (h : Eval p env (Expr.prim "<" [e1, e2]) (Result.val (Val.con "False" []))) :
    ∃ a b : Int, Eval p env e1 (Result.val (Val.int a)) ∧
      Eval p env e2 (Result.val (Val.int b)) ∧ ¬ (a < b) := by
  rcases eval_int_lt_inv h with ⟨a, b, h1, h2, hw⟩
  cases hd : decide (a < b) with
  | true => rw [hd] at hw; simp [boolVal] at hw
  | false => exact ⟨a, b, h1, h2, of_decide_eq_false hd⟩

/-! ### 3. Value encodings and `ReadProg` interface -/

def encodeList : List Val → Val
  | [] => Val.con "Nil" []
  | x :: xs => Val.con "Cons" [x, encodeList xs]

theorem encodeList_injective : ∀ {xs ys : List Val}, encodeList xs = encodeList ys → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [encodeList] at h
      injection h with _ ha
      injection ha with hxy hrest
      injection hrest with hrest'
      rw [hxy, encodeList_injective hrest']
  | [], _ :: _, h => by simp [encodeList] at h
  | _ :: _, [], h => by simp [encodeList] at h

def encodeIntList : List Int → Val
  | [] => Val.con "Nil" []
  | n :: ns => Val.con "Cons" [Val.int n, encodeIntList ns]

theorem encodeIntList_eq_encodeList (cs : List Int) :
    encodeIntList cs = encodeList (cs.map Val.int) := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [encodeIntList, encodeList, ih]

theorem encodeIntList_injective : ∀ {xs ys : List Int}, encodeIntList xs = encodeIntList ys → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [encodeIntList] at h
      injection h with _ ha
      injection ha with hxy hrest
      injection hxy with hxy'
      injection hrest with hrest'
      rw [hxy', encodeIntList_injective hrest']
  | [], _ :: _, h => by simp [encodeIntList] at h
  | _ :: _, [], h => by simp [encodeIntList] at h

def encodeStr (s : String) : Val :=
  encodeIntList (s.toList.map fun c => (c.toNat : Int))

def encodeOption : Option Val → Val
  | none => Val.con "None" []
  | some v => Val.con "Some" [v]

def encodeFields (kvs : List (Val × Val)) : Val :=
  encodeList (kvs.map fun (k, v) => Val.con "JField" [k, v])

def IsBoolVal (v : Val) : Prop :=
  v = Val.con "True" [] ∨ v = Val.con "False" []

/-- ASCII digit string predicate (RD-2, RD-12). -/
def IsAsciiDigits (cs : List Int) : Prop :=
  cs ≠ [] ∧ ∀ c ∈ cs, 48 ≤ c ∧ c ≤ 57

/-- Exact decimal value of an ASCII digit list. -/
def digitsValAcc : List Int → Int → Int
  | [], acc => acc
  | c :: rest, acc => digitsValAcc rest (10 * acc + (c - 48))

def digitsVal (cs : List Int) : Int :=
  digitsValAcc cs 0

theorem digitsValAcc_shift (cs : List Int) (acc : Int) :
    digitsValAcc cs acc = acc * (10 : Int) ^ cs.length + digitsValAcc cs 0 := by
  induction cs generalizing acc with
  | nil => simp [digitsValAcc]
  | cons c rest ih =>
    simp only [digitsValAcc, List.length_cons, Int.pow_succ]
    rw [ih (10 * acc + (c - 48)), ih (10 * 0 + (c - 48))]
    have h1 : (10 * acc + (c - 48)) * (10 : Int) ^ rest.length =
        acc * ((10 : Int) ^ rest.length * 10) + (c - 48) * (10 : Int) ^ rest.length := by
      rw [Int.add_mul, Int.mul_comm 10 acc, Int.mul_assoc, Int.mul_comm 10 ((10 : Int) ^ rest.length)]
    have h2 : (10 * 0 + (c - 48)) * (10 : Int) ^ rest.length = (c - 48) * (10 : Int) ^ rest.length := by simp
    rw [h1, h2, Int.add_assoc]

theorem digitsVal_append (xs ys : List Int) :
    digitsVal (xs ++ ys) = digitsVal xs * (10 : Int) ^ ys.length + digitsVal ys := by
  unfold digitsVal
  induction xs generalizing ys with
  | nil => simp [digitsValAcc]
  | cons c rest ih =>
    simp only [List.cons_append, digitsValAcc]
    rw [digitsValAcc_shift (rest ++ ys), digitsValAcc_shift rest]
    rw [List.length_append, Int.pow_add, ih ys]
    have h1 : (10 * 0 + (c - 48)) = (c - 48) := by omega
    rw [h1, Int.add_mul, Int.mul_assoc, Int.add_assoc]

theorem digitsVal_nonneg (cs : List Int) (h : ∀ c ∈ cs, 48 ≤ c ∧ c ≤ 57) :
    0 ≤ digitsVal cs := by
  unfold digitsVal
  suffices ∀ acc, 0 ≤ acc → 0 ≤ digitsValAcc cs acc from this 0 (by omega)
  induction cs with
  | nil => intro acc ha; exact ha
  | cons c rest ih =>
    intro acc ha
    have hc := h c (by simp)
    have hr : ∀ d ∈ rest, 48 ≤ d ∧ d ≤ 57 := fun d hd => h d (by simp [hd])
    simp only [digitsValAcc]
    exact ih hr (10 * acc + (c - 48)) (by omega)

/-- ENC-1 well-formed names (kernel/encoding.md §1). -/
inductive WFName : Val → Prop where
  | anon : WFName (Val.con "Anon" [])
  | str (pre s : Val) : WFName pre → WFName (Val.con "Str" [pre, s])
  | num (pre : Val) (i : Int) : WFName pre → 0 ≤ i → WFName (Val.con "Num" [pre, Val.int i])

/-- ENC-2 well-formed universe levels (kernel/encoding.md §2). -/
inductive WFLevel : Val → Prop where
  | zero : WFLevel (Val.con "Zero" [])
  | succ (l : Val) : WFLevel l → WFLevel (Val.con "Succ" [l])
  | max (a b : Val) : WFLevel a → WFLevel b → WFLevel (Val.con "Max" [a, b])
  | imax (a b : Val) : WFLevel a → WFLevel b → WFLevel (Val.con "IMax" [a, b])
  | param (n : Val) : WFName n → WFLevel (Val.con "Param" [n])

/-- ENC-3 well-formed expressions (kernel/encoding.md §3). -/
inductive WFExpr : Val → Prop where
  | bvar (i : Int) : 0 ≤ i → WFExpr (Val.con "BVar" [Val.int i])
  | sort (l : Val) : WFLevel l → WFExpr (Val.con "Sort" [l])
  | const (n : Val) (ls : List Val) : WFName n → (∀ l ∈ ls, WFLevel l) →
      WFExpr (Val.con "Const" [n, encodeList ls])
  | app (f a : Val) : WFExpr f → WFExpr a → WFExpr (Val.con "App" [f, a])
  | lam (d b : Val) : WFExpr d → WFExpr b → WFExpr (Val.con "Lam" [d, b])
  | pi (d b : Val) : WFExpr d → WFExpr b → WFExpr (Val.con "Pi" [d, b])
  | letE (t v b : Val) : WFExpr t → WFExpr v → WFExpr b → WFExpr (Val.con "Let" [t, v, b])
  | natLit (n : Int) : 0 ≤ n → WFExpr (Val.con "NatLit" [Val.int n])
  | strLit (s : Val) : WFExpr (Val.con "StrLit" [s])
  | byteArrayLit (bs : Val) : WFExpr (Val.con "ByteArrayLit" [bs])
  | proj (tn : Val) (i : Int) (s : Val) : WFName tn → 0 ≤ i → WFExpr s →
      WFExpr (Val.con "Proj" [tn, Val.int i, s])

/-- Well-formed Hint (kernel/encoding.md §6). -/
inductive WFHint : Val → Prop where
  | noHint : WFHint (Val.con "NoHint" [])
  | opaque : WFHint (Val.con "HintOpaque" [])
  | abbrev : WFHint (Val.con "HintAbbrev" [])
  | regular (h : Int) : 0 ≤ h → WFHint (Val.con "HintRegular" [Val.int h])

/-- Well-formed plain declaration kind (kernel/encoding.md §6). -/
def WFDeclKind (k : Val) : Prop :=
  k = Val.con "AxiomK" [] ∨ k = Val.con "DefK" [] ∨
  k = Val.con "ThmK" [] ∨ k = Val.con "OpaqueK" []

/-- Well-formed quotient kind (kernel/encoding.md §6). -/
def WFQuotKind (q : Val) : Prop :=
  q = Val.con "QType" [] ∨ q = Val.con "QCtor" [] ∨
  q = Val.con "QLift" [] ∨ q = Val.con "QInd" []

/-- Well-formed inductive claims (kernel/encoding.md §6). -/
def WFRuleClaim (v : Val) : Prop :=
  ∃ ctor rhs : Val, ∃ nf : Int,
    v = Val.con "RuleClaim" [ctor, Val.int nf, rhs] ∧
    WFName ctor ∧ 0 ≤ nf ∧ WFExpr rhs

def WFIndFlags (v : Val) : Prop :=
  ∃ imp isK hasProj hasEta hasLarge : Val,
    v = Val.con "IndFlags" [imp, isK, hasProj, hasEta, hasLarge] ∧
    IsBoolVal imp ∧ IsBoolVal isK ∧ IsBoolVal hasProj ∧ IsBoolVal hasEta ∧ IsBoolVal hasLarge

def WFFmt (v : Val) : Prop :=
  v = Val.con "Fmt31" [] ∨ v = Val.con "Fmt32" []

def WFTypeClaim (v : Val) : Prop :=
  ∃ name ty isRec isRefl : Val, ∃ us all ctors : List Val, ∃ np ni nn : Int,
    v = Val.con "TypeClaim" [name, encodeList us, ty, Val.int np, Val.int ni,
      encodeList all, encodeList ctors, Val.int nn, isRec, isRefl] ∧
    WFName name ∧ (∀ u ∈ us, WFName u) ∧ WFExpr ty ∧
    0 ≤ np ∧ 0 ≤ ni ∧ (∀ a ∈ all, WFName a) ∧ (∀ c ∈ ctors, WFName c) ∧
    0 ≤ nn ∧ IsBoolVal isRec ∧ (IsBoolVal isRefl ∨ WFIndFlags isRefl)

def WFCtorClaim (v : Val) : Prop :=
  ∃ name ty induct : Val, ∃ us : List Val, ∃ cidx np nf : Int,
    v = Val.con "CtorClaim" [name, encodeList us, ty, induct, Val.int cidx,
      Val.int np, Val.int nf] ∧
    WFName name ∧ (∀ u ∈ us, WFName u) ∧ WFExpr ty ∧ WFName induct ∧
    0 ≤ cidx ∧ 0 ≤ np ∧ 0 ≤ nf

def WFRecClaim (v : Val) : Prop :=
  ∃ name ty k : Val, ∃ us all rules : List Val, ∃ np ni nm nmin : Int,
    v = Val.con "RecClaim" [name, encodeList us, ty, encodeList all,
      Val.int np, Val.int ni, Val.int nm, Val.int nmin, encodeList rules, k] ∧
    WFName name ∧ (∀ u ∈ us, WFName u) ∧ WFExpr ty ∧ (∀ a ∈ all, WFName a) ∧
    0 ≤ np ∧ 0 ≤ ni ∧ 0 ≤ nm ∧ 0 ≤ nmin ∧ (∀ r ∈ rules, WFRuleClaim r) ∧ IsBoolVal k

def WFIndCtor (v : Val) : Prop :=
  ∃ name ty : Val, v = Val.con "IndCtor" [name, ty] ∧ WFName name ∧ WFExpr ty

def WFIndType (v : Val) : Prop :=
  ∃ name ty : Val, ∃ ctors : List Val,
    v = Val.con "IndType" [name, ty, encodeList ctors] ∧
    WFName name ∧ WFExpr ty ∧ (∀ c ∈ ctors, WFIndCtor c)

/-- ENC-4 well-formed kernel declaration (kernel/encoding.md §6). -/
inductive WFDecl : Val → Prop where
  | plain (k name ty oval hint : Val) (us : List Val) :
      WFDeclKind k → WFName name → (∀ u ∈ us, WFName u) → WFExpr ty →
      (oval = Val.con "None" [] ∨ ∃ e, oval = Val.con "Some" [e] ∧ WFExpr e) →
      WFHint hint →
      WFDecl (Val.con "Declaration" [k, name, encodeList us, ty, oval, hint])
  | quot (name ty q : Val) (us : List Val) :
      WFName name → (∀ u ∈ us, WFName u) → WFExpr ty → WFQuotKind q →
      WFDecl (Val.con "QuotDecl" [name, encodeList us, ty, q])
  | inductive (us types tcs ccs rcs : List Val) (np : Int) :
      (∀ u ∈ us, WFName u) → 0 ≤ np →
      (∀ t ∈ types, WFIndType t) →
      (∀ tc ∈ tcs, WFTypeClaim tc) →
      (∀ cc ∈ ccs, WFCtorClaim cc) →
      (∀ rc ∈ rcs, WFRecClaim rc) →
      WFDecl (Val.con "InductiveDecl" [encodeList us, Val.int np, encodeList types,
        Val.con "Claims" [encodeList tcs, encodeList ccs, encodeList rcs]])

/-- Well-formed InputItem (kernel/encoding.md §9, M-4..M-7). -/
inductive WFInputItem : Val → Prop where
  | check (name decl : Val) (names : List Val) :
      WFName name → (∀ n ∈ names, WFName n) → WFDecl decl →
      WFInputItem (Val.con "Check" [name, encodeList names, decl])
  | pending (names : List Val) (uns : Val) :
      (∀ n ∈ names, WFName n) → IsBoolVal uns →
      WFInputItem (Val.con "Pending" [encodeList names, uns])

/-- RD-13 predicate: every nested JSON object has pairwise distinct keys. -/
inductive JsonKeysOk : Val → Prop where
  | obj (kvs : List (Val × Val)) :
      (kvs.map Prod.fst).Nodup →
      (∀ kv ∈ kvs, JsonKeysOk kv.2) →
      JsonKeysOk (Val.con "JObj" [encodeFields kvs])
  | arr (vs : List Val) :
      (∀ v ∈ vs, JsonKeysOk v) →
      JsonKeysOk (Val.con "JArr" [encodeList vs])
  | other (v : Val) :
      (∀ f, v ≠ Val.con "JObj" [f]) →
      (∀ a, v ≠ Val.con "JArr" [a]) →
      JsonKeysOk v

/-- RD-1 & RD-2 valid header specification (format 3.1.p or 3.2.p). -/
def ValidVersionStr (cs : List Int) : Prop :=
  ∃ a b c : List Int,
    cs = a ++ (46 :: b) ++ (46 :: c) ∧
    IsAsciiDigits a ∧ IsAsciiDigits b ∧ IsAsciiDigits c ∧
    digitsVal a = 3 ∧ (digitsVal b = 1 ∨ digitsVal b = 2)

/-- Contract for the AVL index table (proved in O-ENV-1) and external helpers
    (`nat-pow`, `rec-name`), parameterized over any program `p : Prog` extending
    `KCReadSlice` (`Lean4Lisp.Kernel.prog`). -/
structure ReadProg (p : Prog) where
  -- KCReadSlice functions (all verified by rfl for Lean4Lisp.Kernel.prog)
  l_not : lookupProg p "not" = some fn_not
  l_length : lookupProg p "length" = some fn_length
  l_member_p : lookupProg p "member?" = some fn_member_p
  l_distinct_p : lookupProg p "distinct?" = some fn_distinct_p
  l_append : lookupProg p "append" = some fn_append
  l_reverse_onto : lookupProg p "reverse-onto" = some fn_reverse_onto
  l_reverse : lookupProg p "reverse" = some fn_reverse
  l_adjoin : lookupProg p "adjoin" = some fn_adjoin
  l_position_from : lookupProg p "position-from" = some fn_position_from
  l_position : lookupProg p "position" = some fn_position
  l_nth : lookupProg p "nth" = some fn_nth
  l_take : lookupProg p "take" = some fn_take
  l_drop : lookupProg p "drop" = some fn_drop
  l_read_export : lookupProg p "read-export" = some fn_read_export
  l_read_header : lookupProg p "read-header" = some fn_read_header
  l_read_lines : lookupProg p "read-lines" = some fn_read_lines
  l_read_items : lookupProg p "read-items" = some fn_read_items
  l_rd_bad : lookupProg p "rd-bad" = some fn_rd_bad
  l_rd_json : lookupProg p "rd-json" = some fn_rd_json
  l_json_keys_ok_p : lookupProg p "json-keys-ok?" = some fn_json_keys_ok_p
  l_json_fields_ok_p : lookupProg p "json-fields-ok?" = some fn_json_fields_ok_p
  l_json_items_ok_p : lookupProg p "json-items-ok?" = some fn_json_items_ok_p
  l_field_keys : lookupProg p "field-keys" = some fn_field_keys
  l_rd_header : lookupProg p "rd-header" = some fn_rd_header
  l_rd_member : lookupProg p "rd-member" = some fn_rd_member
  l_rd_parse_version : lookupProg p "rd-parse-version" = some fn_rd_parse_version
  l_rd_version_ok_p : lookupProg p "rd-version-ok?" = some fn_rd_version_ok_p
  l_rd_fmt32_p : lookupProg p "rd-fmt32?" = some fn_rd_fmt32_p
  l_rd_hex_digit : lookupProg p "rd-hex-digit" = some fn_rd_hex_digit
  l_rd_hex_bytes : lookupProg p "rd-hex-bytes" = some fn_rd_hex_bytes
  l_rd_split_dot : lookupProg p "rd-split-dot" = some fn_rd_split_dot
  l_digits_p : lookupProg p "digits?" = some fn_digits_p
  l_all_digits_p : lookupProg p "all-digits?" = some fn_all_digits_p
  l_digits_value : lookupProg p "digits-value" = some fn_digits_value
  l_digits_small : lookupProg p "digits-small" = some fn_digits_small
  l_rd_record : lookupProg p "rd-record" = some fn_rd_record
  l_rd_add_item : lookupProg p "rd-add-item" = some fn_rd_add_item
  l_rd_has_p : lookupProg p "rd-has?" = some fn_rd_has_p
  l_rd_field : lookupProg p "rd-field" = some fn_rd_field
  l_rd_get : lookupProg p "rd-get" = some fn_rd_get
  l_rd_object : lookupProg p "rd-object" = some fn_rd_object
  l_all_members_p : lookupProg p "all-members?" = some fn_all_members_p
  l_rd_index_record : lookupProg p "rd-index-record" = some fn_rd_index_record
  l_rd_other_field : lookupProg p "rd-other-field" = some fn_rd_other_field
  l_rd_key : lookupProg p "rd-key" = some fn_rd_key
  l_rd_index : lookupProg p "rd-index" = some fn_rd_index
  l_rd_define : lookupProg p "rd-define" = some fn_rd_define
  l_rd_ref : lookupProg p "rd-ref" = some fn_rd_ref
  l_rd_name_ref : lookupProg p "rd-name-ref" = some fn_rd_name_ref
  l_rd_level_ref : lookupProg p "rd-level-ref" = some fn_rd_level_ref
  l_rd_expr_ref : lookupProg p "rd-expr-ref" = some fn_rd_expr_ref
  l_rd_nat : lookupProg p "rd-nat" = some fn_rd_nat
  l_rd_bool : lookupProg p "rd-bool" = some fn_rd_bool
  l_rd_string : lookupProg p "rd-string" = some fn_rd_string
  l_rd_array : lookupProg p "rd-array" = some fn_rd_array
  l_rd_names : lookupProg p "rd-names" = some fn_rd_names
  l_rd_name_refs : lookupProg p "rd-name-refs" = some fn_rd_name_refs
  l_rd_level_refs : lookupProg p "rd-level-refs" = some fn_rd_level_refs
  l_rd_enum : lookupProg p "rd-enum" = some fn_rd_enum
  l_rd_binder_info : lookupProg p "rd-binder-info" = some fn_rd_binder_info
  l_rd_nat_string : lookupProg p "rd-nat-string" = some fn_rd_nat_string
  l_rd_name_record : lookupProg p "rd-name-record" = some fn_rd_name_record
  l_rd_level_record : lookupProg p "rd-level-record" = some fn_rd_level_record
  l_rd_level_pair : lookupProg p "rd-level-pair" = some fn_rd_level_pair
  l_rd_expr_record : lookupProg p "rd-expr-record" = some fn_rd_expr_record
  l_rd_expr : lookupProg p "rd-expr" = some fn_rd_expr
  l_rd_binder : lookupProg p "rd-binder" = some fn_rd_binder
  l_rd_decl : lookupProg p "rd-decl" = some fn_rd_decl
  l_rd_plain : lookupProg p "rd-plain" = some fn_rd_plain
  l_rd_hints : lookupProg p "rd-hints" = some fn_rd_hints
  l_rd_safety : lookupProg p "rd-safety" = some fn_rd_safety
  l_rd_quot_kind : lookupProg p "rd-quot-kind" = some fn_rd_quot_kind
  l_rd_inductive : lookupProg p "rd-inductive" = some fn_rd_inductive
  l_rd_type_records : lookupProg p "rd-type-records" = some fn_rd_type_records
  l_rd_ctor_records : lookupProg p "rd-ctor-records" = some fn_rd_ctor_records
  l_rd_rec_records : lookupProg p "rd-rec-records" = some fn_rd_rec_records
  l_rd_rules : lookupProg p "rd-rules" = some fn_rd_rules
  l_rd_any_unsafe_p : lookupProg p "rd-any-unsafe?" = some fn_rd_any_unsafe_p
  l_rd_claims : lookupProg p "rd-claims" = some fn_rd_claims
  l_rd_pending_names : lookupProg p "rd-pending-names" = some fn_rd_pending_names
  l_rd_type_names_lists : lookupProg p "rd-type-names-lists" = some fn_rd_type_names_lists
  l_rd_claim_names : lookupProg p "rd-claim-names" = some fn_rd_claim_names
  l_rd_dedup : lookupProg p "rd-dedup" = some fn_rd_dedup
  l_rd_dedup_onto : lookupProg p "rd-dedup-onto" = some fn_rd_dedup_onto
  l_rd_inductive_item : lookupProg p "rd-inductive-item" = some fn_rd_inductive_item
  l_rd_ind_types : lookupProg p "rd-ind-types" = some fn_rd_ind_types
  l_rd_ind_ctors : lookupProg p "rd-ind-ctors" = some fn_rd_ind_ctors
  l_rd_ind_names : lookupProg p "rd-ind-names" = some fn_rd_ind_names
  l_rd_input_names : lookupProg p "rd-input-names" = some fn_rd_input_names
  l_rd_ctor_input_names : lookupProg p "rd-ctor-input-names" = some fn_rd_ctor_input_names
  l_rd_type_claim_names : lookupProg p "rd-type-claim-names" = some fn_rd_type_claim_names
  l_rd_claim_list_names : lookupProg p "rd-claim-list-names" = some fn_rd_claim_list_names
  -- O-ENV-1 AVL index table contract (proved in O_ENV_1.lean)
  TableOk : Val → Prop
  tableMap : Val → Int → Option Val
  leaf_ok : TableOk (Val.con "Leaf" [])
  leaf_map : ∀ i, tableMap (Val.con "Leaf" []) i = none
  l_tree_lookup : lookupProg p "tree-lookup" = some fn_tree_lookup
  l_tree_insert : lookupProg p "tree-insert" = some fn_tree_insert
  tree_lookup_sound : ∀ t i r, TableOk t → 0 ≤ i →
    Eval p [("t", t), ("name", Val.con "Num" [Val.con "Anon" [], Val.int i])] fn_tree_lookup.body (Result.val r) →
    r = encodeOption (tableMap t i)
  tree_insert_sound : ∀ t i v t', TableOk t → 0 ≤ i → tableMap t i = none →
    Eval p [("t", t), ("name", Val.con "Num" [Val.con "Anon" [], Val.int i]), ("c", v)] fn_tree_insert.body (Result.val t') →
    TableOk t' ∧ tableMap t' i = some v ∧ (∀ j, j ≠ i → tableMap t' j = tableMap t j)
  -- External helpers from literal.kc and inductive.kc
  nat_pow_sound : ∀ env e1 e2 k r, 0 ≤ k →
    Eval p env e1 (Result.val (Val.int 10)) →
    Eval p env e2 (Result.val (Val.int k)) →
    Eval p env (Expr.global "nat-pow" [e1, e2]) (Result.val r) →
    r = Val.int ((10 : Int) ^ k.toNat)
  rec_name_sound : ∀ env e n r, WFName n →
    Eval p env e (Result.val n) →
    Eval p env (Expr.global "rec-name" [e]) (Result.val r) →
    r = Val.con "Str" [n, encodeStr "rec"]

/-! ### 4. `rd-bad` abort helpers -/

private theorem eval_rd_bad_abort {p : Prog} {env : Env} {e1 e2 : Expr} {r : Result}
    (hl : lookupProg p "rd-bad" = some fn_rd_bad)
    (h : Eval p env (Expr.global "rd-bad" [e1, e2]) r) :
    ∃ pv, r = Result.abort (Val.con "Malformed" []) pv := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hl] at hlook; injection hlook with hd; subst hd
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, _, _⟩
  rcases eval_abort_inv hbody with ⟨tv, pv, htv, _, rfl⟩
  rcases eval_con_inv htv with ⟨tvs, htvs, htveq⟩
  rw [evalList_nil_inv htvs] at htveq; injection htveq with htveq'; subst htveq'
  exact ⟨pv, rfl⟩

private theorem eval_rd_bad_val_false {p : Prog} {env : Env} {e1 e2 : Expr} {w : Val}
    (hl : lookupProg p "rd-bad" = some fn_rd_bad)
    (h : Eval p env (Expr.global "rd-bad" [e1, e2]) (Result.val w)) : False := by
  rcases eval_rd_bad_abort hl h with ⟨_, hab⟩
  cases hab

/-! ### 5. List & arithmetic helper inversions -/

private theorem eval_not_inv {p : Prog} {b w : Val}
    (h : Eval p [("b", b)] fn_not.body (Result.val w)) :
    (b = Val.con "True" [] ∧ w = Val.con "False" []) ∨
    (b = Val.con "False" [] ∧ w = Val.con "True" []) := by
  rcases eval_matchE_inv h with ⟨vb, hvb, hm⟩
  cases eval_var_eq hvb rfl
  cases hm with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rw [vargs_nil_of_len0 hlen] at heq; subst heq
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hw; exact Or.inl ⟨rfl, hw⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr with hw; exact Or.inr ⟨rfl, hw⟩
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem sizeOf_cons_tail (h t : Val) :
    sizeOf t < sizeOf (Val.con "Cons" [h, t]) := by
  simp only [Val.con.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

private theorem nat_strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  suffices ∀ k n, n < k → P n from fun n => this (n + 1) n (Nat.lt_succ_self n)
  intro k
  induction k with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro n hn
    exact step n fun m hm => ih m (Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ hn))

private theorem eval_length_inv {p : Prog}
    (hl : lookupProg p "length" = some fn_length) :
    ∀ (v w : Val), Eval p [("xs", v)] fn_length.body (Result.val w) →
      ∃ xs : List Val, v = encodeList xs ∧ w = Val.int xs.length := by
  suffices ∀ n v, sizeOf v = n → ∀ w, Eval p [("xs", v)] fn_length.body (Result.val w) →
      ∃ xs : List Val, v = encodeList xs ∧ w = Val.int xs.length from
    fun v w h => this (sizeOf v) v rfl w h
  refine nat_strong_ind fun n ih v hn w h => ?_
  rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
  cases eval_var_eq hvx rfl
  cases hm with
  | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
    rw [vargs_nil_of_len0 hlen] at heq; subst heq
    have hi := eval_int_inv hb; injection hi with hw
    exact ⟨[], rfl, hw⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_2_of_len2 hlen with ⟨vh, vt, rfl⟩; subst heq
      rcases eval_prim_inv hb with ⟨pvs, hpvs, hprim⟩
      rcases evalList_2_inv hpvs with ⟨v1, v2, rfl, h1, h2⟩
      have h1' := eval_int_inv h1; injection h1' with h1''; subst h1''
      rcases eval_global_inv h2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hl] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨gt, rfl, hgt⟩
      cases eval_var_eq hgt rfl
      have hlt : sizeOf vt < n := hn ▸ sizeOf_cons_tail vh vt
      rcases ih (sizeOf vt) hlt vt rfl v2 hgbody with ⟨rest, rfl, rfl⟩
      simp only [evalPrim] at hprim; injection hprim with hw
      refine ⟨vh :: rest, rfl, ?_⟩
      rw [← hw]; congr 1; simp [List.length_cons]; omega
    | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_member_inv {p : Prog}
    (hl : lookupProg p "member?" = some fn_member_p)
    (x : Val) : ∀ (ys : List Val) (w : Val),
    Eval p [("x", x), ("xs", encodeList ys)] fn_member_p.body (Result.val w) →
    ∃ b : Bool, w = boolVal b ∧ (b = true → x ∈ ys) ∧ (b = false → x ∉ ys)
  | [], w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hw
    exact ⟨false, hw, by simp, by simp⟩
  | y :: rest, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit (vargs := [y, encodeList rest]) rfl hm2
    rcases eval_matchE_inv hb with ⟨veq, hveq, hmeq⟩
    rcases eval_equal_inv hveq with ⟨v1, v2, b, h1, h2, hveq_eq, ht, hf⟩
    cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl
    subst hveq_eq
    cases b with
    | true =>
      have hbt := matchClause_con_hit rfl hmeq
      rcases eval_con_inv hbt with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr with hw
      exact ⟨true, hw, fun _ => by simp [ht rfl], by simp⟩
    | false =>
      have hmf := matchClause_con_miss (by decide) hmeq
      have hbf := matchClause_con_hit rfl hmf
      rcases eval_global_inv hbf with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hl] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨gx, gt, rfl, hgx, hgt⟩
      cases eval_var_eq hgx rfl; cases eval_var_eq hgt rfl
      rcases eval_member_inv hl x rest w hgbody with ⟨b', hw, hbt', hbf'⟩
      refine ⟨b', hw, ?_, ?_⟩
      · intro hb'; exact List.mem_cons_of_mem y (hbt' hb')
      · intro hb' hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact hf rfl rfl
        · exact hbf' hb' hrest

private theorem eval_distinct_true_inv {p : Prog}
    (hl_d : lookupProg p "distinct?" = some fn_distinct_p)
    (hl_m : lookupProg p "member?" = some fn_member_p)
    (hl_n : lookupProg p "not" = some fn_not) :
    ∀ (xs : List Val),
    Eval p [("xs", encodeList xs)] fn_distinct_p.body (Result.val (Val.con "True" [])) →
    xs.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit (vargs := [x, encodeList rest]) rfl hm2
    rcases eval_matchE_inv hb with ⟨vn, hvn, hmn⟩
    rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
    rw [hl_n] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalList_1_inv hnvs with ⟨vm, rfl, hvm⟩
    rcases eval_global_inv hvm with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
    rw [hl_m] at hmlook; injection hmlook with hmd; subst hmd
    rcases evalList_2_inv hmvs with ⟨mx, mr, rfl, hmx, hmr⟩
    cases eval_var_eq hmx rfl; cases eval_var_eq hmr rfl
    rcases eval_member_inv hl_m x rest vm hmbody with ⟨bm, rfl, _, hbf⟩
    rcases eval_not_inv hnbody with ⟨hbt, rfl⟩ | ⟨hbf2, rfl⟩
    · have hmn2 := matchClause_con_miss (by decide) hmn
      have hbf_res := matchClause_con_hit rfl hmn2
      rcases eval_con_inv hbf_res with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; simp at hr
    · have hbm_f : bm = false := by cases bm <;> simp [boolVal] at hbf2 ⊢
      have hx_not_in : x ∉ rest := hbf hbm_f
      have hbt_res := matchClause_con_hit rfl hmn
      rcases eval_global_inv hbt_res with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hl_d] at hdlook; injection hdlook with hdd; subst hdd
      rcases evalList_1_inv hdvs with ⟨dr, rfl, hdr⟩
      cases eval_var_eq hdr rfl
      exact List.nodup_cons.mpr ⟨hx_not_in, eval_distinct_true_inv hl_d hl_m hl_n rest hdbody⟩

private theorem eval_all_members_true_inv {p : Prog}
    (hl_am : lookupProg p "all-members?" = some fn_all_members_p)
    (hl_m : lookupProg p "member?" = some fn_member_p) :
    ∀ (xs ys : List Val),
    Eval p [("xs", encodeList xs), ("ys", encodeList ys)] fn_all_members_p.body (Result.val (Val.con "True" [])) →
    ∀ x ∈ xs, x ∈ ys
  | [], _, _, _, hx => by simp at hx
  | x :: rest, ys, h, z, hz => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit (vargs := [x, encodeList rest]) rfl hm2
    rcases eval_and_true_inv hb with ⟨hm1, ham⟩
    rcases eval_global_inv hm1 with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
    rw [hl_m] at hmlook; injection hmlook with hmd; subst hmd
    rcases evalList_2_inv hmvs with ⟨mx, my, rfl, hmx, hmy⟩
    cases eval_var_eq hmx rfl; cases eval_var_eq hmy rfl
    rcases eval_member_inv hl_m x ys (Val.con "True" []) hmbody with ⟨bm, hbm, hbt, _⟩
    have hbm_t : bm = true := by cases bm <;> simp [boolVal] at hbm ⊢
    rcases List.mem_cons.mp hz with rfl | hrest
    · exact hbt hbm_t
    · rcases eval_global_inv ham with ⟨avs, ad, havs, halook, _, habody⟩
      rw [hl_am] at halook; injection halook with had; subst had
      rcases evalList_2_inv havs with ⟨ar, ay, rfl, har, hay⟩
      cases eval_var_eq har rfl; cases eval_var_eq hay rfl
      exact eval_all_members_true_inv hl_am hl_m rest ys habody z hrest

private theorem eval_append_inv {p : Prog}
    (hl : lookupProg p "append" = some fn_append) :
    ∀ (xs ys : List Val) (w : Val),
    Eval p [("xs", encodeList xs), ("ys", encodeList ys)] fn_append.body (Result.val w) →
    w = encodeList (xs ++ ys)
  | [], ys, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hb := matchClause_con_hit rfl hm
    cases eval_var_eq hb rfl; rfl
  | x :: rest, ys, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit (vargs := [x, encodeList rest]) rfl hm2
    rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hl] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨gr, gy, rfl, hgr, hgy⟩
    cases eval_var_eq hgr rfl; cases eval_var_eq hgy rfl
    rw [eval_append_inv hl rest ys c2 hgbody] at hceq
    injection hceq with hw

private theorem eval_reverse_onto_inv {p : Prog}
    (hl : lookupProg p "reverse-onto" = some fn_reverse_onto) :
    ∀ (xs acc : List Val) (w : Val),
    Eval p [("xs", encodeList xs), ("acc", encodeList acc)] fn_reverse_onto.body (Result.val w) →
    w = encodeList (xs.reverse ++ acc)
  | [], acc, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hb := matchClause_con_hit rfl hm
    cases eval_var_eq hb rfl; simp
  | x :: rest, acc, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit (vargs := [x, encodeList rest]) rfl hm2
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hl] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨gr, gacc, rfl, hgr, hgacc⟩
    cases eval_var_eq hgr rfl
    rcases eval_con_inv hgacc with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
    injection hceq with hceq'; subst hceq'
    have ih := eval_reverse_onto_inv hl rest (x :: acc) w hgbody
    rw [ih]; simp [List.reverse_cons, List.append_assoc]

private theorem eval_reverse_inv {p : Prog}
    (hl_ro : lookupProg p "reverse-onto" = some fn_reverse_onto)
    (xs : List Val) (w : Val)
    (h : Eval p [("xs", encodeList xs)] fn_reverse.body (Result.val w)) :
    w = encodeList xs.reverse := by
  rcases eval_global_inv h with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hl_ro] at hglook; injection hglook with hgd; subst hgd
  rcases evalList_2_inv hgvs with ⟨gx, gnil, rfl, hgx, hgnil⟩
  cases eval_var_eq hgx rfl
  rcases eval_con_inv hgnil with ⟨nvs, hnvs, hneq⟩
  rw [evalList_nil_inv hnvs] at hneq; injection hneq with hneq'; subst hneq'
  have ih := eval_reverse_onto_inv hl_ro xs [] w hgbody
  rw [ih]; simp

private theorem eval_adjoin_inv {p : Prog}
    (hl_m : lookupProg p "member?" = some fn_member_p)
    (x : Val) (xs : List Val) (w : Val)
    (h : Eval p [("x", x), ("xs", encodeList xs)] fn_adjoin.body (Result.val w)) :
    ∃ ys : List Val, w = encodeList ys ∧ ∀ y ∈ ys, y = x ∨ y ∈ xs := by
  rcases eval_matchE_inv h with ⟨vm, hvm, hm⟩
  rcases eval_global_inv hvm with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
  rw [hl_m] at hmlook; injection hmlook with hmd; subst hmd
  rcases evalList_2_inv hmvs with ⟨mx, mxs, rfl, hmx, hmxs⟩
  cases eval_var_eq hmx rfl; cases eval_var_eq hmxs rfl
  rcases eval_member_inv hl_m x xs vm hmbody with ⟨bm, rfl, _, _⟩
  cases bm with
  | true =>
    have hb := matchClause_con_hit rfl hm
    cases eval_var_eq hb rfl
    exact ⟨xs, rfl, fun y hy => Or.inr hy⟩
  | false =>
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit rfl hm2
    rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
    injection hceq with hw; subst hw
    exact ⟨x :: xs, rfl, fun y hy => by rcases List.mem_cons.mp hy with rfl | hr; exact Or.inl rfl; exact Or.inr hr⟩

private theorem eval_rd_dedup_onto_inv {p : Prog}
    (hl_do : lookupProg p "rd-dedup-onto" = some fn_rd_dedup_onto)
    (hl_adj : lookupProg p "adjoin" = some fn_adjoin)
    (hl_m : lookupProg p "member?" = some fn_member_p) :
    ∀ (xs seen : List Val) (w : Val),
    Eval p [("xs", encodeList xs), ("seen", encodeList seen)] fn_rd_dedup_onto.body (Result.val w) →
    ∃ ys : List Val, w = encodeList ys ∧ ∀ y ∈ ys, y ∈ xs ∨ y ∈ seen
  | [], seen, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hb := matchClause_con_hit rfl hm
    cases eval_var_eq hb rfl
    exact ⟨seen, rfl, fun y hy => Or.inr hy⟩
  | x :: rest, seen, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit (vargs := [x, encodeList rest]) rfl hm2
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hl_do] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨gr, gseen, rfl, hgr, hgseen⟩
    cases eval_var_eq hgr rfl
    rcases eval_global_inv hgseen with ⟨avs, ad, havs, halook, _, habody⟩
    rw [hl_adj] at halook; injection halook with had; subst had
    rcases evalList_2_inv havs with ⟨ax, as, rfl, hax, has⟩
    cases eval_var_eq hax rfl; cases eval_var_eq has rfl
    rcases eval_adjoin_inv hl_m x seen gseen habody with ⟨seen', rfl, hseen'⟩
    rcases eval_rd_dedup_onto_inv hl_do hl_adj hl_m rest seen' w hgbody with ⟨ys, rfl, hys⟩
    refine ⟨ys, rfl, fun y hy => ?_⟩
    rcases hys y hy with hr | hs'
    · exact Or.inl (List.mem_cons_of_mem x hr)
    · rcases hseen' y hs' with rfl | hs
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr hs

private theorem eval_rd_dedup_inv {p : Prog}
    (hl_rev : lookupProg p "reverse" = some fn_reverse)
    (hl_ro : lookupProg p "reverse-onto" = some fn_reverse_onto)
    (hl_do : lookupProg p "rd-dedup-onto" = some fn_rd_dedup_onto)
    (hl_adj : lookupProg p "adjoin" = some fn_adjoin)
    (hl_m : lookupProg p "member?" = some fn_member_p)
    (xs : List Val) (w : Val)
    (h : Eval p [("xs", encodeList xs)] fn_rd_dedup.body (Result.val w)) :
    ∃ ys : List Val, w = encodeList ys ∧ ∀ y ∈ ys, y ∈ xs := by
  rcases eval_global_inv h with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hl_rev] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_1_inv hrvs with ⟨vdo, rfl, hvdo⟩
  rcases eval_global_inv hvdo with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hl_do] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_2_inv hdvs with ⟨dx, dnil, rfl, hdx, hdnil⟩
  cases eval_var_eq hdx rfl
  rcases eval_con_inv hdnil with ⟨nvs, hnvs, hneq⟩
  rw [evalList_nil_inv hnvs] at hneq; injection hneq with hneq'; subst hneq'
  rcases eval_rd_dedup_onto_inv hl_do hl_adj hl_m xs [] vdo hdbody with ⟨ys, rfl, hys⟩
  have hrev := eval_reverse_inv hl_ro ys w hrbody
  refine ⟨ys.reverse, hrev, fun y hy => ?_⟩
  have hy' : y ∈ ys := List.mem_reverse.mp hy
  rcases hys y hy' with hx | hnil
  · exact hx
  · simp at hnil

private theorem eval_position_from_inv {p : Prog}
    (hl : lookupProg p "position-from" = some fn_position_from)
    (x : Val) : ∀ (ys : List Val) (i : Int) (w : Val),
    Eval p [("x", x), ("xs", encodeList ys), ("i", Val.int i)] fn_position_from.body (Result.val w) →
    (w = Val.con "None" [] ∧ x ∉ ys) ∨
    (∃ k : Nat, k < ys.length ∧ ys[k]? = some x ∧ w = Val.con "Some" [Val.int (i + k)])
  | [], _, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hw
    exact Or.inl ⟨hw, by simp⟩
  | y :: rest, i, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit (vargs := [y, encodeList rest]) rfl hm2
    rcases eval_matchE_inv hb with ⟨veq, hveq, hmeq⟩
    rcases eval_equal_inv hveq with ⟨v1, v2, b, h1, h2, hveq_eq, ht, hf⟩
    cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl
    subst hveq_eq
    cases b with
    | true =>
      have hbt := matchClause_con_hit rfl hmeq
      rcases eval_con_inv hbt with ⟨vs, hvs, hr⟩
      rcases evalList_1_inv hvs with ⟨vi, rfl, hvi⟩
      cases eval_var_eq hvi rfl
      injection hr with hw
      refine Or.inr ⟨0, by simp, ?_, ?_⟩
      · simp [ht rfl]
      · rw [hw]; simp
    | false =>
      have hmf := matchClause_con_miss (by decide) hmeq
      have hbf := matchClause_con_hit rfl hmf
      rcases eval_global_inv hbf with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hl] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_3_inv hgvs with ⟨gx, gr, gi, rfl, hgx, hgr, hgi⟩
      cases eval_var_eq hgx rfl; cases eval_var_eq hgr rfl
      rcases eval_prim_inv hgi with ⟨pvs, hpvs, hprim⟩
      rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
      cases eval_var_eq hp1 rfl
      have hp2' := eval_int_inv hp2; injection hp2' with hp2''; subst hp2''
      simp only [evalPrim] at hprim; injection hprim with hgi_eq; subst hgi_eq
      rcases eval_position_from_inv hl x rest (i + 1) w hgbody with ⟨hw, hnot⟩ | ⟨k, hk, hget, hw⟩
      · refine Or.inl ⟨hw, fun hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact hf rfl rfl
        · exact hnot hr
      · refine Or.inr ⟨k + 1, by simp; omega, by simp [hget], ?_⟩
        rw [hw]; congr 2; congr 1; omega

private theorem eval_nth_inv {p : Prog}
    (hl : lookupProg p "nth" = some fn_nth) :
    ∀ (xs : List Val) (k : Nat) (w : Val),
    Eval p [("xs", encodeList xs), ("i", Val.int k)] fn_nth.body (Result.val w) →
    xs[k]? = some w
  | [], _, _, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    exact absurd (matchClause_con_miss (by decide) hm) matchClause_nil_false
  | x :: rest, k, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hb := matchClause_con_hit (vargs := [x, encodeList rest]) rfl hm
    rcases eval_matchE_inv hb with ⟨veq, hveq, hmeq⟩
    rcases eval_prim_inv hveq with ⟨pvs, hpvs, hprim⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    cases eval_var_eq hp1 rfl
    have hp2' := eval_int_inv hp2; injection hp2' with hp2''; subst hp2''
    simp only [evalPrim] at hprim; injection hprim with hveq_eq; subst hveq_eq
    cases k with
    | zero =>
      simp only [Int.ofNat_zero, beq_self_eq_true, boolVal] at hmeq
      have hbt := matchClause_con_hit rfl hmeq
      cases eval_var_eq hbt rfl; rfl
    | succ k' =>
      have hne : (((k' + 1 : Nat) : Int) == (0 : Int)) = false := by
        rw [beq_eq_false_iff_ne]; omega
      rw [hne] at hmeq
      have hmf := matchClause_con_miss (by decide) hmeq
      have hbf := matchClause_con_hit rfl hmf
      rcases eval_global_inv hbf with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hl] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨gr, gi, rfl, hgr, hgi⟩
      cases eval_var_eq hgr rfl
      rcases eval_prim_inv hgi with ⟨svs, hsvs, hsprim⟩
      rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
      cases eval_var_eq hs1 rfl
      have hs2' := eval_int_inv hs2; injection hs2' with hs2''; subst hs2''
      simp only [evalPrim] at hsprim; injection hsprim with hgi_eq
      have hsub : (((k' + 1 : Nat) : Int) - 1) = (k' : Int) := by omega
      rw [hsub] at hgi_eq; subst hgi_eq
      exact eval_nth_inv hl rest k' w hgbody

private theorem eval_take_inv {p : Prog}
    (hl : lookupProg p "take" = some fn_take) :
    ∀ (k : Nat) (xs : List Int) (w : Val),
    Eval p [("n", Val.int k), ("xs", encodeIntList xs)] fn_take.body (Result.val w) →
    w = encodeIntList (xs.take k)
  | 0, xs, w, h => by
    rcases eval_matchE_inv h with ⟨veq, hveq, hmeq⟩
    rcases eval_prim_inv hveq with ⟨pvs, hpvs, hprim⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    cases eval_var_eq hp1 rfl
    have hp2' := eval_int_inv hp2; injection hp2' with hp2''; subst hp2''
    simp only [evalPrim, Int.ofNat_zero, beq_self_eq_true, boolVal] at hprim
    injection hprim with hveq_eq; subst hveq_eq
    have hb := matchClause_con_hit rfl hmeq
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hw
  | k + 1, xs, w, h => by
    rcases eval_matchE_inv h with ⟨veq, hveq, hmeq⟩
    rcases eval_prim_inv hveq with ⟨pvs, hpvs, hprim⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    cases eval_var_eq hp1 rfl
    have hp2' := eval_int_inv hp2; injection hp2' with hp2''; subst hp2''
    have hne : (((k + 1 : Nat) : Int) == (0 : Int)) = false := by
      rw [beq_eq_false_iff_ne]; omega
    simp only [evalPrim, hne, boolVal] at hprim
    injection hprim with hveq_eq; subst hveq_eq
    have hmf := matchClause_con_miss (by decide) hmeq
    have hbf := matchClause_con_hit rfl hmf
    rcases eval_matchE_inv hbf with ⟨vx, hvx, hmx⟩
    cases eval_var_eq hvx rfl
    cases xs with
    | nil =>
      have hbn := matchClause_con_hit rfl hmx
      rcases eval_con_inv hbn with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr with hw
    | cons c rest =>
      have hmx2 := matchClause_con_miss (by decide) hmx
      have hbc := matchClause_con_hit (vargs := [Val.int c, encodeIntList rest]) rfl hmx2
      rcases eval_con_inv hbc with ⟨cvs, hcvs, hceq⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      cases eval_var_eq hc1 rfl
      rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hl] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨gn, gr, rfl, hgn, hgr⟩
      cases eval_var_eq hgr rfl
      rcases eval_prim_inv hgn with ⟨svs, hsvs, hsprim⟩
      rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
      cases eval_var_eq hs1 rfl
      have hs2' := eval_int_inv hs2; injection hs2' with hs2''; subst hs2''
      simp only [evalPrim] at hsprim; injection hsprim with hgn_eq
      have hsub : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
      rw [hsub] at hgn_eq; subst hgn_eq
      rw [eval_take_inv hl k rest c2 hgbody] at hceq
      injection hceq with hw

private theorem eval_drop_inv {p : Prog}
    (hl : lookupProg p "drop" = some fn_drop) :
    ∀ (k : Nat) (xs : List Int) (w : Val),
    Eval p [("n", Val.int k), ("xs", encodeIntList xs)] fn_drop.body (Result.val w) →
    w = encodeIntList (xs.drop k)
  | 0, xs, w, h => by
    rcases eval_matchE_inv h with ⟨veq, hveq, hmeq⟩
    rcases eval_prim_inv hveq with ⟨pvs, hpvs, hprim⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    cases eval_var_eq hp1 rfl
    have hp2' := eval_int_inv hp2; injection hp2' with hp2''; subst hp2''
    simp only [evalPrim, Int.ofNat_zero, beq_self_eq_true, boolVal] at hprim
    injection hprim with hveq_eq; subst hveq_eq
    have hb := matchClause_con_hit rfl hmeq
    cases eval_var_eq hb rfl; simp
  | k + 1, xs, w, h => by
    rcases eval_matchE_inv h with ⟨veq, hveq, hmeq⟩
    rcases eval_prim_inv hveq with ⟨pvs, hpvs, hprim⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    cases eval_var_eq hp1 rfl
    have hp2' := eval_int_inv hp2; injection hp2' with hp2''; subst hp2''
    have hne : (((k + 1 : Nat) : Int) == (0 : Int)) = false := by
      rw [beq_eq_false_iff_ne]; omega
    simp only [evalPrim, hne, boolVal] at hprim
    injection hprim with hveq_eq; subst hveq_eq
    have hmf := matchClause_con_miss (by decide) hmeq
    have hbf := matchClause_con_hit rfl hmf
    rcases eval_matchE_inv hbf with ⟨vx, hvx, hmx⟩
    cases eval_var_eq hvx rfl
    cases xs with
    | nil =>
      have hbn := matchClause_con_hit rfl hmx
      rcases eval_con_inv hbn with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr with hw
    | cons c rest =>
      have hmx2 := matchClause_con_miss (by decide) hmx
      have hbc := matchClause_con_hit (vargs := [Val.int c, encodeIntList rest]) rfl hmx2
      rcases eval_global_inv hbc with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hl] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨gn, gr, rfl, hgn, hgr⟩
      cases eval_var_eq hgr rfl
      rcases eval_prim_inv hgn with ⟨svs, hsvs, hsprim⟩
      rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
      cases eval_var_eq hs1 rfl
      have hs2' := eval_int_inv hs2; injection hs2' with hs2''; subst hs2''
      simp only [evalPrim] at hsprim; injection hsprim with hgn_eq
      have hsub : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
      rw [hsub] at hgn_eq; subst hgn_eq
      exact eval_drop_inv hl k rest w hgbody

private theorem eval_all_digits_true_inv {p : Prog}
    (hl : lookupProg p "all-digits?" = some fn_all_digits_p) :
    ∀ (v : Val), Eval p [("cs", v)] fn_all_digits_p.body (Result.val (Val.con "True" [])) →
    ∃ cs : List Int, v = encodeIntList cs ∧ ∀ c ∈ cs, 48 ≤ c ∧ c ≤ 57 := by
  suffices ∀ n v, sizeOf v = n →
      Eval p [("cs", v)] fn_all_digits_p.body (Result.val (Val.con "True" [])) →
      ∃ cs : List Int, v = encodeIntList cs ∧ ∀ c ∈ cs, 48 ≤ c ∧ c ≤ 57 from
    fun v h => this (sizeOf v) v rfl h
  refine nat_strong_ind fun n ih v hn h => by
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩
    cases eval_var_eq hvc rfl
    cases hm with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact ⟨[], rfl, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vc1, vrest, rfl⟩; subst heq
        rcases eval_and_true_inv hb with ⟨hdig, hrest⟩
        rcases eval_and_true_inv hdig with ⟨hlt1, hlt2⟩
        rcases eval_int_lt_true_inv hlt1 with ⟨a1, b1, ha1, hb1, h1⟩
        cases eval_int_eq ha1
        cases eval_var_eq hb1 rfl
        rcases eval_int_lt_true_inv hlt2 with ⟨a2, b2, ha2, hb2, h2⟩
        have ha2' := eval_var_eq ha2 rfl; injection ha2' with ha2''; subst ha2''
        cases eval_int_eq hb2
        rcases eval_global_inv hrest with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [hl] at hglook; injection hglook with hgd; subst hgd
        rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩
        cases eval_var_eq hgr rfl
        have hlt : sizeOf vrest < n := hn ▸ sizeOf_cons_tail (Val.int a2) vrest
        rcases ih (sizeOf vrest) hlt vrest rfl hgbody with ⟨cs, rfl, hcs⟩
        refine ⟨a2 :: cs, rfl, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · omega
        · exact hcs c hmem
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_digits_true_inv {p : Prog}
    (hl_ad : lookupProg p "all-digits?" = some fn_all_digits_p)
    (v : Val) (h : Eval p [("cs", v)] fn_digits_p.body (Result.val (Val.con "True" []))) :
    ∃ cs : List Int, v = encodeIntList cs ∧ IsAsciiDigits cs := by
  rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩
  cases eval_var_eq hvc rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; simp at hr
  | conMiss _ _ _ _ _ _ _ hmiss hm2 =>
    have hb := matchClause_default_inv hm2
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hl_ad] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_1_inv hgvs with ⟨gc, rfl, hgc⟩
    cases eval_var_eq hgc rfl
    rcases eval_all_digits_true_inv hl_ad v hgbody with ⟨cs, rfl, hcs⟩
    have hne : cs ≠ [] := by
      intro hnil; subst hnil
      exact hmiss [] rfl rfl
    exact ⟨cs, rfl, hne, hcs⟩

private theorem eval_digits_small_inv {p : Prog}
    (hl : lookupProg p "digits-small" = some fn_digits_small) :
    ∀ (cs : List Int) (acc : Int) (w : Val),
    Eval p [("cs", encodeIntList cs), ("acc", Val.int acc)] fn_digits_small.body (Result.val w) →
    w = Val.int (digitsValAcc cs acc)
  | [], acc, w, h => by
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩
    cases eval_var_eq hvc rfl
    have hb := matchClause_con_hit rfl hm
    cases eval_var_eq hb rfl; rfl
  | c :: rest, acc, w, h => by
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩
    cases eval_var_eq hvc rfl
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit (vargs := [Val.int c, encodeIntList rest]) rfl hm2
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hl] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨gr, gacc, rfl, hgr, hgacc⟩
    cases eval_var_eq hgr rfl
    rcases eval_prim_inv hgacc with ⟨pvs, hpvs, hprim⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    rcases eval_prim_inv hp1 with ⟨mvs, hmvs, hmprim⟩
    rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2'⟩
    have hm1' := eval_int_inv hm1; injection hm1' with hm1''; subst hm1''
    cases eval_var_eq hm2' rfl
    simp only [evalPrim] at hmprim; injection hmprim with hp1_eq; subst hp1_eq
    rcases eval_prim_inv hp2 with ⟨svs, hsvs, hsprim⟩
    rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
    cases eval_var_eq hs1 rfl
    have hs2' := eval_int_inv hs2; injection hs2' with hs2''; subst hs2''
    simp only [evalPrim] at hsprim; injection hsprim with hp2_eq; subst hp2_eq
    simp only [evalPrim] at hprim; injection hprim with hgacc_eq; subst hgacc_eq
    exact eval_digits_small_inv hl rest (10 * acc + (c - 48)) w hgbody

private theorem eval_digits_value_inv {p : Prog} (hp : ReadProg p) :
    ∀ (cs : List Int) (w : Val),
    Eval p [("cs", encodeIntList cs), ("k", Val.int cs.length)] fn_digits_value.body (Result.val w) →
    w = Val.int (digitsVal cs) := by
  suffices ∀ n (cs : List Int), cs.length = n → ∀ w,
      Eval p [("cs", encodeIntList cs), ("k", Val.int cs.length)] fn_digits_value.body (Result.val w) →
      w = Val.int (digitsVal cs) from
    fun cs w h => this cs.length cs rfl w h
  refine nat_strong_ind fun n ih cs hn w h => by
    rcases eval_matchE_inv h with ⟨vlt, hvlt, hmlt⟩
    rcases eval_int_lt_inv hvlt with ⟨a, b, ha, hb, hvlt_eq⟩
    have ha' := eval_var_eq ha rfl; injection ha' with ha''; subst ha''
    cases eval_int_eq hb
    subst hvlt_eq
    cases hd : decide ((cs.length : Int) < 10) with
    | true =>
      rw [hd] at hmlt
      have hbt := matchClause_con_hit rfl hmlt
      rcases eval_global_inv hbt with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_digits_small] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨gc, gz, rfl, hgc, hgz⟩
      cases eval_var_eq hgc rfl
      have hgz' := eval_int_inv hgz; injection hgz' with hgz''; subst hgz''
      exact eval_digits_small_inv hp.l_digits_small cs 0 w hgbody
    | false =>
      rw [hd] at hmlt
      have hge10 : 10 ≤ cs.length := by
        have := of_decide_eq_false hd; omega
      have hmf := matchClause_con_miss (by decide) hmlt
      have hbf := matchClause_con_hit rfl hmf
      rcases eval_letE_inv hbf with ⟨vh, hvh, hlet2⟩
      rcases eval_prim_inv hvh with ⟨dvs, hdvs, hdprim⟩
      rcases evalList_2_inv hdvs with ⟨d1, d2, rfl, hd1, hd2⟩
      cases eval_var_eq hd1 rfl
      have hd2' := eval_int_inv hd2; injection hd2' with hd2''; subst hd2''
      simp only [evalPrim] at hdprim; injection hdprim with hvh_eq; subst hvh_eq
      rcases eval_letE_inv hlet2 with ⟨vlo, hvlo, hadd⟩
      rcases eval_prim_inv hvlo with ⟨svs, hsvs, hsprim⟩
      rcases evalList_2_inv hsvs with ⟨s1, s2, rfl, hs1, hs2⟩
      cases eval_var_eq hs1 rfl; cases eval_var_eq hs2 rfl
      simp only [evalPrim] at hsprim; injection hsprim with hvlo_eq; subst hvlo_eq
      have hdiv_nat : Int.ediv (cs.length : Int) 2 = ((cs.length / 2 : Nat) : Int) := rfl
      have hlo_nat : ((cs.length : Int) - Int.ediv (cs.length : Int) 2) = ((cs.length - cs.length / 2 : Nat) : Int) := by
        rw [hdiv_nat]; omega
      have hlen_take : (cs.take (cs.length / 2)).length = cs.length / 2 := by
        rw [List.length_take]; omega
      have hlen_drop : (cs.drop (cs.length / 2)).length = cs.length - cs.length / 2 := by
        rw [List.length_drop]
      have hlt_take : (cs.take (cs.length / 2)).length < n := by rw [hlen_take, ← hn]; omega
      have hlt_drop : (cs.drop (cs.length / 2)).length < n := by rw [hlen_drop, ← hn]; omega
      rcases eval_prim_inv hadd with ⟨avs, havs, haprim⟩
      rcases evalList_2_inv havs with ⟨a1, a2, rfl, ha1, ha2⟩
      rcases eval_prim_inv ha1 with ⟨mvs, hmvs, hmprim⟩
      rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2⟩
      rcases eval_global_inv hm1 with ⟨dv1vs, dv1d, hdv1vs, hdv1look, _, hdv1body⟩
      rw [hp.l_digits_value] at hdv1look; injection hdv1look with hdv1d'; subst hdv1d'
      rcases evalList_2_inv hdv1vs with ⟨tkv, tkh, rfl, htkv, htkh⟩
      cases eval_var_eq htkh rfl
      rcases eval_global_inv htkv with ⟨tvs, td, htvs, htlook, _, htbody⟩
      rw [hp.l_take] at htlook; injection htlook with htd; subst htd
      rcases evalList_2_inv htvs with ⟨tn, tcs, rfl, htn, htcs⟩
      cases eval_var_eq htn rfl; cases eval_var_eq htcs rfl
      rw [hdiv_nat] at htbody hdv1body
      have htk_eq := eval_take_inv hp.l_take (cs.length / 2) cs tkv htbody
      subst htk_eq
      have hdv1body' : Eval p [("cs", encodeIntList (cs.take (cs.length / 2))),
          ("k", Val.int (cs.take (cs.length / 2)).length)] fn_digits_value.body (Result.val m1) := by
        rw [hlen_take]; exact hdv1body
      have hm1_eq := ih _ hlt_take (cs.take (cs.length / 2)) rfl m1 hdv1body'
      subst hm1_eq
      have hlo_nonneg : 0 ≤ (cs.length : Int) - Int.ediv (cs.length : Int) 2 := by rw [hlo_nat]; omega
      have hm2_eq := hp.nat_pow_sound _ _ _ ((cs.length : Int) - Int.ediv (cs.length : Int) 2) m2
        hlo_nonneg (Eval.int _ 10) (Eval.var _ "lo" _ rfl) hm2
      subst hm2_eq
      rcases eval_global_inv ha2 with ⟨dv2vs, dv2d, hdv2vs, hdv2look, _, hdv2body⟩
      rw [hp.l_digits_value] at hdv2look; injection hdv2look with hdv2d'; subst hdv2d'
      rcases evalList_2_inv hdv2vs with ⟨drv, drl, rfl, hdrv, hdrl⟩
      cases eval_var_eq hdrl rfl
      rcases eval_global_inv hdrv with ⟨drvs, drd, hdrvs, hdrlook, _, hdrbody⟩
      rw [hp.l_drop] at hdrlook; injection hdrlook with hdrd'; subst hdrd'
      rcases evalList_2_inv hdrvs with ⟨dn, dcs, rfl, hdn, hdcs⟩
      cases eval_var_eq hdn rfl; cases eval_var_eq hdcs rfl
      rw [hdiv_nat] at hdrbody
      have hdr_eq := eval_drop_inv hp.l_drop (cs.length / 2) cs drv hdrbody
      subst hdr_eq
      have hdv2body' : Eval p [("cs", encodeIntList (cs.drop (cs.length / 2))),
          ("k", Val.int (cs.drop (cs.length / 2)).length)] fn_digits_value.body (Result.val a2) := by
        rw [hlen_drop, ← hlo_nat]; exact hdv2body
      have ha2_eq := ih _ hlt_drop (cs.drop (cs.length / 2)) rfl a2 hdv2body'
      subst ha2_eq
      simp only [evalPrim] at hmprim; injection hmprim with ha1_eq; subst ha1_eq
      simp only [evalPrim] at haprim; injection haprim with hw
      rw [← hw]
      have hpow_eq : ((cs.length : Int) - Int.ediv (cs.length : Int) 2).toNat = (cs.drop (cs.length / 2)).length := by
        rw [hlo_nat, hlen_drop]; omega
      rw [hpow_eq, ← digitsVal_append, List.take_append_drop]

private def prependIntList : List Int → Val → Val
  | [], tail => tail
  | c :: rest, tail => Val.con "Cons" [Val.int c, prependIntList rest tail]

private theorem prependIntList_encodeIntList (xs ys : List Int) :
    prependIntList xs (encodeIntList ys) = encodeIntList (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons c rest ih => simp [prependIntList, encodeIntList, ih]

private theorem eval_rd_split_dot_some_inv {p : Prog}
    (hl : lookupProg p "rd-split-dot" = some fn_rd_split_dot) :
    ∀ (v a b : Val),
    Eval p [("cs", v)] fn_rd_split_dot.body (Result.val (Val.con "Some" [Val.con "MkPair" [a, b]])) →
    ∃ as : List Int, a = encodeIntList as ∧ v = prependIntList as (Val.con "Cons" [Val.int 46, b]) := by
  suffices ∀ n v, sizeOf v = n → ∀ a b,
      Eval p [("cs", v)] fn_rd_split_dot.body (Result.val (Val.con "Some" [Val.con "MkPair" [a, b]])) →
      ∃ as : List Int, a = encodeIntList as ∧ v = prependIntList as (Val.con "Cons" [Val.int 46, b]) from
    fun v a b h => this (sizeOf v) v rfl a b h
  refine nat_strong_ind fun n ih v hn a b h => by
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩
    cases eval_var_eq hvc rfl
    cases hm with
    | conHit _ _ _ _ _ _ _ _ _ _ hb =>
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; simp at hr
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vc1, vrest, rfl⟩; subst heq
        rcases eval_matchE_inv hb with ⟨veq, hveq, hmeq⟩
        rcases eval_prim_inv hveq with ⟨pvs, hpvs, hprim⟩
        rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
        cases eval_var_eq hp1 rfl
        have hp2' := eval_int_inv hp2; injection hp2' with hp2''; subst hp2''
        cases vc1 with
        | int c =>
          simp only [evalPrim] at hprim; injection hprim with hveq_eq; subst hveq_eq
          cases hceq : (c == 46) with
          | true =>
            rw [hceq] at hmeq
            have hce : c = 46 := beq_iff_eq.mp hceq
            subst hce
            have hbt := matchClause_con_hit rfl hmeq
            rcases eval_con_inv hbt with ⟨svs, hsvs, hseq⟩
            rcases evalList_1_inv hsvs with ⟨vp, rfl, hvp⟩
            rcases eval_con_inv hvp with ⟨mvs, hmvs, hmeq'⟩
            rcases evalList_2_inv hmvs with ⟨mnil, mrest, rfl, hmnil, hmrest⟩
            rcases eval_con_inv hmnil with ⟨nvs, hnvs, hneq⟩
            rw [evalList_nil_inv hnvs] at hneq; injection hneq with hneq'; subst hneq'
            cases eval_var_eq hmrest rfl
            injection hmeq' with hvp_eq; subst hvp_eq
            injection hseq with hseq'; injection hseq' with _ hseq''
            injection hseq'' with hp_eq; injection hp_eq with _ hp_args
            injection hp_args with ha hb_rest; injection hb_rest with hb_eq
            subst ha; subst hb_eq
            exact ⟨[], rfl, rfl⟩
          | false =>
            rw [hceq] at hmeq
            have hmf := matchClause_con_miss (by decide) hmeq
            have hbf := matchClause_con_hit rfl hmf
            rcases eval_matchE_inv hbf with ⟨vrec, hvrec, hmrec⟩
            rcases eval_global_inv hvrec with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
            rw [hl] at hglook; injection hglook with hgd; subst hgd
            rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩
            cases eval_var_eq hgr rfl
            cases hmrec with
            | conHit _ _ _ _ _ _ _ _ _ _ hbn =>
              rcases eval_con_inv hbn with ⟨nvs, hnvs, hneq⟩
              rw [evalList_nil_inv hnvs] at hneq; simp at hneq
            | conMiss _ _ _ _ _ _ _ _ hmrec2 =>
              cases hmrec2 with
              | conHit _ _ _ _ _ _ sargs _ hseq hslen hbs =>
                rcases vargs_1_of_len1 hslen with ⟨vp, rfl⟩; subst hseq
                rcases eval_matchE_inv hbs with ⟨vp', hvp', hmp⟩
                cases eval_var_eq hvp' rfl
                cases hmp with
                | conHit _ _ _ _ _ _ pargs _ hpeq hplen hbp =>
                  rcases vargs_2_of_len2 hplen with ⟨va', vb', rfl⟩; subst hpeq
                  rcases eval_con_inv hbp with ⟨svs, hsvs, hsres⟩
                  rcases evalList_1_inv hsvs with ⟨vp2, rfl, hvp2⟩
                  rcases eval_con_inv hvp2 with ⟨mvs, hmvs, hmres⟩
                  rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2'⟩
                  rcases eval_con_inv hm1 with ⟨cvs, hcvs, hcreq⟩
                  rcases evalList_2_inv hcvs with ⟨cc, ca, rfl, hcc, hca⟩
                  cases eval_var_eq hcc rfl; cases eval_var_eq hca rfl
                  cases eval_var_eq hm2' rfl
                  injection hcreq with hcreq'; subst hcreq'
                  injection hmres with hmres'; subst hmres'
                  injection hsres with hsres'; injection hsres' with _ hsargs
                  injection hsargs with hp_eq; injection hp_eq with _ hp_args
                  injection hp_args with ha_eq hb_rest; injection hb_rest with hb_eq
                  subst ha_eq; subst hb_eq
                  have hlt : sizeOf vrest < n := hn ▸ sizeOf_cons_tail (Val.int c) vrest
                  rcases ih (sizeOf vrest) hlt vrest rfl va' b hgbody with ⟨as, rfl, hvrest⟩
                  exact ⟨c :: as, rfl, by simp [prependIntList, hvrest]⟩
                | conMiss _ _ _ _ _ _ _ _ hmp2 => exact absurd hmp2 matchClause_nil_false
              | conMiss _ _ _ _ _ _ _ _ hmrec3 => exact absurd hmrec3 matchClause_nil_false
        | _ => simp [evalPrim, typeError] at hprim
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

/-! ### 6. JSON validation (RD-13): `field-keys`, `json-keys-ok?`, `rd-json` -/

private theorem sizeOf_jobj_fields (f : Val) :
    sizeOf f < sizeOf (Val.con "JObj" [f]) := by
  simp only [Val.con.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega

private theorem sizeOf_jarr_items (a : Val) :
    sizeOf a < sizeOf (Val.con "JArr" [a]) := by
  simp only [Val.con.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega

private theorem sizeOf_cons_head (h t : Val) :
    sizeOf h < sizeOf (Val.con "Cons" [h, t]) := by
  simp only [Val.con.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega

private theorem sizeOf_jfield_val (k v : Val) :
    sizeOf v < sizeOf (Val.con "JField" [k, v]) := by
  simp only [Val.con.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega

private theorem eval_field_keys_inv {p : Prog}
    (hl : lookupProg p "field-keys" = some fn_field_keys) :
    ∀ (f w : Val), Eval p [("fields", f)] fn_field_keys.body (Result.val w) →
      ∃ kvs : List (Val × Val), f = encodeFields kvs ∧ w = encodeList (kvs.map Prod.fst) := by
  suffices ∀ n f, sizeOf f = n → ∀ w,
      Eval p [("fields", f)] fn_field_keys.body (Result.val w) →
      ∃ kvs : List (Val × Val), f = encodeFields kvs ∧ w = encodeList (kvs.map Prod.fst) from
    fun f w h => this (sizeOf f) f rfl w h
  refine nat_strong_ind fun n ih f hn w h => by
    rcases eval_matchE_inv h with ⟨vf, hvf, hm⟩
    cases eval_var_eq hvf rfl
    cases hm with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr with hw
      exact ⟨[], rfl, hw⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vf1, vrest, rfl⟩; subst heq
        rcases eval_matchE_inv hb with ⟨vf1', hvf1', hmf⟩
        cases eval_var_eq hvf1' rfl
        cases hmf with
        | conHit _ _ _ _ _ _ fargs _ hfeq hflen hbf =>
          rcases vargs_2_of_len2 hflen with ⟨vk, vv, rfl⟩; subst hfeq
          rcases eval_con_inv hbf with ⟨cvs, hcvs, hceq⟩
          rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
          cases eval_var_eq hc1 rfl
          rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
          rw [hl] at hglook; injection hglook with hgd; subst hgd
          rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩
          cases eval_var_eq hgr rfl
          have hlt : sizeOf vrest < n := hn ▸ sizeOf_cons_tail _ vrest
          rcases ih (sizeOf vrest) hlt vrest rfl c2 hgbody with ⟨kvs, rfl, rfl⟩
          injection hceq with hw
          exact ⟨(vk, vv) :: kvs, rfl, hw⟩
        | conMiss _ _ _ _ _ _ _ _ hmf2 => exact absurd hmf2 matchClause_nil_false
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem encodeFields_injective : ∀ {kvs kvs' : List (Val × Val)},
    encodeFields kvs = encodeFields kvs' → kvs = kvs'
  | [], [], _ => rfl
  | (k1, v1) :: rest, (k2, v2) :: rest', h => by
      have hl := encodeList_injective h
      simp only [List.map_cons, List.cons.injEq] at hl
      rcases hl with ⟨h1, h2⟩
      injection h1 with _ ha; injection ha with hk hv; injection hv with hv'
      subst hk; subst hv'
      rw [encodeFields_injective (congrArg encodeList h2)]
  | [], _ :: _, h => by have hl := encodeList_injective h; simp at hl
  | _ :: _, [], h => by have hl := encodeList_injective h; simp at hl

/-- Mutual soundness of `json-keys-ok?`, `json-fields-ok?`, and `json-items-ok?`
    by strong induction on `sizeOf v`. -/
private theorem eval_json_keys_ok_all {p : Prog}
    (hl_jk : lookupProg p "json-keys-ok?" = some fn_json_keys_ok_p)
    (hl_jf : lookupProg p "json-fields-ok?" = some fn_json_fields_ok_p)
    (hl_ji : lookupProg p "json-items-ok?" = some fn_json_items_ok_p)
    (hl_fk : lookupProg p "field-keys" = some fn_field_keys)
    (hl_d : lookupProg p "distinct?" = some fn_distinct_p)
    (hl_m : lookupProg p "member?" = some fn_member_p)
    (hl_n : lookupProg p "not" = some fn_not) :
    ∀ n (v : Val), sizeOf v = n →
      (Eval p [("v", v)] fn_json_keys_ok_p.body (Result.val (Val.con "True" [])) → JsonKeysOk v) ∧
      (Eval p [("fields", v)] fn_json_fields_ok_p.body (Result.val (Val.con "True" [])) →
        ∃ kvs : List (Val × Val), v = encodeFields kvs ∧ ∀ kv ∈ kvs, JsonKeysOk kv.2) ∧
      (Eval p [("items", v)] fn_json_items_ok_p.body (Result.val (Val.con "True" [])) →
        ∃ vs : List Val, v = encodeList vs ∧ ∀ x ∈ vs, JsonKeysOk x) := by
  refine nat_strong_ind fun n ih v hn => ⟨?_, ?_, ?_⟩
  · -- json-keys-ok?
    intro h
    rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
    cases eval_var_eq hvv rfl
    cases hm with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
      rcases vargs_1_of_len1 hlen with ⟨vf, rfl⟩; subst heq
      rcases eval_and_true_inv hb with ⟨hdist, hfields⟩
      rcases eval_global_inv hdist with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
      rw [hl_d] at hdlook; injection hdlook with hdd; subst hdd
      rcases evalList_1_inv hdvs with ⟨vfk, rfl, hvfk⟩
      rcases eval_global_inv hvfk with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
      rw [hl_fk] at hflook; injection hflook with hfd; subst hfd
      rcases evalList_1_inv hfvs with ⟨gf, rfl, hgf⟩
      cases eval_var_eq hgf rfl
      rcases eval_field_keys_inv hl_fk vf vfk hfbody with ⟨kvs, rfl, rfl⟩
      have hnodup := eval_distinct_true_inv hl_d hl_m hl_n (kvs.map Prod.fst) hdbody
      rcases eval_global_inv hfields with ⟨jvs, jd, hjvs, hjlook, _, hjbody⟩
      rw [hl_jf] at hjlook; injection hjlook with hjd; subst hjd
      rcases evalList_1_inv hjvs with ⟨jf, rfl, hjf⟩
      cases eval_var_eq hjf rfl
      have hlt : sizeOf (encodeFields kvs) < n := hn ▸ sizeOf_jobj_fields _
      rcases (ih _ hlt _ rfl).2.1 hjbody with ⟨kvs', heq_f, hok⟩
      have hkvs_eq := encodeFields_injective heq_f
      rw [← hkvs_eq] at hok
      exact JsonKeysOk.obj kvs hnodup hok
    | conMiss _ _ _ _ _ _ _ hmiss_obj hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_1_of_len1 hlen with ⟨va, rfl⟩; subst heq
        rcases eval_global_inv hb with ⟨ivs, id, hivs, hilook, _, hibody⟩
        rw [hl_ji] at hilook; injection hilook with hid; subst hid
        rcases evalList_1_inv hivs with ⟨ga, rfl, hga⟩
        cases eval_var_eq hga rfl
        have hlt : sizeOf va < n := hn ▸ sizeOf_jarr_items _
        rcases (ih _ hlt _ rfl).2.2 hibody with ⟨vs, rfl, hok⟩
        exact JsonKeysOk.arr vs hok
      | conMiss _ _ _ _ _ _ _ hmiss_arr _ =>
        refine JsonKeysOk.other v (fun f heq => hmiss_obj [f] heq rfl) (fun a heq => hmiss_arr [a] heq rfl)
  · -- json-fields-ok?
    intro h
    rcases eval_matchE_inv h with ⟨vf, hvf, hm⟩
    cases eval_var_eq hvf rfl
    cases hm with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact ⟨[], rfl, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vf1, vrest, rfl⟩; subst heq
        rcases eval_matchE_inv hb with ⟨vf1', hvf1', hmf⟩
        cases eval_var_eq hvf1' rfl
        cases hmf with
        | conHit _ _ _ _ _ _ fargs _ hfeq hflen hbf =>
          rcases vargs_2_of_len2 hflen with ⟨vk, vv, rfl⟩; subst hfeq
          rcases eval_and_true_inv hbf with ⟨hkv, hrest⟩
          rcases eval_global_inv hkv with ⟨kvs1, kd1, hkvs1, hklook1, _, hkbody1⟩
          rw [hl_jk] at hklook1; injection hklook1 with hkd1; subst hkd1
          rcases evalList_1_inv hkvs1 with ⟨gv, rfl, hgv⟩
          cases eval_var_eq hgv rfl
          have hlt_v : sizeOf vv < n := by
            have h1 := sizeOf_jfield_val vk vv
            have h2 := sizeOf_cons_head (Val.con "JField" [vk, vv]) vrest
            omega
          have hok_v := (ih _ hlt_v _ rfl).1 hkbody1
          rcases eval_global_inv hrest with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [hl_jf] at hrlook; injection hrlook with hrd; subst hrd
          rcases evalList_1_inv hrvs with ⟨gr, rfl, hgr⟩
          cases eval_var_eq hgr rfl
          have hlt_r : sizeOf vrest < n := hn ▸ sizeOf_cons_tail _ vrest
          rcases (ih _ hlt_r _ rfl).2.1 hrbody with ⟨kvs, rfl, hok_r⟩
          refine ⟨(vk, vv) :: kvs, rfl, fun kv hkv => ?_⟩
          rcases List.mem_cons.mp hkv with rfl | hr
          · exact hok_v
          · exact hok_r kv hr
        | conMiss _ _ _ _ _ _ _ _ hmf2 => exact absurd hmf2 matchClause_nil_false
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false
  · -- json-items-ok?
    intro h
    rcases eval_matchE_inv h with ⟨vi, hvi, hm⟩
    cases eval_var_eq hvi rfl
    cases hm with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      exact ⟨[], rfl, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_and_true_inv hb with ⟨hkv, hrest⟩
        rcases eval_global_inv hkv with ⟨kvs1, kd1, hkvs1, hklook1, _, hkbody1⟩
        rw [hl_jk] at hklook1; injection hklook1 with hkd1; subst hkd1
        rcases evalList_1_inv hkvs1 with ⟨gv, rfl, hgv⟩
        cases eval_var_eq hgv rfl
        have hlt_v : sizeOf vv < n := hn ▸ sizeOf_cons_head vv vrest
        have hok_v := (ih _ hlt_v _ rfl).1 hkbody1
        rcases eval_global_inv hrest with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [hl_ji] at hrlook; injection hrlook with hrd; subst hrd
        rcases evalList_1_inv hrvs with ⟨gr, rfl, hgr⟩
        cases eval_var_eq hgr rfl
        have hlt_r : sizeOf vrest < n := hn ▸ sizeOf_cons_tail vv vrest
        rcases (ih _ hlt_r _ rfl).2.2 hrbody with ⟨vs, rfl, hok_r⟩
        refine ⟨vv :: vs, rfl, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hok_v
        · exact hok_r x hr
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_json_val_inv {p : Prog}
    (hl_bad : lookupProg p "rd-bad" = some fn_rd_bad)
    (hl_jk : lookupProg p "json-keys-ok?" = some fn_json_keys_ok_p)
    (hl_jf : lookupProg p "json-fields-ok?" = some fn_json_fields_ok_p)
    (hl_ji : lookupProg p "json-items-ok?" = some fn_json_items_ok_p)
    (hl_fk : lookupProg p "field-keys" = some fn_field_keys)
    (hl_d : lookupProg p "distinct?" = some fn_distinct_p)
    (hl_m : lookupProg p "member?" = some fn_member_p)
    (hl_n : lookupProg p "not" = some fn_not)
    (lineNo v w : Val)
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_json.body (Result.val w)) :
    w = v ∧ v ≠ Val.con "JBad" [] ∧ JsonKeysOk v := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
    exact False.elim (eval_rd_bad_val_false hl_bad hb)
  | conMiss _ _ _ _ _ _ _ hmiss hm2 =>
    have hnotbad : v ≠ Val.con "JBad" [] := fun heq => hmiss [] heq rfl
    have hb := matchClause_default_inv hm2
    rcases eval_matchE_inv hb with ⟨vok, hvok, hmok⟩
    rcases eval_global_inv hvok with ⟨jvs, jd, hjvs, hjlook, _, hjbody⟩
    rw [hl_jk] at hjlook; injection hjlook with hjd; subst hjd
    rcases evalList_1_inv hjvs with ⟨gv, rfl, hgv⟩
    cases eval_var_eq hgv rfl
    cases hmok with
    | conHit _ _ _ _ _ _ vargs _ heq hlen hbt =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      cases eval_var_eq hbt rfl
      exact ⟨rfl, hnotbad, (eval_json_keys_ok_all hl_jk hl_jf hl_ji hl_fk hl_d hl_m hl_n _ v rfl).1 hjbody⟩
    | conMiss _ _ _ _ _ _ _ _ hmok2 =>
      cases hmok2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hbf =>
        exact False.elim (eval_rd_bad_val_false hl_bad hbf)
      | conMiss _ _ _ _ _ _ _ _ hmok3 => exact absurd hmok3 matchClause_nil_false

/-- **O-READ-1 (RD-13): JSON line validation soundness** directly on `Lean4Lisp.Kernel.prog`.
    1. If `rd-json` returns a value `w`, then `w = v`, `v ≠ (JBad)`, and every nested
       JSON object in `v` has pairwise distinct keys (`JsonKeysOk v`).
    2. `(JBad)` always aborts with `(Malformed)`. -/
theorem O_READ_1_rd_json_sound (lineNo v : Val) :
    (∀ w, Eval prog [("n", lineNo), ("v", v)] fn_rd_json.body (Result.val w) →
      w = v ∧ v ≠ Val.con "JBad" [] ∧ JsonKeysOk v) ∧
    (∀ r, Eval prog [("n", lineNo), ("v", Val.con "JBad" [])] fn_rd_json.body r →
      ∃ pv, r = Result.abort (Val.con "Malformed" []) pv) := by
  refine ⟨fun w h => eval_rd_json_val_inv lookup_rd_bad lookup_json_keys_ok_p
    lookup_json_fields_ok_p lookup_json_items_ok_p lookup_field_keys lookup_distinct_p
    lookup_member_p lookup_not lineNo v w h, ?_⟩
  intro r h
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  have hb := matchClause_con_hit rfl hm
  exact eval_rd_bad_abort lookup_rd_bad hb

/-! ### 7. Header validation (RD-1, RD-2): `rd-field`, `rd-member`, `rd-version-ok?`, `rd-header` -/

private theorem eval_rd_field_inv {p : Prog}
    (hl : lookupProg p "rd-field" = some fn_rd_field) :
    ∀ (kvs : List (Val × Val)) (key w : Val),
    Eval p [("fields", encodeFields kvs), ("key", key)] fn_rd_field.body (Result.val w) →
    (w = Val.con "None" [] ∧ key ∉ kvs.map Prod.fst) ∨
    (∃ v, (key, v) ∈ kvs ∧ w = Val.con "Some" [v])
  | [], _, w, h => by
    rcases eval_matchE_inv h with ⟨vf, hvf, hm⟩
    cases eval_var_eq hvf rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hw
    exact Or.inl ⟨hw, by simp⟩
  | (k, v) :: rest, key, w, h => by
    rcases eval_matchE_inv h with ⟨vf, hvf, hm⟩
    cases eval_var_eq hvf rfl
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit (vargs := [Val.con "JField" [k, v], encodeFields rest]) rfl hm2
    rcases eval_matchE_inv hb with ⟨vf1, hvf1, hmf⟩
    cases eval_var_eq hvf1 rfl
    have hbf := matchClause_con_hit (vargs := [k, v]) rfl hmf
    rcases eval_matchE_inv hbf with ⟨veq, hveq, hmeq⟩
    rcases eval_equal_inv hveq with ⟨v1, v2, b, h1, h2, hveq_eq, ht, hf⟩
    cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl
    subst hveq_eq
    cases b with
    | true =>
      have hbt := matchClause_con_hit rfl hmeq
      rcases eval_con_inv hbt with ⟨svs, hsvs, hseq⟩
      rcases evalList_1_inv hsvs with ⟨sv, rfl, hsv⟩
      cases eval_var_eq hsv rfl
      injection hseq with hw
      exact Or.inr ⟨v, by simp [ht rfl], hw⟩
    | false =>
      have hmf2 := matchClause_con_miss (by decide) hmeq
      have hbf2 := matchClause_con_hit rfl hmf2
      rcases eval_global_inv hbf2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hl] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨gr, gk, rfl, hgr, hgk⟩
      cases eval_var_eq hgr rfl; cases eval_var_eq hgk rfl
      rcases eval_rd_field_inv hl rest key w hgbody with ⟨hw, hnot⟩ | ⟨v', hmem, hw⟩
      · refine Or.inl ⟨hw, fun hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact hf rfl rfl
        · exact hnot hr
      · exact Or.inr ⟨v', List.mem_cons_of_mem _ hmem, hw⟩

private theorem eval_rd_parse_version_some_inv {p : Prog} (hp : ReadProg p)
    (v fmt : Val)
    (h : Eval p [("cs", v)] fn_rd_parse_version.body (Result.val (Val.con "Some" [fmt]))) :
    ∃ cs : List Int, v = encodeIntList cs ∧ ValidVersionStr cs ∧ WFFmt fmt := by
  rcases eval_matchE_inv h with ⟨vs1, hvs1, hm1⟩
  rcases eval_global_inv hvs1 with ⟨g1vs, g1d, hg1vs, hg1look, _, hg1body⟩
  rw [hp.l_rd_split_dot] at hg1look; injection hg1look with hg1d'; subst hg1d'
  rcases evalList_1_inv hg1vs with ⟨gc1, rfl, hgc1⟩
  cases eval_var_eq hgc1 rfl
  cases hm1 with
  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
    rcases eval_con_inv hb with ⟨nvs, hnvs, hneq⟩
    rw [evalList_nil_inv hnvs] at hneq; simp at hneq
  | conMiss _ _ _ _ _ _ _ _ hm1' =>
    cases hm1' with
    | conHit _ _ _ _ _ _ s1args _ hs1eq hs1len hbs1 =>
      rcases vargs_1_of_len1 hs1len with ⟨vp1, rfl⟩; subst hs1eq
      rcases eval_matchE_inv hbs1 with ⟨vp1', hvp1', hmp1⟩
      cases eval_var_eq hvp1' rfl
      cases hmp1 with
      | conHit _ _ _ _ _ _ p1args _ hp1eq hp1len hbp1 =>
        rcases vargs_2_of_len2 hp1len with ⟨va, vrest1, rfl⟩; subst hp1eq
        rcases eval_rd_split_dot_some_inv hp.l_rd_split_dot v va vrest1 hg1body with ⟨as, rfl, hv_eq⟩
        rcases eval_matchE_inv hbp1 with ⟨vs2, hvs2, hm2⟩
        rcases eval_global_inv hvs2 with ⟨g2vs, g2d, hg2vs, hg2look, _, hg2body⟩
        rw [hp.l_rd_split_dot] at hg2look; injection hg2look with hg2d'; subst hg2d'
        rcases evalList_1_inv hg2vs with ⟨gr1, rfl, hgr1⟩
        cases eval_var_eq hgr1 rfl
        cases hm2 with
        | conHit _ _ _ _ _ _ _ _ _ _ hb =>
          rcases eval_con_inv hb with ⟨nvs, hnvs, hneq⟩
          rw [evalList_nil_inv hnvs] at hneq; simp at hneq
        | conMiss _ _ _ _ _ _ _ _ hm2' =>
          cases hm2' with
          | conHit _ _ _ _ _ _ s2args _ hs2eq hs2len hbs2 =>
            rcases vargs_1_of_len1 hs2len with ⟨vp2, rfl⟩; subst hs2eq
            rcases eval_matchE_inv hbs2 with ⟨vp2', hvp2', hmp2⟩
            cases eval_var_eq hvp2' rfl
            cases hmp2 with
            | conHit _ _ _ _ _ _ p2args _ hp2eq hp2len hbp2 =>
              rcases vargs_2_of_len2 hp2len with ⟨vb, vc, rfl⟩; subst hp2eq
              rcases eval_rd_split_dot_some_inv hp.l_rd_split_dot vrest1 vb vc hg2body with ⟨bs, rfl, hvrest1_eq⟩
              rcases eval_matchE_inv hbp2 with ⟨vcond, hvcond, hmcond⟩
              cases hmcond with
              | conMiss _ _ _ _ _ _ _ _ hmcond2 =>
                cases hmcond2 with
                | conHit _ _ _ _ _ _ _ _ _ _ hbn =>
                  rcases eval_con_inv hbn with ⟨nvs, hnvs, hneq⟩
                  rw [evalList_nil_inv hnvs] at hneq; simp at hneq
                | conMiss _ _ _ _ _ _ _ _ hmcond3 => exact absurd hmcond3 matchClause_nil_false
              | conHit _ _ _ _ _ _ cargs _ hceq hclen hlet =>
                rw [vargs_nil_of_len0 hclen] at hceq; subst hceq
                rcases eval_and_true_inv hvcond with ⟨hdigs, heq3⟩
                rcases eval_and_true_inv hdigs with ⟨hda, hdbc⟩
                rcases eval_and_true_inv hdbc with ⟨hdb, hdc⟩
                -- digits? a
                rcases eval_global_inv hda with ⟨davs, dad, hdavs, hdalook, _, hdabody⟩
                rw [hp.l_digits_p] at hdalook; injection hdalook with hdad'; subst hdad'
                rcases evalList_1_inv hdavs with ⟨ga, rfl, hga⟩
                cases eval_var_eq hga rfl
                rcases eval_digits_true_inv hp.l_all_digits_p _ hdabody with ⟨as', has_eq, has_dig⟩
                have := encodeIntList_injective has_eq; subst this
                -- digits? b
                rcases eval_global_inv hdb with ⟨dbvs, dbd, hdbvs, hdblook, _, hdbbody⟩
                rw [hp.l_digits_p] at hdblook; injection hdblook with hdbd'; subst hdbd'
                rcases evalList_1_inv hdbvs with ⟨gb, rfl, hgb⟩
                cases eval_var_eq hgb rfl
                rcases eval_digits_true_inv hp.l_all_digits_p _ hdbbody with ⟨bs', hbs_eq, hbs_dig⟩
                have := encodeIntList_injective hbs_eq; subst this
                -- digits? c
                rcases eval_global_inv hdc with ⟨dcvs, dcd, hdcvs, hdclook, _, hdcbody⟩
                rw [hp.l_digits_p] at hdclook; injection hdclook with hdcd'; subst hdcd'
                rcases evalList_1_inv hdcvs with ⟨gc, rfl, hgc⟩
                cases eval_var_eq hgc rfl
                rcases eval_digits_true_inv hp.l_all_digits_p _ hdcbody with ⟨cs, rfl, hcs_dig⟩
                -- a = 3
                rcases eval_int_eq_true_inv heq3 with ⟨va_val, v3, hva_val, hv3, ha_eq_3⟩
                cases eval_int_eq hv3
                rcases eval_global_inv hva_val with ⟨dva_vs, dva_d, hdva_vs, hdva_look, _, hdva_body⟩
                rw [hp.l_digits_value] at hdva_look; injection hdva_look with hdva_d'; subst hdva_d'
                rcases evalList_2_inv hdva_vs with ⟨dva_c, dva_k, rfl, hdva_c, hdva_k⟩
                cases eval_var_eq hdva_c rfl
                rcases eval_global_inv hdva_k with ⟨la_vs, la_d, hla_vs, hla_look, _, hla_body⟩
                rw [hp.l_length] at hla_look; injection hla_look with hla_d'; subst hla_d'
                rcases evalList_1_inv hla_vs with ⟨gla, rfl, hgla⟩
                cases eval_var_eq hgla rfl
                rcases eval_length_inv hp.l_length _ _ hla_body with ⟨as_vals, has_vals_eq, rfl⟩
                rw [encodeIntList_eq_encodeList] at has_vals_eq
                have := encodeList_injective has_vals_eq; subst this
                rw [List.length_map] at hdva_body
                have hva_eq := eval_digits_value_inv hp as (Val.int va_val) hdva_body
                injection hva_eq with hva_eq'; subst hva_eq'
                -- let minor = digits-value b (length b)
                rcases eval_letE_inv hlet with ⟨vminor, hvminor, hminor_cond⟩
                rcases eval_global_inv hvminor with ⟨dvb_vs, dvb_d, hdvb_vs, hdvb_look, _, hdvb_body⟩
                rw [hp.l_digits_value] at hdvb_look; injection hdvb_look with hdvb_d'; subst hdvb_d'
                rcases evalList_2_inv hdvb_vs with ⟨dvb_c, dvb_k, rfl, hdvb_c, hdvb_k⟩
                cases eval_var_eq hdvb_c rfl
                rcases eval_global_inv hdvb_k with ⟨lb_vs, lb_d, hlb_vs, hlb_look, _, hlb_body⟩
                rw [hp.l_length] at hlb_look; injection hlb_look with hlb_d'; subst hlb_d'
                rcases evalList_1_inv hlb_vs with ⟨glb, rfl, hglb⟩
                cases eval_var_eq hglb rfl
                rcases eval_length_inv hp.l_length _ _ hlb_body with ⟨bs_vals, hbs_vals_eq, rfl⟩
                rw [encodeIntList_eq_encodeList] at hbs_vals_eq
                have := encodeList_injective hbs_vals_eq; subst this
                rw [List.length_map] at hdvb_body
                have hvb_eq := eval_digits_value_inv hp bs vminor hdvb_body; subst hvb_eq
                have hv_final : v = encodeIntList (as ++ (46 :: bs) ++ (46 :: cs)) := by
                  rw [hv_eq, hvrest1_eq]
                  change prependIntList as (Val.con "Cons" [Val.int 46, prependIntList bs (encodeIntList (46 :: cs))]) = _
                  rw [prependIntList_encodeIntList]
                  change prependIntList as (encodeIntList (46 :: (bs ++ 46 :: cs))) = _
                  rw [prependIntList_encodeIntList]
                  simp [List.append_assoc]
                rcases eval_matchE_inv hminor_cond with ⟨_, hvm1, hmm1⟩
                cases hmm1 with
                | conHit _ _ _ _ _ _ ma1 _ hme1 hml1 hbm1 =>
                  rw [vargs_nil_of_len0 hml1] at hme1; subst hme1
                  rcases eval_int_eq_true_inv hvm1 with ⟨_, _, hma, hm1v, hmeq1⟩
                  cases eval_var_eq hma rfl; cases eval_int_eq hm1v
                  rcases eval_con_inv hbm1 with ⟨svs, hsvs, hseq⟩
                  rcases evalList_1_inv hsvs with ⟨vf1, rfl, hvf1⟩
                  rcases eval_con_inv hvf1 with ⟨fvs, hfvs, hfeq⟩
                  rw [evalList_nil_inv hfvs] at hfeq; injection hfeq with hfeq'; subst hfeq'
                  injection hseq with hseq'; injection hseq' with _ hseq''; injection hseq'' with hfmt _
                  exact ⟨as ++ (46 :: bs) ++ (46 :: cs), hv_final,
                    ⟨as, bs, cs, rfl, has_dig, hbs_dig, hcs_dig, ha_eq_3, Or.inl hmeq1⟩,
                    Or.inl hfmt⟩
                | conMiss _ _ _ _ _ _ _ _ hmm1' =>
                  cases hmm1' with
                  | conMiss _ _ _ _ _ _ _ _ hmm1'' => exact absurd hmm1'' matchClause_nil_false
                  | conHit _ _ _ _ _ _ _ _ _ _ hbm1f =>
                    rcases eval_matchE_inv hbm1f with ⟨_, hvm2, hmm2⟩
                    cases hmm2 with
                    | conHit _ _ _ _ _ _ ma2 _ hme2 hml2 hbm2 =>
                      rw [vargs_nil_of_len0 hml2] at hme2; subst hme2
                      rcases eval_int_eq_true_inv hvm2 with ⟨_, _, hma, hm2v, hmeq2⟩
                      cases eval_var_eq hma rfl; cases eval_int_eq hm2v
                      rcases eval_con_inv hbm2 with ⟨svs, hsvs, hseq⟩
                      rcases evalList_1_inv hsvs with ⟨vf2, rfl, hvf2⟩
                      rcases eval_con_inv hvf2 with ⟨fvs, hfvs, hfeq⟩
                      rw [evalList_nil_inv hfvs] at hfeq; injection hfeq with hfeq'; subst hfeq'
                      injection hseq with hseq'; injection hseq' with _ hseq''; injection hseq'' with hfmt _
                      exact ⟨as ++ (46 :: bs) ++ (46 :: cs), hv_final,
                        ⟨as, bs, cs, rfl, has_dig, hbs_dig, hcs_dig, ha_eq_3, Or.inr hmeq2⟩,
                        Or.inr hfmt⟩
                    | conMiss _ _ _ _ _ _ _ _ hmm2' =>
                      cases hmm2' with
                      | conMiss _ _ _ _ _ _ _ _ hmm2'' => exact absurd hmm2'' matchClause_nil_false
                      | conHit _ _ _ _ _ _ _ _ _ _ hbm2f =>
                        rcases eval_con_inv hbm2f with ⟨nvs, hnvs, hneq⟩
                        rw [evalList_nil_inv hnvs] at hneq; simp at hneq
            | conMiss _ _ _ _ _ _ _ _ hmp2' => exact absurd hmp2' matchClause_nil_false
          | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
      | conMiss _ _ _ _ _ _ _ _ hmp1' => exact absurd hmp1' matchClause_nil_false
    | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false

private theorem eval_rd_version_ok_true_inv {p : Prog} (hp : ReadProg p)
    (v : Val) (h : Eval p [("cs", v)] fn_rd_version_ok_p.body (Result.val (Val.con "True" []))) :
    ∃ cs : List Int, v = encodeIntList cs ∧ ValidVersionStr cs := by
  rcases eval_matchE_inv h with ⟨vopt, hvopt, hmopt⟩
  rcases eval_global_inv hvopt with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
  rw [hp.l_rd_parse_version] at hglook; injection hglook with hgd; subst hgd
  rcases evalList_1_inv hgvs with ⟨gc, rfl, hgc⟩
  cases eval_var_eq hgc rfl
  cases hmopt with
  | conHit _ _ _ _ _ _ sargs _ hseq hslen _ =>
    rcases vargs_1_of_len1 hslen with ⟨fmt, rfl⟩; subst hseq
    rcases eval_rd_parse_version_some_inv hp v fmt hgbody with ⟨cs, hv, hval, _⟩
    exact ⟨cs, hv, hval⟩
  | conMiss _ _ _ _ _ _ _ _ hmopt2 =>
    cases hmopt2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hbf =>
      rcases eval_con_inv hbf with ⟨fvs, hfvs, hfeq⟩
      rw [evalList_nil_inv hfvs] at hfeq; simp at hfeq
    | conMiss _ _ _ _ _ _ _ _ hmopt3 => exact absurd hmopt3 matchClause_nil_false

private theorem eval_meta_str_val {p : Prog} {env : Env} {w : Val}
    (h : Eval p env
      (Expr.con "Cons" [Expr.int 109, Expr.con "Cons" [Expr.int 101,
        Expr.con "Cons" [Expr.int 116, Expr.con "Cons" [Expr.int 97, Expr.con "Nil" []]]]])
      (Result.val w)) :
    w = encodeStr "meta" := by
  rcases eval_con_inv h with ⟨vs1, hvs1, r1⟩
  rcases evalList_2_inv hvs1 with ⟨a1, b1, rfl, ha1, hb1⟩
  have := eval_int_inv ha1; injection this with ha1'; subst ha1'
  rcases eval_con_inv hb1 with ⟨vs2, hvs2, r2⟩
  rcases evalList_2_inv hvs2 with ⟨a2, b2, rfl, ha2, hb2⟩
  have := eval_int_inv ha2; injection this with ha2'; subst ha2'
  rcases eval_con_inv hb2 with ⟨vs3, hvs3, r3⟩
  rcases evalList_2_inv hvs3 with ⟨a3, b3, rfl, ha3, hb3⟩
  have := eval_int_inv ha3; injection this with ha3'; subst ha3'
  rcases eval_con_inv hb3 with ⟨vs4, hvs4, r4⟩
  rcases evalList_2_inv hvs4 with ⟨a4, b4, rfl, ha4, hb4⟩
  have := eval_int_inv ha4; injection this with ha4'; subst ha4'
  rcases eval_con_inv hb4 with ⟨vs5, hvs5, r5⟩
  rw [evalList_nil_inv hvs5] at r5; injection r5 with rb4; subst rb4
  injection r4 with rb3; subst rb3
  injection r3 with rb2; subst rb2
  injection r2 with rb1; subst rb1
  injection r1 with rw'

/-- Valid header predicate (RD-1 & RD-2). -/
def ValidHeader (p : Prog) (v : Val) : Prop :=
  ∃ mval : Val, ∃ cs : List Int,
    v = Val.con "JObj" [encodeFields [(encodeStr "meta", mval)]] ∧
    (∃ fmt, Eval p [("v", mval), ("key", encodeStr "format")] fn_rd_member.body (Result.val fmt) ∧
      Eval p [("v", fmt), ("key", encodeStr "version")] fn_rd_member.body (Result.val (Val.con "JStr" [encodeIntList cs]))) ∧
    ValidVersionStr cs

private theorem eval_format_str_val {p : Prog} {env : Env} {w : Val}
    (h : Eval p env
      (Expr.con "Cons" [Expr.int 102, Expr.con "Cons" [Expr.int 111,
        Expr.con "Cons" [Expr.int 114, Expr.con "Cons" [Expr.int 109,
          Expr.con "Cons" [Expr.int 97, Expr.con "Cons" [Expr.int 116, Expr.con "Nil" []]]]]]])
      (Result.val w)) :
    w = encodeStr "format" := by
  rcases eval_con_inv h with ⟨_, h1, r1⟩; rcases evalList_2_inv h1 with ⟨_, _, rfl, a1, b1⟩
  have := eval_int_inv a1; injection this with e1; subst e1
  rcases eval_con_inv b1 with ⟨_, h2, r2⟩; rcases evalList_2_inv h2 with ⟨_, _, rfl, a2, b2⟩
  have := eval_int_inv a2; injection this with e2; subst e2
  rcases eval_con_inv b2 with ⟨_, h3, r3⟩; rcases evalList_2_inv h3 with ⟨_, _, rfl, a3, b3⟩
  have := eval_int_inv a3; injection this with e3; subst e3
  rcases eval_con_inv b3 with ⟨_, h4, r4⟩; rcases evalList_2_inv h4 with ⟨_, _, rfl, a4, b4⟩
  have := eval_int_inv a4; injection this with e4; subst e4
  rcases eval_con_inv b4 with ⟨_, h5, r5⟩; rcases evalList_2_inv h5 with ⟨_, _, rfl, a5, b5⟩
  have := eval_int_inv a5; injection this with e5; subst e5
  rcases eval_con_inv b5 with ⟨_, h6, r6⟩; rcases evalList_2_inv h6 with ⟨_, _, rfl, a6, b6⟩
  have := eval_int_inv a6; injection this with e6; subst e6
  rcases eval_con_inv b6 with ⟨_, h7, r7⟩; rw [evalList_nil_inv h7] at r7
  injection r7 with e7; subst e7; injection r6 with e6'; subst e6'
  injection r5 with e5'; subst e5'; injection r4 with e4'; subst e4'
  injection r3 with e3'; subst e3'; injection r2 with e2'; subst e2'
  injection r1 with e1'

private theorem eval_version_str_val {p : Prog} {env : Env} {w : Val}
    (h : Eval p env
      (Expr.con "Cons" [Expr.int 118, Expr.con "Cons" [Expr.int 101,
        Expr.con "Cons" [Expr.int 114, Expr.con "Cons" [Expr.int 115,
          Expr.con "Cons" [Expr.int 105, Expr.con "Cons" [Expr.int 111,
            Expr.con "Cons" [Expr.int 110, Expr.con "Nil" []]]]]]]])
      (Result.val w)) :
    w = encodeStr "version" := by
  rcases eval_con_inv h with ⟨_, h1, r1⟩; rcases evalList_2_inv h1 with ⟨_, _, rfl, a1, b1⟩
  have := eval_int_inv a1; injection this with e1; subst e1
  rcases eval_con_inv b1 with ⟨_, h2, r2⟩; rcases evalList_2_inv h2 with ⟨_, _, rfl, a2, b2⟩
  have := eval_int_inv a2; injection this with e2; subst e2
  rcases eval_con_inv b2 with ⟨_, h3, r3⟩; rcases evalList_2_inv h3 with ⟨_, _, rfl, a3, b3⟩
  have := eval_int_inv a3; injection this with e3; subst e3
  rcases eval_con_inv b3 with ⟨_, h4, r4⟩; rcases evalList_2_inv h4 with ⟨_, _, rfl, a4, b4⟩
  have := eval_int_inv a4; injection this with e4; subst e4
  rcases eval_con_inv b4 with ⟨_, h5, r5⟩; rcases evalList_2_inv h5 with ⟨_, _, rfl, a5, b5⟩
  have := eval_int_inv a5; injection this with e5; subst e5
  rcases eval_con_inv b5 with ⟨_, h6, r6⟩; rcases evalList_2_inv h6 with ⟨_, _, rfl, a6, b6⟩
  have := eval_int_inv a6; injection this with e6; subst e6
  rcases eval_con_inv b6 with ⟨_, h7, r7⟩; rcases evalList_2_inv h7 with ⟨_, _, rfl, a7, b7⟩
  have := eval_int_inv a7; injection this with e7; subst e7
  rcases eval_con_inv b7 with ⟨_, h8, r8⟩; rw [evalList_nil_inv h8] at r8
  injection r8 with e8; subst e8; injection r7 with e7'; subst e7'
  injection r6 with e6'; subst e6'; injection r5 with e5'; subst e5'
  injection r4 with e4'; subst e4'; injection r3 with e3'; subst e3'
  injection r2 with e2'; subst e2'; injection r1 with e1'

private theorem eval_rd_header_val_inv {p : Prog} (hp : ReadProg p)
    (v w : Val) (h : Eval p [("v", v)] fn_rd_header.body (Result.val w)) :
    WFFmt w ∧ ValidHeader p v := by
  rcases eval_letE_inv h with ⟨ver, hver, hbody⟩
  rcases eval_matchE_inv hver with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ oargs _ hoeq holen hbo =>
    rcases vargs_1_of_len1 holen with ⟨vf, rfl⟩; subst hoeq
    rcases eval_matchE_inv hbo with ⟨vf', hvf', hmf⟩
    cases eval_var_eq hvf' rfl
    cases hmf with
    | conMiss _ _ _ _ _ _ _ _ hmf_def =>
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hmf_def))
    | conHit _ _ _ _ _ _ cargs _ hceq hclen hbc =>
      rcases vargs_2_of_len2 hclen with ⟨vf1, vrest, rfl⟩; subst hceq
      rcases eval_matchE_inv hbc with ⟨vf1', hvf1', hmf1⟩
      cases eval_var_eq hvf1' rfl
      cases hmf1 with
      | conMiss _ _ _ _ _ _ _ _ hm_nil => exact absurd hm_nil matchClause_nil_false
      | conHit _ _ _ _ _ _ fargs _ hfeq hflen hbf =>
        rcases vargs_2_of_len2 hflen with ⟨vk, vmeta, rfl⟩; subst hfeq
        rcases eval_matchE_inv hbf with ⟨vcond, hvcond, hmcond⟩
        cases hmcond with
        | conMiss _ _ _ _ _ _ _ _ hmcond2 =>
          cases hmcond2 with
          | conHit _ _ _ _ _ _ _ _ _ _ hbfalse =>
            exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hbfalse)
          | conMiss _ _ _ _ _ _ _ _ hmcond3 => exact absurd hmcond3 matchClause_nil_false
        | conHit _ _ _ _ _ _ targs _ hteq htlen hbt =>
          rw [vargs_nil_of_len0 htlen] at hteq; subst hteq
          rcases eval_and_true_inv hvcond with ⟨heq_k, heq_r⟩
          rcases eval_equal_true_inv heq_k with ⟨k1, k2, hk1, hk2, hkeq⟩
          cases eval_var_eq hk1 rfl
          have hk2' := eval_meta_str_val hk2; subst hk2'; subst hkeq
          rcases eval_equal_true_inv heq_r with ⟨r1, r2, hr1, hr2, hreq⟩
          cases eval_var_eq hr1 rfl
          rcases eval_con_inv hr2 with ⟨nvs, hnvs, hneq⟩
          rw [evalList_nil_inv hnvs] at hneq; injection hneq with hneq'; subst hneq'; subst hreq
          -- version = rd-member (rd-member meta "format") "version"
          rcases eval_global_inv hbt with ⟨m2vs, m2d, hm2vs, hm2look, _, hm2body⟩
          rw [hp.l_rd_member] at hm2look; injection hm2look with hm2d'; subst hm2d'
          rcases evalList_2_inv hm2vs with ⟨vfmt, vkey2, rfl, hvfmt, hvkey2⟩
          have hvkey2' := eval_version_str_val hvkey2; subst hvkey2'
          rcases eval_global_inv hvfmt with ⟨m1vs, m1d, hm1vs, hm1look, _, hm1body⟩
          rw [hp.l_rd_member] at hm1look; injection hm1look with hm1d'; subst hm1d'
          rcases evalList_2_inv hm1vs with ⟨gm, vkey1, rfl, hgm, hvkey1⟩
          cases eval_var_eq hgm rfl
          have hvkey1' := eval_format_str_val hvkey1; subst hvkey1'
          -- Now match version
          rcases eval_matchE_inv hbody with ⟨ver', hver', hmver⟩
          cases eval_var_eq hver' rfl
          cases hmver with
          | conMiss _ _ _ _ _ _ _ _ hmver_def =>
            exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hmver_def))
          | conHit _ _ _ _ _ _ sargs _ hseq hslen hbs =>
            rcases vargs_1_of_len1 hslen with ⟨vcs, rfl⟩; subst hseq
            rcases eval_matchE_inv hbs with ⟨vok, hvok, hmok⟩
            rcases eval_global_inv hvok with ⟨vvs, vd, hvvs, hvlook, _, hvbody⟩
            rw [hp.l_rd_parse_version] at hvlook; injection hvlook with hvd'; subst hvd'
            rcases evalList_1_inv hvvs with ⟨gcs, rfl, hgcs⟩
            cases eval_var_eq hgcs rfl
            cases hmok with
            | conHit _ _ _ _ _ _ uargs _ hueq hulen hbu =>
              rcases vargs_1_of_len1 hulen with ⟨vfmt_res, rfl⟩; subst hueq
              cases eval_var_eq hbu rfl
              rcases eval_rd_parse_version_some_inv hp vcs w hvbody with ⟨cs, rfl, hvalid, hwfmt⟩
              exact ⟨hwfmt, vmeta, cs, rfl, ⟨vfmt, hm1body, hm2body⟩, hvalid⟩
            | conMiss _ _ _ _ _ _ _ _ hmok2 =>
              cases hmok2 with
              | conHit _ _ _ _ _ _ _ _ _ _ hbab =>
                exact False.elim (eval_abort_val_false hbab)
              | conMiss _ _ _ _ _ _ _ _ hmok3 => exact absurd hmok3 matchClause_nil_false

/-- **O-READ-1 (RD-1, RD-2): Header & format version validation soundness.**
    1. If `rd-header v` returns a value `w`, then `WFFmt w` (`Fmt31` or `Fmt32`)
       and `v` is a valid `{"meta": ...}` header whose `format.version` is `"3.1.p"` or `"3.2.p"`.
    2. If `v` is not a `JObj`, `rd-header v` aborts with `(Malformed)`.
    3. If `v` is `{"meta": meta}` with `format.version = JStr cs` where `rd-version-ok? cs`
       is `(False)`, then `rd-header v` aborts with `(Unsupported)`. -/
theorem O_READ_1_rd_header_sound {p : Prog} (hp : ReadProg p) (v : Val) :
    (∀ w, Eval p [("v", v)] fn_rd_header.body (Result.val w) →
      WFFmt w ∧ ValidHeader p v) ∧
    ((∀ f, v ≠ Val.con "JObj" [f]) →
      ∀ r, Eval p [("v", v)] fn_rd_header.body r →
        ∃ pv, r = Result.abort (Val.con "Malformed" []) pv) ∧
    (∀ cs r,
      Eval p [("v", v)] fn_rd_header.body r →
      (∀ w, r ≠ Result.val w) →
      Eval p [("cs", cs)] fn_rd_version_ok_p.body (Result.val (Val.con "False" [])) →
      (∃ mval fmt, v = Val.con "JObj" [encodeFields [(encodeStr "meta", mval)]] ∧
        Eval p [("v", mval), ("key", encodeStr "format")] fn_rd_member.body (Result.val fmt) ∧
        Eval p [("v", fmt), ("key", encodeStr "version")] fn_rd_member.body (Result.val (Val.con "JStr" [cs]))) →
      ∃ pv, r = Result.abort (Val.con "Malformed" []) pv ∨
            r = Result.abort (Val.con "Unsupported" []) pv) := by
  refine ⟨fun w h => eval_rd_header_val_inv hp v w h, ?_, ?_⟩
  · intro hnotobj r h
    rcases eval_letE_inv h with ⟨ver, hver, _⟩
    rcases eval_matchE_inv hver with ⟨vv, hvv, hm⟩
    cases eval_var_eq hvv rfl
    cases hm with
    | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
      rcases vargs_1_of_len1 hlen with ⟨f, rfl⟩
      exact False.elim (hnotobj f heq)
    | conMiss _ _ _ _ _ _ _ _ hm_def =>
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
  · intro cs r h hnotval _ _
    rcases eval_letE_inv h with ⟨ver, _, hbody⟩
    rcases eval_matchE_inv hbody with ⟨ver', hver', hmver⟩
    cases eval_var_eq hver' rfl
    cases hmver with
    | conMiss _ _ _ _ _ _ _ _ hmver_def =>
      rcases eval_rd_bad_abort hp.l_rd_bad (matchClause_default_inv hmver_def) with ⟨pv, rfl⟩
      exact ⟨pv, Or.inl rfl⟩
    | conHit _ _ _ _ _ _ sargs _ hseq hslen hbs =>
      rcases vargs_1_of_len1 hslen with ⟨vcs, rfl⟩; subst hseq
      rcases eval_matchE_inv hbs with ⟨vok, _, hmok⟩
      cases hmok with
      | conHit _ _ _ _ _ _ uargs _ _ ulen hbu =>
        rcases vargs_1_of_len1 ulen with ⟨vfmt_res, rfl⟩
        rcases eval_var_inv hbu with ⟨w', _, rfl⟩
        exact False.elim (hnotval w' rfl)
      | conMiss _ _ _ _ _ _ _ _ hmok2 =>
        cases hmok2 with
        | conHit _ _ _ _ _ _ _ _ _ _ hbab =>
          rcases eval_abort_inv hbab with ⟨tv, pv, htv, _, rfl⟩
          rcases eval_con_inv htv with ⟨tvs, htvs, htveq⟩
          rw [evalList_nil_inv htvs] at htveq; injection htveq with htveq'; subst htveq'
          exact ⟨pv, Or.inr rfl⟩
        | conMiss _ _ _ _ _ _ _ _ hmok3 => exact absurd hmok3 matchClause_nil_false

/-! ### 8. Strict object field validation (RD-6): `rd-object`, `rd-get` -/

/-- Pigeonhole lemma on lists: if `xs` has no duplicates, `xs.length = ys.length`,
    and every element of `xs` is in `ys`, then every element of `ys` is in `xs`. -/
private theorem nodup_subset_eq_length_mem {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → xs.length = ys.length →
      (∀ x ∈ xs, x ∈ ys) → ∀ y ∈ ys, y ∈ xs
  | [], ys, _, hlen, _, y, hy => by
    cases ys with
    | nil => simp at hy
    | cons _ _ => simp at hlen
  | x :: rest, ys, hnodup, hlen, hsub, y, hy => by
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hx_not, hrest_nodup⟩
    by_cases hyx : y = x
    · subst hyx; exact List.mem_cons_self ..
    · have hx_in_ys : x ∈ ys := hsub x (List.mem_cons_self ..)
      have hy_in_erase : y ∈ ys.erase x := (List.mem_erase_of_ne hyx).mpr hy
      have hlen_erase : rest.length = (ys.erase x).length := by
        rw [List.length_erase_of_mem hx_in_ys]; simp at hlen; omega
      have hsub_erase : ∀ z ∈ rest, z ∈ ys.erase x := fun z hz => by
        have hzx : z ≠ x := fun heq => hx_not (heq ▸ hz)
        exact (List.mem_erase_of_ne hzx).mpr (hsub z (List.mem_cons_of_mem x hz))
      exact List.mem_cons_of_mem x
        (nodup_subset_eq_length_mem rest (ys.erase x) hrest_nodup hlen_erase hsub_erase y hy_in_erase)

private theorem eval_rd_object_inv {p : Prog}
    (hl_bad : lookupProg p "rd-bad" = some fn_rd_bad)
    (hl_len : lookupProg p "length" = some fn_length)
    (hl_am : lookupProg p "all-members?" = some fn_all_members_p)
    (hl_m : lookupProg p "member?" = some fn_member_p)
    (hl_fk : lookupProg p "field-keys" = some fn_field_keys)
    (lineNo v : Val) (keys : List Val) (w : Val)
    (h : Eval p [("n", lineNo), ("v", v), ("keys", encodeList keys)] fn_rd_object.body (Result.val w)) :
    ∃ kvs : List (Val × Val),
      v = Val.con "JObj" [encodeFields kvs] ∧
      w = encodeFields kvs ∧
      kvs.length = keys.length ∧
      (∀ k ∈ keys, k ∈ kvs.map Prod.fst) := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hl_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ oargs _ hoeq holen hbo =>
    rcases vargs_1_of_len1 holen with ⟨vf, rfl⟩; subst hoeq
    rcases eval_matchE_inv hbo with ⟨vcond, hvcond, hmcond⟩
    cases hmcond with
    | conMiss _ _ _ _ _ _ _ _ hmcond2 =>
      cases hmcond2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hbf =>
        exact False.elim (eval_rd_bad_val_false hl_bad hbf)
      | conMiss _ _ _ _ _ _ _ _ hmcond3 => exact absurd hmcond3 matchClause_nil_false
    | conHit _ _ _ _ _ _ targs _ hteq htlen hbt =>
      rw [vargs_nil_of_len0 htlen] at hteq; subst hteq
      cases eval_var_eq hbt rfl
      rcases eval_and_true_inv hvcond with ⟨hlen_eq, ham⟩
      -- all-members? keys (field-keys fields)
      rcases eval_global_inv ham with ⟨avs, ad, havs, halook, _, habody⟩
      rw [hl_am] at halook; injection halook with had; subst had
      rcases evalList_2_inv havs with ⟨ak, afk, rfl, hak, hafk⟩
      cases eval_var_eq hak rfl
      rcases eval_global_inv hafk with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
      rw [hl_fk] at hflook; injection hflook with hfd; subst hfd
      rcases evalList_1_inv hfvs with ⟨gf, rfl, hgf⟩
      cases eval_var_eq hgf rfl
      rcases eval_field_keys_inv hl_fk w afk hfbody with ⟨kvs, rfl, rfl⟩
      have hsub := eval_all_members_true_inv hl_am hl_m keys (kvs.map Prod.fst) habody
      -- (= (length fields) (length keys))
      rcases eval_int_eq_true_inv hlen_eq with ⟨lf, lk, hlf, hlk, hle⟩
      rcases eval_global_inv hlf with ⟨l1vs, l1d, hl1vs, hl1look, _, hl1body⟩
      rw [hl_len] at hl1look; injection hl1look with hl1d'; subst hl1d'
      rcases evalList_1_inv hl1vs with ⟨gl1, rfl, hgl1⟩
      cases eval_var_eq hgl1 rfl
      rcases eval_length_inv hl_len _ _ hl1body with ⟨fxs, hfxs_eq, hlf_eq⟩
      have hfxs_eq' := encodeList_injective hfxs_eq; subst hfxs_eq'
      injection hlf_eq with hlf_eq'; subst hlf_eq'
      rcases eval_global_inv hlk with ⟨l2vs, l2d, hl2vs, hl2look, _, hl2body⟩
      rw [hl_len] at hl2look; injection hl2look with hl2d'; subst hl2d'
      rcases evalList_1_inv hl2vs with ⟨gl2, rfl, hgl2⟩
      cases eval_var_eq hgl2 rfl
      rcases eval_length_inv hl_len _ _ hl2body with ⟨kxs, hkxs_eq, hlk_eq⟩
      have hkxs_eq' := encodeList_injective hkxs_eq; subst hkxs_eq'
      injection hlk_eq with hlk_eq'; subst hlk_eq'
      have hlen_nat : kvs.length = keys.length := by
        rw [List.length_map] at hle; omega
      exact ⟨kvs, rfl, rfl, hlen_nat, hsub⟩

/-- **O-READ-1 (RD-6): Strict JSON object field validation soundness** directly on
    `Lean4Lisp.Kernel.prog`.
    If `rd-object` returns `w` for a key list with no duplicates (every call site in
    `export.kc` passes pairwise distinct literal keys), then `v = (JObj w)`, `w` has
    the exact same length as `keys`, every required key is present (no missing fields),
    and when `JsonKeysOk v` holds, every field key is in `keys` (no unknown/extra fields
    and no duplicates). -/
theorem O_READ_1_rd_object_sound (lineNo v : Val) (keys : List Val) (w : Val)
    (h : Eval prog [("n", lineNo), ("v", v), ("keys", encodeList keys)] fn_rd_object.body (Result.val w)) :
    ∃ kvs : List (Val × Val),
      v = Val.con "JObj" [encodeFields kvs] ∧
      w = encodeFields kvs ∧
      kvs.length = keys.length ∧
      (∀ k ∈ keys, k ∈ kvs.map Prod.fst) :=
  eval_rd_object_inv lookup_rd_bad lookup_length lookup_all_members_p
    lookup_member_p lookup_field_keys lineNo v keys w h

/-! ### 9. Index tables & record decoders (RD-8, RD-9, RD-10, M-1) -/

def TableWF {p : Prog} (hp : ReadProg p) (P : Val → Prop) (t : Val) : Prop :=
  hp.TableOk t ∧ ∀ i v, hp.tableMap t i = some v → P v

def StateOk {p : Prog} (hp : ReadProg p) (st : Val) : Prop :=
  ∃ fmt ns ls es : Val, ∃ items : List Val,
    st = Val.con "RdState" [fmt, ns, ls, es, encodeList items] ∧
    WFFmt fmt ∧
    TableWF hp WFName ns ∧ TableWF hp WFLevel ls ∧ TableWF hp WFExpr es ∧
    hp.tableMap ns 0 = some (Val.con "Anon" []) ∧
    hp.tableMap ls 0 = some (Val.con "Zero" []) ∧
    (∀ it ∈ items, WFInputItem it)

private theorem eval_rd_key_inv {p : Prog} {i w : Val}
    (h : Eval p [("i", i)] fn_rd_key.body (Result.val w)) :
    w = Val.con "Num" [Val.con "Anon" [], i] := by
  rcases eval_con_inv h with ⟨vs, hvs, hr⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  rcases eval_con_inv h1 with ⟨avs, havs, haeq⟩
  rw [evalList_nil_inv havs] at haeq; injection haeq with haeq'; subst haeq'
  cases eval_var_eq h2 rfl
  injection hr with hw

private theorem eval_rd_index_inv {p : Prog}
    (hl_bad : lookupProg p "rd-bad" = some fn_rd_bad)
    (lineNo v w : Val)
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_index.body (Result.val w)) :
    ∃ i : Int, v = Val.con "JInt" [Val.int i] ∧ 0 ≤ i ∧ w = Val.int i := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hl_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ iargs _ hieq hilen hbi =>
    rcases vargs_1_of_len1 hilen with ⟨vi, rfl⟩; subst hieq
    rcases eval_matchE_inv hbi with ⟨vlt, hvlt, hmlt⟩
    rcases eval_int_lt_inv hvlt with ⟨a, b, ha, hb, hvlt_eq⟩
    cases eval_var_eq ha rfl
    cases eval_int_eq hb
    subst hvlt_eq
    cases hd : decide (a < 0) with
    | true =>
      rw [hd] at hmlt
      exact False.elim (eval_rd_bad_val_false hl_bad (matchClause_con_hit rfl hmlt))
    | false =>
      rw [hd] at hmlt
      have hmf := matchClause_con_miss (by decide) hmlt
      have hbf := matchClause_con_hit rfl hmf
      cases eval_var_eq hbf rfl
      have hge : 0 ≤ a := by have := of_decide_eq_false hd; omega
      exact ⟨a, rfl, hge, rfl⟩

private theorem eval_rd_index_bad_abort {p : Prog}
    (hl_bad : lookupProg p "rd-bad" = some fn_rd_bad)
    (lineNo v : Val) (hbad : ∀ i : Int, 0 ≤ i → v ≠ Val.con "JInt" [Val.int i])
    (r : Result) (h : Eval p [("n", lineNo), ("v", v)] fn_rd_index.body r) :
    ∃ pv, r = Result.abort (Val.con "Malformed" []) pv := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact eval_rd_bad_abort hl_bad (matchClause_default_inv hm_def)
  | conHit _ _ _ _ _ _ iargs _ hieq hilen hbi =>
    rcases vargs_1_of_len1 hilen with ⟨vi, rfl⟩; subst hieq
    rcases eval_matchE_inv hbi with ⟨vlt, hvlt, hmlt⟩
    rcases eval_int_lt_inv hvlt with ⟨a, b, ha, hb, hvlt_eq⟩
    cases eval_var_eq ha rfl
    cases eval_int_eq hb
    subst hvlt_eq
    cases hd : decide (a < 0) with
    | true =>
      rw [hd] at hmlt
      exact eval_rd_bad_abort hl_bad (matchClause_con_hit rfl hmlt)
    | false =>
      have hge : 0 ≤ a := by have := of_decide_eq_false hd; omega
      exact False.elim (hbad a hge rfl)

private theorem eval_rd_define_inv {p : Prog} (hp : ReadProg p) {P : Val → Prop}
    (lineNo t idx x t' : Val) (ht : TableWF hp P t) (hx : P x)
    (h : Eval p [("n", lineNo), ("t", t), ("index", idx), ("x", x)] fn_rd_define.body (Result.val t')) :
    ∃ i : Int, idx = Val.con "JInt" [Val.int i] ∧ 0 ≤ i ∧ hp.tableMap t i = none ∧
      TableWF hp P t' ∧ hp.tableMap t' i = some x ∧
      (∀ j, j ≠ i → hp.tableMap t' j = hp.tableMap t j) := by
  rcases eval_letE_inv h with ⟨vi, hvi, hbody⟩
  rcases eval_global_inv hvi with ⟨ivs, id, hivs, hilook, _, hibody⟩
  rw [hp.l_rd_index] at hilook; injection hilook with hid; subst hid
  rcases evalList_2_inv hivs with ⟨in_, iidx, rfl, hin_, hiidx⟩
  cases eval_var_eq hin_ rfl; cases eval_var_eq hiidx rfl
  rcases eval_rd_index_inv hp.l_rd_bad lineNo idx vi hibody with ⟨i, rfl, hi_ge, rfl⟩
  rcases eval_matchE_inv hbody with ⟨vlu, hvlu, hmlu⟩
  rcases eval_global_inv hvlu with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [hp.l_tree_lookup] at hllook; injection hllook with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨lt, lk, rfl, hlt, hlk⟩
  cases eval_var_eq hlt rfl
  rcases eval_global_inv hlk with ⟨kvs, kd, hkvs, hklook, _, hkbody⟩
  rw [hp.l_rd_key] at hklook; injection hklook with hkd; subst hkd
  rcases evalList_1_inv hkvs with ⟨ki, rfl, hki⟩
  cases eval_var_eq hki rfl
  have hkeq := eval_rd_key_inv hkbody; subst hkeq
  have hlu_eq := hp.tree_lookup_sound t i vlu ht.1 hi_ge hlbody
  subst hlu_eq
  cases hmap : hp.tableMap t i with
  | some old =>
    rw [hmap] at hmlu
    have hb := matchClause_con_hit (vargs := [old]) rfl hmlu
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hb)
  | none =>
    rw [hmap] at hmlu
    have hm2 := matchClause_con_miss (by decide) hmlu
    have hb := matchClause_con_hit rfl hm2
    rcases eval_global_inv hb with ⟨insvs, insd, hinsvs, hinslook, _, hinsbody⟩
    rw [hp.l_tree_insert] at hinslook; injection hinslook with hinsd'; subst hinsd'
    rcases evalList_3_inv hinsvs with ⟨it, ik, ix, rfl, hit, hik, hix⟩
    cases eval_var_eq hit rfl; cases eval_var_eq hix rfl
    rcases eval_global_inv hik with ⟨k2vs, k2d, hk2vs, hk2look, _, hk2body⟩
    rw [hp.l_rd_key] at hk2look; injection hk2look with hk2d'; subst hk2d'
    rcases evalList_1_inv hk2vs with ⟨k2i, rfl, hk2i⟩
    cases eval_var_eq hk2i rfl
    have hk2eq := eval_rd_key_inv hk2body; subst hk2eq
    rcases hp.tree_insert_sound t i x t' ht.1 hi_ge hmap hinsbody with ⟨hok', hmap_i, hmap_other⟩
    refine ⟨i, rfl, hi_ge, hmap, ⟨hok', ?_⟩, hmap_i, hmap_other⟩
    intro j v hj
    by_cases hji : j = i
    · subst hji; rw [hmap_i] at hj; injection hj with hv; subst hv; exact hx
    · rw [hmap_other j hji] at hj; exact ht.2 j v hj

private theorem eval_rd_define_dup_abort {p : Prog} (hp : ReadProg p)
    (lineNo t x old : Val) (i : Int) (ht : hp.TableOk t) (hi : 0 ≤ i)
    (hdup : hp.tableMap t i = some old) (r : Result)
    (h : Eval p [("n", lineNo), ("t", t), ("index", Val.con "JInt" [Val.int i]), ("x", x)]
      fn_rd_define.body r) :
    ∃ pv, r = Result.abort (Val.con "Malformed" []) pv := by
  rcases eval_letE_inv h with ⟨vi, hvi, hbody⟩
  rcases eval_global_inv hvi with ⟨ivs, id, hivs, hilook, _, hibody⟩
  rw [hp.l_rd_index] at hilook; injection hilook with hid; subst hid
  rcases evalList_2_inv hivs with ⟨in_, iidx, rfl, hin_, hiidx⟩
  cases eval_var_eq hin_ rfl; cases eval_var_eq hiidx rfl
  rcases eval_rd_index_inv hp.l_rd_bad lineNo _ vi hibody with ⟨i', hi'eq, _, rfl⟩
  injection hi'eq with _ hi'a; injection hi'a with hi'b; injection hi'b with hi'c; subst hi'c
  rcases eval_matchE_inv hbody with ⟨vlu, hvlu, hmlu⟩
  rcases eval_global_inv hvlu with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [hp.l_tree_lookup] at hllook; injection hllook with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨lt, lk, rfl, hlt, hlk⟩
  cases eval_var_eq hlt rfl
  rcases eval_global_inv hlk with ⟨kvs, kd, hkvs, hklook, _, hkbody⟩
  rw [hp.l_rd_key] at hklook; injection hklook with hkd; subst hkd
  rcases evalList_1_inv hkvs with ⟨ki, rfl, hki⟩
  cases eval_var_eq hki rfl
  have hkeq := eval_rd_key_inv hkbody; subst hkeq
  have hlu_eq := hp.tree_lookup_sound t i vlu ht hi hlbody
  rw [hdup] at hlu_eq; subst hlu_eq
  exact eval_rd_bad_abort hp.l_rd_bad (matchClause_con_hit (vargs := [old]) rfl hmlu)

private theorem eval_rd_ref_inv {p : Prog} (hp : ReadProg p) {P : Val → Prop}
    (lineNo t v x : Val) (ht : TableWF hp P t)
    (h : Eval p [("n", lineNo), ("t", t), ("v", v)] fn_rd_ref.body (Result.val x)) :
    ∃ i : Int, v = Val.con "JInt" [Val.int i] ∧ 0 ≤ i ∧ hp.tableMap t i = some x ∧ P x := by
  rcases eval_letE_inv h with ⟨vi, hvi, hbody⟩
  rcases eval_global_inv hvi with ⟨ivs, id, hivs, hilook, _, hibody⟩
  rw [hp.l_rd_index] at hilook; injection hilook with hid; subst hid
  rcases evalList_2_inv hivs with ⟨in_, iv, rfl, hin_, hiv⟩
  cases eval_var_eq hin_ rfl; cases eval_var_eq hiv rfl
  rcases eval_rd_index_inv hp.l_rd_bad lineNo v vi hibody with ⟨i, rfl, hi_ge, rfl⟩
  rcases eval_matchE_inv hbody with ⟨vlu, hvlu, hmlu⟩
  rcases eval_global_inv hvlu with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [hp.l_tree_lookup] at hllook; injection hllook with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨lt, lk, rfl, hlt, hlk⟩
  cases eval_var_eq hlt rfl
  rcases eval_global_inv hlk with ⟨kvs, kd, hkvs, hklook, _, hkbody⟩
  rw [hp.l_rd_key] at hklook; injection hklook with hkd; subst hkd
  rcases evalList_1_inv hkvs with ⟨ki, rfl, hki⟩
  cases eval_var_eq hki rfl
  have hkeq := eval_rd_key_inv hkbody; subst hkeq
  have hlu_eq := hp.tree_lookup_sound t i vlu ht.1 hi_ge hlbody
  subst hlu_eq
  cases hmap : hp.tableMap t i with
  | none =>
    rw [hmap] at hmlu
    have hm2 := matchClause_con_miss (by decide) hmlu
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_con_hit rfl hm2))
  | some y =>
    rw [hmap] at hmlu
    have hb := matchClause_con_hit (vargs := [y]) rfl hmlu
    cases eval_var_eq hb rfl
    exact ⟨i, rfl, hi_ge, hmap, ht.2 i x hmap⟩

private theorem eval_rd_ref_undef_abort {p : Prog} (hp : ReadProg p)
    (lineNo t : Val) (i : Int) (ht : hp.TableOk t) (hi : 0 ≤ i)
    (hundef : hp.tableMap t i = none) (r : Result)
    (h : Eval p [("n", lineNo), ("t", t), ("v", Val.con "JInt" [Val.int i])] fn_rd_ref.body r) :
    ∃ pv, r = Result.abort (Val.con "Malformed" []) pv := by
  rcases eval_letE_inv h with ⟨vi, hvi, hbody⟩
  rcases eval_global_inv hvi with ⟨ivs, id, hivs, hilook, _, hibody⟩
  rw [hp.l_rd_index] at hilook; injection hilook with hid; subst hid
  rcases evalList_2_inv hivs with ⟨in_, iv, rfl, hin_, hiv⟩
  cases eval_var_eq hin_ rfl; cases eval_var_eq hiv rfl
  rcases eval_rd_index_inv hp.l_rd_bad lineNo _ vi hibody with ⟨i', hi'eq, _, rfl⟩
  injection hi'eq with _ hi'a; injection hi'a with hi'b; injection hi'b with hi'c; subst hi'c
  rcases eval_matchE_inv hbody with ⟨vlu, hvlu, hmlu⟩
  rcases eval_global_inv hvlu with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [hp.l_tree_lookup] at hllook; injection hllook with hld; subst hld
  rcases evalList_2_inv hlvs with ⟨lt, lk, rfl, hlt, hlk⟩
  cases eval_var_eq hlt rfl
  rcases eval_global_inv hlk with ⟨kvs, kd, hkvs, hklook, _, hkbody⟩
  rw [hp.l_rd_key] at hklook; injection hklook with hkd; subst hkd
  rcases evalList_1_inv hkvs with ⟨ki, rfl, hki⟩
  cases eval_var_eq hki rfl
  have hkeq := eval_rd_key_inv hkbody; subst hkeq
  have hlu_eq := hp.tree_lookup_sound t i vlu ht hi hlbody
  rw [hundef] at hlu_eq; subst hlu_eq
  have hm2 := matchClause_con_miss (by decide) hmlu
  exact eval_rd_bad_abort hp.l_rd_bad (matchClause_con_hit rfl hm2)

private theorem eval_rd_name_ref_inv {p : Prog} (hp : ReadProg p)
    (lineNo st v x : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_name_ref.body (Result.val x)) :
    WFName x := by
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, _, hns, _, _, _, _, _⟩
  rcases eval_matchE_inv h with ⟨vs, hvs, hm⟩
  cases eval_var_eq hvs rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hm
  rcases eval_global_inv hb with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_ref] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_3_inv hrvs with ⟨rn, rt, rv, rfl, hrn, hrt, hrv⟩
  cases eval_var_eq hrn rfl; cases eval_var_eq hrt rfl; cases eval_var_eq hrv rfl
  rcases eval_rd_ref_inv hp lineNo ns v x hns hrbody with ⟨_, _, _, _, hwf⟩
  exact hwf

private theorem eval_rd_level_ref_inv {p : Prog} (hp : ReadProg p)
    (lineNo st v x : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_level_ref.body (Result.val x)) :
    WFLevel x := by
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, _, _, hls, _, _, _, _⟩
  rcases eval_matchE_inv h with ⟨vs, hvs, hm⟩
  cases eval_var_eq hvs rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hm
  rcases eval_global_inv hb with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_ref] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_3_inv hrvs with ⟨rn, rt, rv, rfl, hrn, hrt, hrv⟩
  cases eval_var_eq hrn rfl; cases eval_var_eq hrt rfl; cases eval_var_eq hrv rfl
  rcases eval_rd_ref_inv hp lineNo ls v x hls hrbody with ⟨_, _, _, _, hwf⟩
  exact hwf

private theorem eval_rd_expr_ref_inv {p : Prog} (hp : ReadProg p)
    (lineNo st v x : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_expr_ref.body (Result.val x)) :
    WFExpr x := by
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, _, _, _, hes, _, _, _⟩
  rcases eval_matchE_inv h with ⟨vs, hvs, hm⟩
  cases eval_var_eq hvs rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hm
  rcases eval_global_inv hb with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_ref] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_3_inv hrvs with ⟨rn, rt, rv, rfl, hrn, hrt, hrv⟩
  cases eval_var_eq hrn rfl; cases eval_var_eq hrt rfl; cases eval_var_eq hrv rfl
  rcases eval_rd_ref_inv hp lineNo es v x hes hrbody with ⟨_, _, _, _, hwf⟩
  exact hwf

/-! ### Field type decoders (RD-7, RD-11, RD-12) -/

private theorem eval_rd_nat_inv {p : Prog} (hp : ReadProg p)
    (lineNo v w : Val)
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_nat.body (Result.val w)) :
    ∃ i : Int, w = Val.int i ∧ 0 ≤ i := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ iargs _ hieq hilen hbi =>
    rcases vargs_1_of_len1 hilen with ⟨vi, rfl⟩; subst hieq
    rcases eval_matchE_inv hbi with ⟨vlt, hvlt, hmlt⟩
    rcases eval_int_lt_inv hvlt with ⟨a, b, ha, hb, hvlt_eq⟩
    cases eval_var_eq ha rfl
    cases eval_int_eq hb
    subst hvlt_eq
    cases hd : decide (a < 0) with
    | true =>
      rw [hd] at hmlt
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_con_hit rfl hmlt))
    | false =>
      rw [hd] at hmlt
      have hmf := matchClause_con_miss (by decide) hmlt
      have hbf := matchClause_con_hit rfl hmf
      cases eval_var_eq hbf rfl
      have hge : 0 ≤ a := by have := of_decide_eq_false hd; omega
      exact ⟨a, rfl, hge⟩

private theorem eval_rd_bool_inv {p : Prog} (hp : ReadProg p)
    (lineNo v w : Val)
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_bool.body (Result.val w)) :
    IsBoolVal w := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hw; exact Or.inl hw
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ _ _ _ _ hb =>
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr with hw; exact Or.inr hw
    | conMiss _ _ _ _ _ _ _ _ hm3 =>
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm3))

private theorem eval_rd_name_refs_inv {p : Prog} (hp : ReadProg p)
    (lineNo st : Val) (hst : StateOk hp st) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_name_refs.body (Result.val w) →
    ∃ xs : List Val, w = encodeList xs ∧ ∀ x ∈ xs, WFName x := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_name_refs.body (Result.val w) →
      ∃ xs : List Val, w = encodeList xs ∧ ∀ x ∈ xs, WFName x from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩
    cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], hw, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        rcases eval_global_inv hc1 with ⟨n1vs, n1d, hn1vs, hn1look, _, hn1body⟩
        rw [hp.l_rd_name_ref] at hn1look; injection hn1look with hn1d'; subst hn1d'
        rcases evalList_3_inv hn1vs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
        have hc1_wf := eval_rd_name_ref_inv hp lineNo st vv c1 hst hn1body
        rcases eval_global_inv hc2 with ⟨n2vs, n2d, hn2vs, hn2look, _, hn2body⟩
        rw [hp.l_rd_name_refs] at hn2look; injection hn2look with hn2d'; subst hn2d'
        rcases evalList_3_inv hn2vs with ⟨gn2, gst2, gr2, rfl, hgn2, hgst2, hgr2⟩
        cases eval_var_eq hgn2 rfl; cases eval_var_eq hgst2 rfl; cases eval_var_eq hgr2 rfl
        have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
        rcases ih (sizeOf vrest) hlt vrest rfl c2 hn2body with ⟨xs, rfl, hxs⟩
        injection hceq with hw
        refine ⟨c1 :: xs, hw, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hc1_wf
        · exact hxs x hr
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_names_inv {p : Prog} (hp : ReadProg p)
    (lineNo st v w : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_names.body (Result.val w)) :
    ∃ xs : List Val, w = encodeList xs ∧ ∀ x ∈ xs, WFName x := by
  rcases eval_global_inv h with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_name_refs] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_3_inv hrvs with ⟨gn, gst, garr, rfl, hgn, hgst, _⟩
  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
  exact eval_rd_name_refs_inv hp lineNo st hst garr w hrbody

private theorem eval_rd_level_refs_inv {p : Prog} (hp : ReadProg p)
    (lineNo st : Val) (hst : StateOk hp st) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_level_refs.body (Result.val w) →
    ∃ xs : List Val, w = encodeList xs ∧ ∀ x ∈ xs, WFLevel x := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_level_refs.body (Result.val w) →
      ∃ xs : List Val, w = encodeList xs ∧ ∀ x ∈ xs, WFLevel x from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩
    cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], hw, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        rcases eval_global_inv hc1 with ⟨n1vs, n1d, hn1vs, hn1look, _, hn1body⟩
        rw [hp.l_rd_level_ref] at hn1look; injection hn1look with hn1d'; subst hn1d'
        rcases evalList_3_inv hn1vs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
        have hc1_wf := eval_rd_level_ref_inv hp lineNo st vv c1 hst hn1body
        rcases eval_global_inv hc2 with ⟨n2vs, n2d, hn2vs, hn2look, _, hn2body⟩
        rw [hp.l_rd_level_refs] at hn2look; injection hn2look with hn2d'; subst hn2d'
        rcases evalList_3_inv hn2vs with ⟨gn2, gst2, gr2, rfl, hgn2, hgst2, hgr2⟩
        cases eval_var_eq hgn2 rfl; cases eval_var_eq hgst2 rfl; cases eval_var_eq hgr2 rfl
        have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
        rcases ih (sizeOf vrest) hlt vrest rfl c2 hn2body with ⟨xs, rfl, hxs⟩
        injection hceq with hw
        refine ⟨c1 :: xs, hw, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hc1_wf
        · exact hxs x hr
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_enum_inv {p : Prog} (hp : ReadProg p)
    (lineNo v : Val) (names values : List Val) (w : Val)
    (h : Eval p [("n", lineNo), ("v", v), ("names", encodeList names), ("values", encodeList values)]
      fn_rd_enum.body (Result.val w)) :
    ∃ k : Nat, k < names.length ∧ values[k]? = some w := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ sargs _ hseq hslen hbs =>
    rcases vargs_1_of_len1 hslen with ⟨vcs, rfl⟩; subst hseq
    rcases eval_matchE_inv hbs with ⟨vpos, hvpos, hmpos⟩
    rcases eval_global_inv hvpos with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
    rw [hp.l_position] at hplook; injection hplook with hpd; subst hpd
    rcases evalList_2_inv hpvs with ⟨px, pxs, rfl, hpx, hpxs⟩
    cases eval_var_eq hpx rfl; cases eval_var_eq hpxs rfl
    rcases eval_global_inv hpbody with ⟨pfvs, pfd, hpfvs, hpflook, _, hpfbody⟩
    rw [hp.l_position_from] at hpflook; injection hpflook with hpfd; subst hpfd
    rcases evalList_3_inv hpfvs with ⟨pfx, pfxs, pfi, rfl, hpfx, hpfxs, hpfi⟩
    cases eval_var_eq hpfx rfl; cases eval_var_eq hpfxs rfl
    have hpfi' := eval_int_inv hpfi; injection hpfi' with hpfi''; subst hpfi''
    rcases eval_position_from_inv hp.l_position_from vcs names 0 vpos hpfbody with ⟨rfl, _⟩ | ⟨k, hk, _, rfl⟩
    · have hmpos2 := matchClause_con_miss (by decide) hmpos
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_con_hit rfl hmpos2))
    · have hbsome := matchClause_con_hit (vargs := [Val.int (0 + k)]) rfl hmpos
      rcases eval_global_inv hbsome with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [hp.l_nth] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_2_inv hnvs with ⟨nxs, ni, rfl, hnxs, hni⟩
      cases eval_var_eq hnxs rfl; cases eval_var_eq hni rfl
      have h0k : (0 : Int) + (k : Int) = (k : Int) := by omega
      rw [h0k] at hnbody
      exact ⟨k, hk, eval_nth_inv hp.l_nth values k w hnbody⟩

private theorem eval_rd_nat_string_inv {p : Prog} (hp : ReadProg p)
    (lineNo v w : Val)
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_nat_string.body (Result.val w)) :
    ∃ i : Int, w = Val.int i ∧ 0 ≤ i := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ sargs _ hseq hslen hbs =>
    rcases vargs_1_of_len1 hslen with ⟨vcs, rfl⟩; subst hseq
    rcases eval_letE_inv hbs with ⟨vk, hvk, hcond1⟩
    rcases eval_global_inv hvk with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_length] at hllook; injection hllook with hld; subst hld
    rcases evalList_1_inv hlvs with ⟨gl, rfl, hgl⟩
    cases eval_var_eq hgl rfl
    rcases eval_matchE_inv hcond1 with ⟨vnot, hvnot, hmnot⟩
    cases hmnot with
    | conHit _ _ _ _ _ _ _ _ _ _ hbt =>
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hbt)
    | conMiss _ _ _ _ _ _ _ _ hmnot2 =>
      cases hmnot2 with
      | conMiss _ _ _ _ _ _ _ _ hmnot3 => exact absurd hmnot3 matchClause_nil_false
      | conHit _ _ _ _ _ _ fargs _ hfeq hflen hbf =>
        rw [vargs_nil_of_len0 hflen] at hfeq; subst hfeq
        rcases eval_global_inv hvnot with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
        rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
        rcases evalList_1_inv hnvs with ⟨vdig, rfl, hvdig⟩
        rcases eval_not_inv hnbody with ⟨rfl, _⟩ | ⟨_, hne⟩
        · rcases eval_global_inv hvdig with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
          rw [hp.l_digits_p] at hdlook; injection hdlook with hdd; subst hdd
          rcases evalList_1_inv hdvs with ⟨gd, rfl, hgd⟩
          cases eval_var_eq hgd rfl
          rcases eval_digits_true_inv hp.l_all_digits_p vcs hdbody with ⟨cs, rfl, _, hdig⟩
          rcases eval_length_inv hp.l_length _ vk hlbody with ⟨cvals, hcvals, rfl⟩
          rw [encodeIntList_eq_encodeList] at hcvals
          have := encodeList_injective hcvals; subst this
          rw [List.length_map] at hbf
          rcases eval_matchE_inv hbf with ⟨vlead, _, hmlead⟩
          cases hmlead with
          | conHit _ _ _ _ _ _ _ _ _ _ hbl =>
            exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hbl)
          | conMiss _ _ _ _ _ _ _ _ hmlead2 =>
            cases hmlead2 with
            | conMiss _ _ _ _ _ _ _ _ hmlead3 => exact absurd hmlead3 matchClause_nil_false
            | conHit _ _ _ _ _ _ _ _ _ _ hbelse =>
              rcases eval_global_inv hbelse with ⟨dvvs, dvd, hdvvs, hdvlook, _, hdvbody⟩
              rw [hp.l_digits_value] at hdvlook; injection hdvlook with hdvd'; subst hdvd'
              rcases evalList_2_inv hdvvs with ⟨dvc, dvk, rfl, hdvc, hdvk⟩
              cases eval_var_eq hdvc rfl; cases eval_var_eq hdvk rfl
              have hw := eval_digits_value_inv hp cs w hdvbody
              exact ⟨digitsVal cs, hw, digitsVal_nonneg cs hdig⟩
        · simp at hne

/-! ### Name, level, and expression record decoders -/

private theorem eval_rd_name_record_inv {p : Prog} (hp : ReadProg p)
    (lineNo st idx kind payload st' : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("index", idx), ("kind", kind), ("payload", payload)]
      fn_rd_name_record.body (Result.val st')) :
    StateOk hp st' := by
  rcases eval_letE_inv h with ⟨vx, hvx, hbody⟩
  have hwf_x : WFName vx := by
    rcases eval_matchE_inv hvx with ⟨v1, _, hm1⟩
    cases hm1 with
    | conHit _ _ _ _ _ _ _ _ _ _ hb1 =>
      rcases eval_letE_inv hb1 with ⟨vf, _, hstr⟩
      rcases eval_con_inv hstr with ⟨svs, hsvs, hseq⟩
      rcases evalList_2_inv hsvs with ⟨spre, sstr, rfl, hpre, _⟩
      rcases eval_global_inv hpre with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [hp.l_rd_name_ref] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_3_inv hnvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
      cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
      injection hseq with hvx_eq; subst hvx_eq
      exact WFName.str spre sstr (eval_rd_name_ref_inv hp lineNo st gv spre hst hnbody)
    | conMiss _ _ _ _ _ _ _ _ hm1' =>
      cases hm1' with
      | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
      | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
        rcases eval_matchE_inv hb1f with ⟨v2, _, hm2⟩
        cases hm2 with
        | conHit _ _ _ _ _ _ _ _ _ _ hb2 =>
          rcases eval_letE_inv hb2 with ⟨vf, _, hnum⟩
          rcases eval_con_inv hnum with ⟨nvs, hnvs, hneq⟩
          rcases evalList_2_inv hnvs with ⟨npre, ni, rfl, hpre, hni⟩
          rcases eval_global_inv hpre with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
          rw [hp.l_rd_name_ref] at hplook; injection hplook with hpd; subst hpd
          rcases evalList_3_inv hpvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
          cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
          rcases eval_global_inv hni with ⟨ivs, id, hivs, hilook, _, hibody⟩
          rw [hp.l_rd_nat] at hilook; injection hilook with hid; subst hid
          rcases evalList_2_inv hivs with ⟨gn2, gv2, rfl, hgn2, _⟩
          cases eval_var_eq hgn2 rfl
          rcases eval_rd_nat_inv hp lineNo gv2 ni hibody with ⟨i, rfl, hi_ge⟩
          injection hneq with hvx_eq; subst hvx_eq
          exact WFName.num npre i (eval_rd_name_ref_inv hp lineNo st gv npre hst hpbody) hi_ge
        | conMiss _ _ _ _ _ _ _ _ hm2' =>
          cases hm2' with
          | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
          | conHit _ _ _ _ _ _ _ _ _ _ hb2f =>
            exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hb2f)
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, hfmt, hns, hls, hes, hns0, hls0, hitems⟩
  rcases eval_matchE_inv hbody with ⟨vst, hvst, hmst⟩
  cases eval_var_eq hvst rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hmst
  rcases eval_con_inv hb with ⟨svs, hsvs, hseq⟩
  rcases evalList_5_inv hsvs with ⟨fmt', ns', ls', es', items', rfl, hfmt', hns', hls', hes', hitems'⟩
  cases eval_var_eq hfmt' rfl; cases eval_var_eq hls' rfl; cases eval_var_eq hes' rfl; cases eval_var_eq hitems' rfl
  rcases eval_global_inv hns' with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_rd_define] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_4_inv hdvs with ⟨dn, dt, didx, dx, rfl, hdn, hdt, hdidx, hdx⟩
  cases eval_var_eq hdn rfl; cases eval_var_eq hdt rfl
  cases eval_var_eq hdidx rfl; cases eval_var_eq hdx rfl
  rcases eval_rd_define_inv hp lineNo ns idx vx ns' hns hwf_x hdbody with ⟨i, _, _, hfresh, hns'_wf, _, hother⟩
  have hi_ne_0 : (0 : Int) ≠ i := fun h0 => by subst h0; rw [hns0] at hfresh; cases hfresh
  injection hseq with hst'_eq
  exact ⟨fmt, ns', ls, es, items, hst'_eq, hfmt, hns'_wf, hls, hes, by rw [hother 0 hi_ne_0]; exact hns0, hls0, hitems⟩

private theorem eval_rd_level_pair_inv {p : Prog} (hp : ReadProg p)
    (lineNo st v w : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_level_pair.body (Result.val w)) :
    ∃ a b : Val, w = Val.con "MkPair" [a, b] ∧ WFLevel a ∧ WFLevel b := by
  rcases eval_matchE_inv h with ⟨varr, _, hm1⟩
  cases hm1 with
  | conMiss _ _ _ _ _ _ _ _ hm1_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm1_def))
  | conHit _ _ _ _ _ _ args1 _ heq1 hlen1 hb1 =>
    rcases vargs_2_of_len2 hlen1 with ⟨va, vrest, rfl⟩; subst heq1
    rcases eval_matchE_inv hb1 with ⟨vr, hvr, hm2⟩
    cases eval_var_eq hvr rfl
    cases hm2 with
    | conMiss _ _ _ _ _ _ _ _ hm2_def =>
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm2_def))
    | conHit _ _ _ _ _ _ args2 _ heq2 hlen2 hb2 =>
      rcases vargs_2_of_len2 hlen2 with ⟨vb, vmore, rfl⟩; subst heq2
      rcases eval_matchE_inv hb2 with ⟨vm, hvm, hm3⟩
      cases eval_var_eq hvm rfl
      cases hm3 with
      | conMiss _ _ _ _ _ _ _ _ hm3_def =>
        exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm3_def))
      | conHit _ _ _ _ _ _ args3 _ heq3 hlen3 hb3 =>
        rw [vargs_nil_of_len0 hlen3] at heq3; subst heq3
        rcases eval_con_inv hb3 with ⟨pvs, hpvs, hpeq⟩
        rcases evalList_2_inv hpvs with ⟨la, lb, rfl, hla, hlb⟩
        rcases eval_global_inv hla with ⟨a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
        rw [hp.l_rd_level_ref] at ha1look; injection ha1look with ha1d'; subst ha1d'
        rcases evalList_3_inv ha1vs with ⟨gn1, gst1, ga1, rfl, hgn1, hgst1, hga1⟩
        cases eval_var_eq hgn1 rfl; cases eval_var_eq hgst1 rfl; cases eval_var_eq hga1 rfl
        rcases eval_global_inv hlb with ⟨b1vs, b1d, hb1vs, hb1look, _, hb1body⟩
        rw [hp.l_rd_level_ref] at hb1look; injection hb1look with hb1d'; subst hb1d'
        rcases evalList_3_inv hb1vs with ⟨gn2, gst2, gb1, rfl, hgn2, hgst2, hgb1⟩
        cases eval_var_eq hgn2 rfl; cases eval_var_eq hgst2 rfl; cases eval_var_eq hgb1 rfl
        injection hpeq with hw
        exact ⟨la, lb, hw, eval_rd_level_ref_inv hp lineNo st va la hst ha1body,
          eval_rd_level_ref_inv hp lineNo st vb lb hst hb1body⟩

private theorem eval_rd_level_record_inv {p : Prog} (hp : ReadProg p)
    (lineNo st idx kind payload st' : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("index", idx), ("kind", kind), ("payload", payload)]
      fn_rd_level_record.body (Result.val st')) :
    StateOk hp st' := by
  rcases eval_letE_inv h with ⟨vx, hvx, hbody⟩
  have hwf_x : WFLevel vx := by
    rcases eval_matchE_inv hvx with ⟨v1, _, hm1⟩
    cases hm1 with
    | conHit _ _ _ _ _ _ _ _ _ _ hb1 =>
      rcases eval_con_inv hb1 with ⟨svs, hsvs, hseq⟩
      rcases evalList_1_inv hsvs with ⟨vl, rfl, hvl⟩
      rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [hp.l_rd_level_ref] at hllook; injection hllook with hld; subst hld
      rcases evalList_3_inv hlvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
      cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
      injection hseq with hvx_eq; subst hvx_eq
      exact WFLevel.succ vl (eval_rd_level_ref_inv hp lineNo st gv vl hst hlbody)
    | conMiss _ _ _ _ _ _ _ _ hm1' =>
      cases hm1' with
      | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
      | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
        rcases eval_matchE_inv hb1f with ⟨v2, _, hm2⟩
        cases hm2 with
        | conHit _ _ _ _ _ _ _ _ _ _ hb2 =>
          rcases eval_matchE_inv hb2 with ⟨vp, hvp, hmp⟩
          rcases eval_global_inv hvp with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
          rw [hp.l_rd_level_pair] at hplook; injection hplook with hpd; subst hpd
          rcases evalList_3_inv hpvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
          cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
          rcases eval_rd_level_pair_inv hp lineNo st gv vp hst hpbody with ⟨a, b, rfl, ha, hb⟩
          have hbm := matchClause_con_hit (vargs := [a, b]) rfl hmp
          rcases eval_con_inv hbm with ⟨mvs, hmvs, hmeq⟩
          rcases evalList_2_inv hmvs with ⟨ma, mb, rfl, hma, hmb⟩
          cases eval_var_eq hma rfl; cases eval_var_eq hmb rfl
          injection hmeq with hvx_eq; subst hvx_eq
          exact WFLevel.max a b ha hb
        | conMiss _ _ _ _ _ _ _ _ hm2' =>
          cases hm2' with
          | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
          | conHit _ _ _ _ _ _ _ _ _ _ hb2f =>
            rcases eval_matchE_inv hb2f with ⟨v3, _, hm3⟩
            cases hm3 with
            | conHit _ _ _ _ _ _ _ _ _ _ hb3 =>
              rcases eval_matchE_inv hb3 with ⟨vp, hvp, hmp⟩
              rcases eval_global_inv hvp with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
              rw [hp.l_rd_level_pair] at hplook; injection hplook with hpd; subst hpd
              rcases evalList_3_inv hpvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
              cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
              rcases eval_rd_level_pair_inv hp lineNo st gv vp hst hpbody with ⟨a, b, rfl, ha, hb⟩
              have hbm := matchClause_con_hit (vargs := [a, b]) rfl hmp
              rcases eval_con_inv hbm with ⟨mvs, hmvs, hmeq⟩
              rcases evalList_2_inv hmvs with ⟨ma, mb, rfl, hma, hmb⟩
              cases eval_var_eq hma rfl; cases eval_var_eq hmb rfl
              injection hmeq with hvx_eq; subst hvx_eq
              exact WFLevel.imax a b ha hb
            | conMiss _ _ _ _ _ _ _ _ hm3' =>
              cases hm3' with
              | conMiss _ _ _ _ _ _ _ _ hm3'' => exact absurd hm3'' matchClause_nil_false
              | conHit _ _ _ _ _ _ _ _ _ _ hb3f =>
                rcases eval_matchE_inv hb3f with ⟨v4, _, hm4⟩
                cases hm4 with
                | conHit _ _ _ _ _ _ _ _ _ _ hb4 =>
                  rcases eval_con_inv hb4 with ⟨pvs, hpvs, hpeq⟩
                  rcases evalList_1_inv hpvs with ⟨vn, rfl, hvn⟩
                  rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
                  rw [hp.l_rd_name_ref] at hnlook; injection hnlook with hnd; subst hnd
                  rcases evalList_3_inv hnvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
                  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                  injection hpeq with hvx_eq; subst hvx_eq
                  exact WFLevel.param vn (eval_rd_name_ref_inv hp lineNo st gv vn hst hnbody)
                | conMiss _ _ _ _ _ _ _ _ hm4' =>
                  cases hm4' with
                  | conMiss _ _ _ _ _ _ _ _ hm4'' => exact absurd hm4'' matchClause_nil_false
                  | conHit _ _ _ _ _ _ _ _ _ _ hb4f =>
                    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hb4f)
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, hfmt, hns, hls, hes, hns0, hls0, hitems⟩
  rcases eval_matchE_inv hbody with ⟨vst, hvst, hmst⟩
  cases eval_var_eq hvst rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hmst
  rcases eval_con_inv hb with ⟨svs, hsvs, hseq⟩
  rcases evalList_5_inv hsvs with ⟨fmt', ns', ls', es', items', rfl, hfmt', hns', hls', hes', hitems'⟩
  cases eval_var_eq hfmt' rfl; cases eval_var_eq hns' rfl; cases eval_var_eq hes' rfl; cases eval_var_eq hitems' rfl
  rcases eval_global_inv hls' with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_rd_define] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_4_inv hdvs with ⟨dn, dt, didx, dx, rfl, hdn, hdt, hdidx, hdx⟩
  cases eval_var_eq hdn rfl; cases eval_var_eq hdt rfl
  cases eval_var_eq hdidx rfl; cases eval_var_eq hdx rfl
  rcases eval_rd_define_inv hp lineNo ls idx vx ls' hls hwf_x hdbody with ⟨i, _, _, hfresh, hls'_wf, _, hother⟩
  have hi_ne_0 : (0 : Int) ≠ i := fun h0 => by subst h0; rw [hls0] at hfresh; cases hfresh
  injection hseq with hst'_eq
  exact ⟨fmt, ns, ls', es, items, hst'_eq, hfmt, hns, hls'_wf, hes, hns0, by rw [hother 0 hi_ne_0]; exact hls0, hitems⟩

private theorem eval_rd_binder_inv {p : Prog} (hp : ReadProg p)
    (lineNo st v w : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_binder.body (Result.val w)) :
    ∃ d b : Val, w = Val.con "MkPair" [d, b] ∧ WFExpr d ∧ WFExpr b := by
  rcases eval_letE_inv h with ⟨_, _, h2⟩
  rcases eval_letE_inv h2 with ⟨_, _, h3⟩
  rcases eval_letE_inv h3 with ⟨_, _, h4⟩
  rcases eval_con_inv h4 with ⟨pvs, hpvs, hpeq⟩
  rcases evalList_2_inv hpvs with ⟨vd, vb, rfl, hvd, hvb⟩
  rcases eval_global_inv hvd with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_rd_expr_ref] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_3_inv hdvs with ⟨gn1, gst1, gd1, rfl, hgn1, hgst1, _⟩
  cases eval_var_eq hgn1 rfl; cases eval_var_eq hgst1 rfl
  rcases eval_global_inv hvb with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
  rw [hp.l_rd_expr_ref] at hblook; injection hblook with hbd; subst hbd
  rcases evalList_3_inv hbvs with ⟨gn2, gst2, gb1, rfl, hgn2, hgst2, _⟩
  cases eval_var_eq hgn2 rfl; cases eval_var_eq hgst2 rfl
  injection hpeq with hw
  exact ⟨vd, vb, hw, eval_rd_expr_ref_inv hp lineNo st gd1 vd hst hdbody,
    eval_rd_expr_ref_inv hp lineNo st gb1 vb hst hbbody⟩

private theorem eval_rd_expr_inv {p : Prog} (hp : ReadProg p)
    (lineNo st kind v w : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("kind", kind), ("v", v)] fn_rd_expr.body (Result.val w)) :
    WFExpr w := by
  -- 1. const
  rcases eval_matchE_inv h with ⟨_, _, hm1⟩
  cases hm1 with
  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
    rcases eval_letE_inv hb with ⟨_, _, hcon⟩
    rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨cn, cl, rfl, hcn, hcl⟩
    rcases eval_global_inv hcn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
    rw [hp.l_rd_name_ref] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalList_3_inv hnvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
    cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
    rcases eval_global_inv hcl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_rd_level_refs] at hllook; injection hllook with hld; subst hld
    rcases evalList_3_inv hlvs with ⟨gn2, gst2, gv2, rfl, hgn2, hgst2, _⟩
    cases eval_var_eq hgn2 rfl; cases eval_var_eq hgst2 rfl
    rcases eval_rd_level_refs_inv hp lineNo st hst gv2 cl hlbody with ⟨ls, rfl, hls_wf⟩
    injection hceq with hw; subst hw
    exact WFExpr.const cn ls (eval_rd_name_ref_inv hp lineNo st gv cn hst hnbody) hls_wf
  | conMiss _ _ _ _ _ _ _ _ hm1' =>
    cases hm1' with
    | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
    | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
      -- 2. app
      rcases eval_matchE_inv hb1f with ⟨_, _, hm2⟩
      cases hm2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hb =>
        rcases eval_letE_inv hb with ⟨_, _, hcon⟩
        rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨cf, ca, rfl, hcf, hca⟩
        rcases eval_global_inv hcf with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
        rw [hp.l_rd_expr_ref] at hflook; injection hflook with hfd; subst hfd
        rcases evalList_3_inv hfvs with ⟨gn1, gst1, gv1, rfl, hgn1, hgst1, _⟩
        cases eval_var_eq hgn1 rfl; cases eval_var_eq hgst1 rfl
        rcases eval_global_inv hca with ⟨avs, ad, havs, halook, _, habody⟩
        rw [hp.l_rd_expr_ref] at halook; injection halook with had; subst had
        rcases evalList_3_inv havs with ⟨gn2, gst2, gv2, rfl, hgn2, hgst2, _⟩
        cases eval_var_eq hgn2 rfl; cases eval_var_eq hgst2 rfl
        injection hceq with hw; subst hw
        exact WFExpr.app cf ca (eval_rd_expr_ref_inv hp lineNo st gv1 cf hst hfbody)
          (eval_rd_expr_ref_inv hp lineNo st gv2 ca hst habody)
      | conMiss _ _ _ _ _ _ _ _ hm2' =>
        cases hm2' with
        | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
        | conHit _ _ _ _ _ _ _ _ _ _ hb2f =>
          -- 3. bvar
          rcases eval_matchE_inv hb2f with ⟨_, _, hm3⟩
          cases hm3 with
          | conHit _ _ _ _ _ _ _ _ _ _ hb =>
            rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
            rcases evalList_1_inv hcvs with ⟨vi, rfl, hvi⟩
            rcases eval_global_inv hvi with ⟨ivs, id, hivs, hilook, _, hibody⟩
            rw [hp.l_rd_nat] at hilook; injection hilook with hid; subst hid
            rcases evalList_2_inv hivs with ⟨gn, gv, rfl, hgn, _⟩
            cases eval_var_eq hgn rfl
            rcases eval_rd_nat_inv hp lineNo gv vi hibody with ⟨i, rfl, hi_ge⟩
            injection hceq with hw; subst hw
            exact WFExpr.bvar i hi_ge
          | conMiss _ _ _ _ _ _ _ _ hm3' =>
            cases hm3' with
            | conMiss _ _ _ _ _ _ _ _ hm3'' => exact absurd hm3'' matchClause_nil_false
            | conHit _ _ _ _ _ _ _ _ _ _ hb3f =>
              -- 4. sort
              rcases eval_matchE_inv hb3f with ⟨_, _, hm4⟩
              cases hm4 with
              | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
                rcases evalList_1_inv hcvs with ⟨vl, rfl, hvl⟩
                rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
                rw [hp.l_rd_level_ref] at hllook; injection hllook with hld; subst hld
                rcases evalList_3_inv hlvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
                cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                injection hceq with hw; subst hw
                exact WFExpr.sort vl (eval_rd_level_ref_inv hp lineNo st gv vl hst hlbody)
              | conMiss _ _ _ _ _ _ _ _ hm4' =>
                cases hm4' with
                | conMiss _ _ _ _ _ _ _ _ hm4'' => exact absurd hm4'' matchClause_nil_false
                | conHit _ _ _ _ _ _ _ _ _ _ hb4f =>
                  -- 5. lam
                  rcases eval_matchE_inv hb4f with ⟨_, _, hm5⟩
                  cases hm5 with
                  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                    rcases eval_matchE_inv hb with ⟨vp, hvp, hmp⟩
                    rcases eval_global_inv hvp with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
                    rw [hp.l_rd_binder] at hplook; injection hplook with hpd; subst hpd
                    rcases evalList_3_inv hpvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
                    cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                    rcases eval_rd_binder_inv hp lineNo st gv vp hst hpbody with ⟨d, b, rfl, hd, hbwf⟩
                    have hbm := matchClause_con_hit (vargs := [d, b]) rfl hmp
                    rcases eval_con_inv hbm with ⟨mvs, hmvs, hmeq⟩
                    rcases evalList_2_inv hmvs with ⟨md, mb, rfl, hmd, hmb⟩
                    cases eval_var_eq hmd rfl; cases eval_var_eq hmb rfl
                    injection hmeq with hw; subst hw
                    exact WFExpr.lam d b hd hbwf
                  | conMiss _ _ _ _ _ _ _ _ hm5' =>
                    cases hm5' with
                    | conMiss _ _ _ _ _ _ _ _ hm5'' => exact absurd hm5'' matchClause_nil_false
                    | conHit _ _ _ _ _ _ _ _ _ _ hb5f =>
                      -- 6. forallE
                      rcases eval_matchE_inv hb5f with ⟨_, _, hm6⟩
                      cases hm6 with
                      | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                        rcases eval_matchE_inv hb with ⟨vp, hvp, hmp⟩
                        rcases eval_global_inv hvp with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
                        rw [hp.l_rd_binder] at hplook; injection hplook with hpd; subst hpd
                        rcases evalList_3_inv hpvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
                        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                        rcases eval_rd_binder_inv hp lineNo st gv vp hst hpbody with ⟨d, b, rfl, hd, hbwf⟩
                        have hbm := matchClause_con_hit (vargs := [d, b]) rfl hmp
                        rcases eval_con_inv hbm with ⟨mvs, hmvs, hmeq⟩
                        rcases evalList_2_inv hmvs with ⟨md, mb, rfl, hmd, hmb⟩
                        cases eval_var_eq hmd rfl; cases eval_var_eq hmb rfl
                        injection hmeq with hw; subst hw
                        exact WFExpr.pi d b hd hbwf
                      | conMiss _ _ _ _ _ _ _ _ hm6' =>
                        cases hm6' with
                        | conMiss _ _ _ _ _ _ _ _ hm6'' => exact absurd hm6'' matchClause_nil_false
                        | conHit _ _ _ _ _ _ _ _ _ _ hb6f =>
                          -- 7. letE
                          rcases eval_matchE_inv hb6f with ⟨_, _, hm7⟩
                          cases hm7 with
                          | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                            rcases eval_letE_inv hb with ⟨_, _, hl2⟩
                            rcases eval_letE_inv hl2 with ⟨_, _, hl3⟩
                            rcases eval_letE_inv hl3 with ⟨_, _, hcon⟩
                            rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
                            rcases evalList_3_inv hcvs with ⟨ct, cv, cb, rfl, hct, hcv, hcb⟩
                            rcases eval_global_inv hct with ⟨tvs, td, htvs, htlook, _, htbody⟩
                            rw [hp.l_rd_expr_ref] at htlook; injection htlook with htd; subst htd
                            rcases evalList_3_inv htvs with ⟨gn1, gst1, gv1, rfl, hgn1, hgst1, _⟩
                            cases eval_var_eq hgn1 rfl; cases eval_var_eq hgst1 rfl
                            rcases eval_global_inv hcv with ⟨vvs, vd, hvvs, hvlook, _, hvbody⟩
                            rw [hp.l_rd_expr_ref] at hvlook; injection hvlook with hvd; subst hvd
                            rcases evalList_3_inv hvvs with ⟨gn2, gst2, gv2, rfl, hgn2, hgst2, _⟩
                            cases eval_var_eq hgn2 rfl; cases eval_var_eq hgst2 rfl
                            rcases eval_global_inv hcb with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
                            rw [hp.l_rd_expr_ref] at hblook; injection hblook with hbd; subst hbd
                            rcases evalList_3_inv hbvs with ⟨gn3, gst3, gv3, rfl, hgn3, hgst3, _⟩
                            cases eval_var_eq hgn3 rfl; cases eval_var_eq hgst3 rfl
                            injection hceq with hw; subst hw
                            exact WFExpr.letE ct cv cb
                              (eval_rd_expr_ref_inv hp lineNo st gv1 ct hst htbody)
                              (eval_rd_expr_ref_inv hp lineNo st gv2 cv hst hvbody)
                              (eval_rd_expr_ref_inv hp lineNo st gv3 cb hst hbbody)
                          | conMiss _ _ _ _ _ _ _ _ hm7' =>
                            cases hm7' with
                            | conMiss _ _ _ _ _ _ _ _ hm7'' => exact absurd hm7'' matchClause_nil_false
                            | conHit _ _ _ _ _ _ _ _ _ _ hb7f =>
                              -- 8. proj
                              rcases eval_matchE_inv hb7f with ⟨_, _, hm8⟩
                              cases hm8 with
                              | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                                rcases eval_letE_inv hb with ⟨_, _, hcon⟩
                                rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
                                rcases evalList_3_inv hcvs with ⟨ctn, ci, cs, rfl, hctn, hci, hcs⟩
                                rcases eval_global_inv hctn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
                                rw [hp.l_rd_name_ref] at hnlook; injection hnlook with hnd; subst hnd
                                rcases evalList_3_inv hnvs with ⟨gn1, gst1, gv1, rfl, hgn1, hgst1, _⟩
                                cases eval_var_eq hgn1 rfl; cases eval_var_eq hgst1 rfl
                                rcases eval_global_inv hci with ⟨ivs, id, hivs, hilook, _, hibody⟩
                                rw [hp.l_rd_nat] at hilook; injection hilook with hid; subst hid
                                rcases evalList_2_inv hivs with ⟨gn2, gv2, rfl, hgn2, _⟩
                                cases eval_var_eq hgn2 rfl
                                rcases eval_rd_nat_inv hp lineNo gv2 ci hibody with ⟨i, rfl, hi_ge⟩
                                rcases eval_global_inv hcs with ⟨svs, sd, hsvs, hslook, _, hsbody⟩
                                rw [hp.l_rd_expr_ref] at hslook; injection hslook with hsd; subst hsd
                                rcases evalList_3_inv hsvs with ⟨gn3, gst3, gv3, rfl, hgn3, hgst3, _⟩
                                cases eval_var_eq hgn3 rfl; cases eval_var_eq hgst3 rfl
                                injection hceq with hw; subst hw
                                exact WFExpr.proj ctn i cs
                                  (eval_rd_name_ref_inv hp lineNo st gv1 ctn hst hnbody) hi_ge
                                  (eval_rd_expr_ref_inv hp lineNo st gv3 cs hst hsbody)
                              | conMiss _ _ _ _ _ _ _ _ hm8' =>
                                cases hm8' with
                                | conMiss _ _ _ _ _ _ _ _ hm8'' => exact absurd hm8'' matchClause_nil_false
                                | conHit _ _ _ _ _ _ _ _ _ _ hb8f =>
                                  -- 9. natVal
                                  rcases eval_matchE_inv hb8f with ⟨_, _, hm9⟩
                                  cases hm9 with
                                  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                                    rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
                                    rcases evalList_1_inv hcvs with ⟨vn, rfl, hvn⟩
                                    rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
                                    rw [hp.l_rd_nat_string] at hnlook; injection hnlook with hnd; subst hnd
                                    rcases evalList_2_inv hnvs with ⟨gn, gv, rfl, hgn, _⟩
                                    cases eval_var_eq hgn rfl
                                    rcases eval_rd_nat_string_inv hp lineNo gv vn hnbody with ⟨i, rfl, hi_ge⟩
                                    injection hceq with hw; subst hw
                                    exact WFExpr.natLit i hi_ge
                                  | conMiss _ _ _ _ _ _ _ _ hm9' =>
                                    cases hm9' with
                                    | conMiss _ _ _ _ _ _ _ _ hm9'' => exact absurd hm9'' matchClause_nil_false
                                    | conHit _ _ _ _ _ _ _ _ _ _ hb9f =>
                                      -- 10. strVal
                                      rcases eval_matchE_inv hb9f with ⟨_, _, hm10⟩
                                      cases hm10 with
                                      | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                                        rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
                                        rcases evalList_1_inv hcvs with ⟨vs, rfl, _⟩
                                        injection hceq with hw; subst hw
                                        exact WFExpr.strLit vs
                                      | conMiss _ _ _ _ _ _ _ _ hm10' =>
                                        cases hm10' with
                                        | conMiss _ _ _ _ _ _ _ _ hm10'' => exact absurd hm10'' matchClause_nil_false
                                        | conHit _ _ _ _ _ _ _ _ _ _ hb10f =>
                                          -- 11. byteArrayVal (format 3.2.0)
                                          rcases eval_matchE_inv hb10f with ⟨_, _, hm11⟩
                                          cases hm11 with
                                          | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                                            rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
                                            rcases evalList_1_inv hcvs with ⟨vbs, rfl, _⟩
                                            injection hceq with hw; subst hw
                                            exact WFExpr.byteArrayLit vbs
                                          | conMiss _ _ _ _ _ _ _ _ hm11' =>
                                            cases hm11' with
                                            | conMiss _ _ _ _ _ _ _ _ hm11'' => exact absurd hm11'' matchClause_nil_false
                                            | conHit _ _ _ _ _ _ _ _ _ _ hb11f =>
                                              -- 12. mdata
                                              rcases eval_matchE_inv hb11f with ⟨_, _, hm12⟩
                                              cases hm12 with
                                              | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                                                rcases eval_letE_inv hb with ⟨_, _, hmd⟩
                                                rcases eval_matchE_inv hmd with ⟨_, _, hmmd⟩
                                                cases hmmd with
                                                | conMiss _ _ _ _ _ _ _ _ hmmd_def =>
                                                  exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hmmd_def))
                                                | conHit _ _ _ _ _ _ dargs _ _ hdlen hbmd =>
                                                  rcases vargs_1_of_len1 hdlen with ⟨vdf, rfl⟩
                                                  rcases eval_global_inv hbmd with ⟨evs, ed, hevs, helook, _, hebody⟩
                                                  rw [hp.l_rd_expr_ref] at helook; injection helook with hed; subst hed
                                                  rcases evalList_3_inv hevs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
                                                  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                                                  exact eval_rd_expr_ref_inv hp lineNo st gv w hst hebody
                                              | conMiss _ _ _ _ _ _ _ _ hm12' =>
                                                cases hm12' with
                                                | conMiss _ _ _ _ _ _ _ _ hm12'' => exact absurd hm12'' matchClause_nil_false
                                                | conHit _ _ _ _ _ _ _ _ _ _ hb12f =>
                                                  exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hb12f)

private theorem eval_rd_expr_record_inv {p : Prog} (hp : ReadProg p)
    (lineNo st idx kind payload st' : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("index", idx), ("kind", kind), ("payload", payload)]
      fn_rd_expr_record.body (Result.val st')) :
    StateOk hp st' := by
  rcases eval_letE_inv h with ⟨vx, hvx, hbody⟩
  rcases eval_global_inv hvx with ⟨evs, ed, hevs, helook, _, hebody⟩
  rw [hp.l_rd_expr] at helook; injection helook with hed; subst hed
  rcases evalList_4_inv hevs with ⟨gn, gst, gk, gv, rfl, hgn, hgst, hgk, hgv⟩
  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
  cases eval_var_eq hgk rfl; cases eval_var_eq hgv rfl
  have hwf_x := eval_rd_expr_inv hp lineNo st kind payload vx hst hebody
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, hfmt, hns, hls, hes, hns0, hls0, hitems⟩
  rcases eval_matchE_inv hbody with ⟨vst, hvst, hmst⟩
  cases eval_var_eq hvst rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hmst
  rcases eval_con_inv hb with ⟨svs, hsvs, hseq⟩
  rcases evalList_5_inv hsvs with ⟨fmt', ns', ls', es', items', rfl, hfmt', hns', hls', hes', hitems'⟩
  cases eval_var_eq hfmt' rfl; cases eval_var_eq hns' rfl; cases eval_var_eq hls' rfl; cases eval_var_eq hitems' rfl
  rcases eval_global_inv hes' with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_rd_define] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_4_inv hdvs with ⟨dn, dt, didx, dx, rfl, hdn, hdt, hdidx, hdx⟩
  cases eval_var_eq hdn rfl; cases eval_var_eq hdt rfl
  cases eval_var_eq hdidx rfl; cases eval_var_eq hdx rfl
  rcases eval_rd_define_inv hp lineNo es idx vx es' hes hwf_x hdbody with ⟨_, _, _, _, hes'_wf, _, _⟩
  injection hseq with hst'_eq
  exact ⟨fmt, ns, ls, es', items, hst'_eq, hfmt, hns, hls, hes'_wf, hns0, hls0, hitems⟩

/-- **O-READ-1 (RD-8, RD-9, RD-10, M-1): Index table soundness.**
    1. `rd-define` requires a non-negative fresh integer index, rejects duplicates
       with `(Malformed)`, and extends the table monotonically while preserving `TableWF`.
    2. `rd-ref` resolves only to an already-defined non-negative index (no forward
       references), aborting with `(Malformed)` on undefined or invalid indices.
    3. `rd-name-record`, `rd-level-record`, and `rd-expr-record` preserve `StateOk`
       (ENC-1 names, ENC-2 levels, ENC-3 expressions). -/
theorem O_READ_1_index_tables_sound {p : Prog} (hp : ReadProg p) :
    (∀ lineNo v r, (∀ i : Int, 0 ≤ i → v ≠ Val.con "JInt" [Val.int i]) →
      Eval p [("n", lineNo), ("v", v)] fn_rd_index.body r →
      ∃ pv, r = Result.abort (Val.con "Malformed" []) pv) ∧
    (∀ (P : Val → Prop) lineNo t idx x t', TableWF hp P t → P x →
      Eval p [("n", lineNo), ("t", t), ("index", idx), ("x", x)] fn_rd_define.body (Result.val t') →
      ∃ i : Int, idx = Val.con "JInt" [Val.int i] ∧ 0 ≤ i ∧ hp.tableMap t i = none ∧
        TableWF hp P t' ∧ hp.tableMap t' i = some x ∧
        (∀ j, j ≠ i → hp.tableMap t' j = hp.tableMap t j)) ∧
    (∀ lineNo t x old (i : Int) r, hp.TableOk t → 0 ≤ i → hp.tableMap t i = some old →
      Eval p [("n", lineNo), ("t", t), ("index", Val.con "JInt" [Val.int i]), ("x", x)]
        fn_rd_define.body r →
      ∃ pv, r = Result.abort (Val.con "Malformed" []) pv) ∧
    (∀ (P : Val → Prop) lineNo t v x, TableWF hp P t →
      Eval p [("n", lineNo), ("t", t), ("v", v)] fn_rd_ref.body (Result.val x) →
      ∃ i : Int, v = Val.con "JInt" [Val.int i] ∧ 0 ≤ i ∧ hp.tableMap t i = some x ∧ P x) ∧
    (∀ lineNo t (i : Int) r, hp.TableOk t → 0 ≤ i → hp.tableMap t i = none →
      Eval p [("n", lineNo), ("t", t), ("v", Val.con "JInt" [Val.int i])] fn_rd_ref.body r →
      ∃ pv, r = Result.abort (Val.con "Malformed" []) pv) ∧
    (∀ lineNo st idx kind payload st', StateOk hp st →
      (Eval p [("n", lineNo), ("st", st), ("index", idx), ("kind", kind), ("payload", payload)]
        fn_rd_name_record.body (Result.val st') → StateOk hp st') ∧
      (Eval p [("n", lineNo), ("st", st), ("index", idx), ("kind", kind), ("payload", payload)]
        fn_rd_level_record.body (Result.val st') → StateOk hp st') ∧
      (Eval p [("n", lineNo), ("st", st), ("index", idx), ("kind", kind), ("payload", payload)]
        fn_rd_expr_record.body (Result.val st') → StateOk hp st')) :=
  ⟨fun lineNo v r hbad h => eval_rd_index_bad_abort hp.l_rd_bad lineNo v hbad r h,
   fun _ lineNo t idx x t' ht hx h => eval_rd_define_inv hp lineNo t idx x t' ht hx h,
   fun lineNo t x old i r ht hi hdup h => eval_rd_define_dup_abort hp lineNo t x old i ht hi hdup r h,
   fun _ lineNo t v x ht h => eval_rd_ref_inv hp lineNo t v x ht h,
   fun lineNo t i r ht hi hundef h => eval_rd_ref_undef_abort hp lineNo t i ht hi hundef r h,
   fun lineNo st idx kind payload st' hst =>
     ⟨eval_rd_name_record_inv hp lineNo st idx kind payload st' hst,
      eval_rd_level_record_inv hp lineNo st idx kind payload st' hst,
      eval_rd_expr_record_inv hp lineNo st idx kind payload st' hst⟩⟩

/-! ### 10. Declaration decoders, `rd-record`, and `read-lines` left-fold -/

private theorem eval_rd_hints_inv {p : Prog} (hp : ReadProg p)
    (lineNo v w : Val)
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_hints.body (Result.val w)) :
    WFHint w := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conHit _ _ _ _ _ _ sargs _ hseq hslen hbs =>
    rcases vargs_1_of_len1 hslen with ⟨vcs, rfl⟩; subst hseq
    rcases eval_global_inv hbs with ⟨evs, ed, hevs, helook, _, hebody⟩
    rw [hp.l_rd_enum] at helook; injection helook with hed; subst hed
    rcases evalList_4_inv hevs with ⟨en, ev, enames, evals, rfl, hen, hev, _, hevals⟩
    cases eval_var_eq hen rfl; cases eval_var_eq hev rfl
    -- evals = (list (HintOpaque) (HintAbbrev))
    rcases eval_con_inv hevals with ⟨c1, hc1, hr1⟩
    rcases evalList_2_inv hc1 with ⟨h1, t1, rfl, hh1, ht1⟩
    rcases eval_con_inv hh1 with ⟨o1, ho1, hro1⟩
    rw [evalList_nil_inv ho1] at hro1; injection hro1 with ho1'; subst ho1'
    rcases eval_con_inv ht1 with ⟨c2, hc2, hr2⟩
    rcases evalList_2_inv hc2 with ⟨h2, t2, rfl, hh2, ht2⟩
    rcases eval_con_inv hh2 with ⟨a1, ha1, hra1⟩
    rw [evalList_nil_inv ha1] at hra1; injection hra1 with ha1'; subst ha1'
    rcases eval_con_inv ht2 with ⟨n1, hn1, hrn1⟩
    rw [evalList_nil_inv hn1] at hrn1; injection hrn1 with hrn1'; subst hrn1'
    injection hr2 with ht1_eq; subst ht1_eq
    injection hr1 with hevals_eq; subst hevals_eq
    -- Invert rd-enum on names (a 2-element list) and values = [HintOpaque, HintAbbrev]
    rcases eval_matchE_inv hebody with ⟨_, _, hme⟩
    cases hme with
    | conMiss _ _ _ _ _ _ _ _ hme_def =>
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hme_def))
    | conHit _ _ _ _ _ _ sargs2 _ _ hslen2 hbse =>
      rcases vargs_1_of_len1 hslen2 with ⟨vcs2, rfl⟩
      rcases eval_matchE_inv hbse with ⟨vpos, _, hmpos⟩
      cases hmpos with
      | conHit _ _ _ _ _ _ pargs _ hpeq hplen hbpos =>
        rcases vargs_1_of_len1 hplen with ⟨vi, rfl⟩; subst hpeq
        rcases eval_global_inv hbpos with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
        rw [hp.l_nth] at hnlook; injection hnlook with hnd; subst hnd
        rcases evalList_2_inv hnvs with ⟨nxs, ni, rfl, hnxs, hni⟩
        cases eval_var_eq hnxs rfl; cases eval_var_eq hni rfl
        -- nth [HintOpaque, HintAbbrev] vi ⇓ val w
        rcases eval_matchE_inv hnbody with ⟨vxs, hvxs, hmxs⟩
        cases eval_var_eq hvxs rfl
        have hb0 := matchClause_con_hit (vargs := [Val.con "HintOpaque" [], encodeList [Val.con "HintAbbrev" []]]) rfl hmxs
        rcases eval_matchE_inv hb0 with ⟨_, _, hm0⟩
        cases hm0 with
        | conHit _ _ _ _ _ _ _ _ _ _ hbt0 =>
          cases eval_var_eq hbt0 rfl; exact WFHint.opaque
        | conMiss _ _ _ _ _ _ _ _ hm0' =>
          cases hm0' with
          | conMiss _ _ _ _ _ _ _ _ hm0'' => exact absurd hm0'' matchClause_nil_false
          | conHit _ _ _ _ _ _ _ _ _ _ hbf0 =>
            rcases eval_global_inv hbf0 with ⟨n2vs, n2d, hn2vs, hn2look, _, hn2body⟩
            rw [hp.l_nth] at hn2look; injection hn2look with hn2d'; subst hn2d'
            rcases evalList_2_inv hn2vs with ⟨n2xs, _, rfl, hn2xs, _⟩
            cases eval_var_eq hn2xs rfl
            rcases eval_matchE_inv hn2body with ⟨vxs2, hvxs2, hmxs2⟩
            cases eval_var_eq hvxs2 rfl
            have hb1 := matchClause_con_hit (vargs := [Val.con "HintAbbrev" [], encodeList []]) rfl hmxs2
            rcases eval_matchE_inv hb1 with ⟨_, _, hm1⟩
            cases hm1 with
            | conHit _ _ _ _ _ _ _ _ _ _ hbt1 =>
              cases eval_var_eq hbt1 rfl; exact WFHint.abbrev
            | conMiss _ _ _ _ _ _ _ _ hm1' =>
              cases hm1' with
              | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
              | conHit _ _ _ _ _ _ _ _ _ _ hbf1 =>
                rcases eval_global_inv hbf1 with ⟨n3vs, n3d, hn3vs, hn3look, _, hn3body⟩
                rw [hp.l_nth] at hn3look; injection hn3look with hn3d'; subst hn3d'
                rcases evalList_2_inv hn3vs with ⟨n3xs, _, rfl, hn3xs, _⟩
                cases eval_var_eq hn3xs rfl
                rcases eval_matchE_inv hn3body with ⟨vxs3, hvxs3, hmxs3⟩
                cases eval_var_eq hvxs3 rfl
                exact absurd (matchClause_con_miss (by decide) hmxs3) matchClause_nil_false
      | conMiss _ _ _ _ _ _ _ _ hmpos2 =>
        cases hmpos2 with
        | conHit _ _ _ _ _ _ _ _ _ _ hbn =>
          exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hbn)
        | conMiss _ _ _ _ _ _ _ _ hmpos3 => exact absurd hmpos3 matchClause_nil_false
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    have hb := matchClause_default_inv hm_def
    rcases eval_con_inv hb with ⟨rvs, hrvs, hreq⟩
    rcases evalList_1_inv hrvs with ⟨vh, rfl, hvh⟩
    rcases eval_global_inv hvh with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
    rw [hp.l_rd_nat] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalList_2_inv hnvs with ⟨gn, gv, rfl, hgn, _⟩
    cases eval_var_eq hgn rfl
    rcases eval_rd_nat_inv hp lineNo gv vh hnbody with ⟨i, rfl, hi_ge⟩
    injection hreq with hw; subst hw
    exact WFHint.regular i hi_ge

private theorem eval_nth_mem_inv {p : Prog}
    (hl : lookupProg p "nth" = some fn_nth) :
    ∀ (xs : List Val) (i w : Val),
    Eval p [("xs", encodeList xs), ("i", i)] fn_nth.body (Result.val w) →
    w ∈ xs
  | [], _, _, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    exact absurd (matchClause_con_miss (by decide) hm) matchClause_nil_false
  | x :: rest, i, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩
    cases eval_var_eq hvx rfl
    have hb := matchClause_con_hit (vargs := [x, encodeList rest]) rfl hm
    rcases eval_matchE_inv hb with ⟨_, _, hmeq⟩
    cases hmeq with
    | conHit _ _ _ _ _ _ _ _ _ _ hbt =>
      cases eval_var_eq hbt rfl; exact List.mem_cons_self ..
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false
      | conHit _ _ _ _ _ _ _ _ _ _ hbf =>
        rcases eval_global_inv hbf with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [hl] at hglook; injection hglook with hgd; subst hgd
        rcases evalList_2_inv hgvs with ⟨gr, gi, rfl, hgr, _⟩
        cases eval_var_eq hgr rfl
        exact List.mem_cons_of_mem x (eval_nth_mem_inv hl rest gi w hgbody)

private theorem eval_rd_enum_mem_inv {p : Prog} (hp : ReadProg p)
    (lineNo v names : Val) (values : List Val) (w : Val)
    (h : Eval p [("n", lineNo), ("v", v), ("names", names), ("values", encodeList values)]
      fn_rd_enum.body (Result.val w)) :
    w ∈ values := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ sargs _ _ hslen hbs =>
    rcases vargs_1_of_len1 hslen with ⟨vcs, rfl⟩
    rcases eval_matchE_inv hbs with ⟨_, _, hmpos⟩
    cases hmpos with
    | conHit _ _ _ _ _ _ pargs _ hpeq hplen hbpos =>
      rcases vargs_1_of_len1 hplen with ⟨vi, rfl⟩; subst hpeq
      rcases eval_global_inv hbpos with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [hp.l_nth] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_2_inv hnvs with ⟨nxs, ni, rfl, hnxs, hni⟩
      cases eval_var_eq hnxs rfl; cases eval_var_eq hni rfl
      exact eval_nth_mem_inv hp.l_nth values vi w hnbody
    | conMiss _ _ _ _ _ _ _ _ hmpos2 =>
      cases hmpos2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hbn =>
        exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hbn)
      | conMiss _ _ _ _ _ _ _ _ hmpos3 => exact absurd hmpos3 matchClause_nil_false

private theorem eval_rd_quot_kind_inv {p : Prog} (hp : ReadProg p)
    (lineNo v w : Val)
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_quot_kind.body (Result.val w)) :
    WFQuotKind w := by
  rcases eval_global_inv h with ⟨evs, ed, hevs, helook, _, hebody⟩
  rw [hp.l_rd_enum] at helook; injection helook with hed; subst hed
  rcases evalList_4_inv hevs with ⟨en, ev, enames, evals, rfl, hen, hev, _, hevals⟩
  cases eval_var_eq hen rfl; cases eval_var_eq hev rfl
  rcases eval_con_inv hevals with ⟨c1, hc1, hr1⟩
  rcases evalList_2_inv hc1 with ⟨h1, t1, rfl, hh1, ht1⟩
  rcases eval_con_inv hh1 with ⟨q1, hq1, hrq1⟩; rw [evalList_nil_inv hq1] at hrq1; injection hrq1 with hq1'; subst hq1'
  rcases eval_con_inv ht1 with ⟨c2, hc2, hr2⟩
  rcases evalList_2_inv hc2 with ⟨h2, t2, rfl, hh2, ht2⟩
  rcases eval_con_inv hh2 with ⟨q2, hq2, hrq2⟩; rw [evalList_nil_inv hq2] at hrq2; injection hrq2 with hq2'; subst hq2'
  rcases eval_con_inv ht2 with ⟨c3, hc3, hr3⟩
  rcases evalList_2_inv hc3 with ⟨h3, t3, rfl, hh3, ht3⟩
  rcases eval_con_inv hh3 with ⟨q3, hq3, hrq3⟩; rw [evalList_nil_inv hq3] at hrq3; injection hrq3 with hq3'; subst hq3'
  rcases eval_con_inv ht3 with ⟨c4, hc4, hr4⟩
  rcases evalList_2_inv hc4 with ⟨h4, t4, rfl, hh4, ht4⟩
  rcases eval_con_inv hh4 with ⟨q4, hq4, hrq4⟩; rw [evalList_nil_inv hq4] at hrq4; injection hrq4 with hq4'; subst hq4'
  rcases eval_con_inv ht4 with ⟨n4, hn4, hrn4⟩; rw [evalList_nil_inv hn4] at hrn4; injection hrn4 with hrn4'; subst hrn4'
  injection hr4 with ht3_eq; subst ht3_eq
  injection hr3 with ht2_eq; subst ht2_eq
  injection hr2 with ht1_eq; subst ht1_eq
  injection hr1 with hevals_eq; subst hevals_eq
  have hmem := eval_rd_enum_mem_inv hp lineNo v enames
    [Val.con "QType" [], Val.con "QCtor" [], Val.con "QLift" [], Val.con "QInd" []] w hebody
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  exact hmem

private theorem eval_rd_plain_inv {p : Prog}
    (k name ty oval hint w : Val) (us : List Val)
    (hk : WFDeclKind k) (hname : WFName name) (hus : ∀ u ∈ us, WFName u)
    (hty : WFExpr ty) (hval : oval = Val.con "None" [] ∨ ∃ e, oval = Val.con "Some" [e] ∧ WFExpr e)
    (hhint : WFHint hint)
    (h : Eval p [("kind", k), ("name", name), ("us", encodeList us), ("type", ty),
      ("value", oval), ("hint", hint)] fn_rd_plain.body (Result.val w)) :
    WFInputItem w := by
  rcases eval_con_inv h with ⟨cvs, hcvs, hceq⟩
  rcases evalList_3_inv hcvs with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
  cases eval_var_eq hc1 rfl
  rcases eval_con_inv hc2 with ⟨lvs, hlvs, hleq⟩
  rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
  cases eval_var_eq hl1 rfl
  rcases eval_con_inv hl2 with ⟨nvs, hnvs, hneq⟩
  rw [evalList_nil_inv hnvs] at hneq; injection hneq with hneq'; subst hneq'
  injection hleq with hc2_eq; subst hc2_eq
  rcases eval_con_inv hc3 with ⟨dvs, hdvs, hdeq⟩
  rcases evalList_6_inv hdvs with ⟨d1, d2, d3, d4, d5, d6, rfl, hd1, hd2, hd3, hd4, hd5, hd6⟩
  cases eval_var_eq hd1 rfl; cases eval_var_eq hd2 rfl; cases eval_var_eq hd3 rfl
  cases eval_var_eq hd4 rfl; cases eval_var_eq hd5 rfl; cases eval_var_eq hd6 rfl
  injection hdeq with hc3_eq; subst hc3_eq
  injection hceq with hw; subst hw
  exact WFInputItem.check name _ [name] hname (by simp [hname])
    (WFDecl.plain k name ty oval hint us hk hname hus hty hval hhint)

/-! ### Inductive record decoders -/

private theorem eval_rd_rules_inv {p : Prog} (hp : ReadProg p)
    (lineNo st : Val) (hst : StateOk hp st) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_rules.body (Result.val w) →
    ∃ rs : List Val, w = encodeList rs ∧ ∀ r ∈ rs, WFRuleClaim r := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_rules.body (Result.val w) →
      ∃ rs : List Val, w = encodeList rs ∧ ∀ r ∈ rs, WFRuleClaim r from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩
    cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], hw, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_letE_inv hb with ⟨_, _, hcon⟩
        rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        rcases eval_con_inv hc1 with ⟨rvs, hrvs, hreq⟩
        rcases evalList_3_inv hrvs with ⟨rc, rnf, rrhs, rfl, hrc, hrnf, hrrhs⟩
        rcases eval_global_inv hrc with ⟨g1vs, g1d, hg1vs, hg1look, _, hg1body⟩
        rw [hp.l_rd_name_ref] at hg1look; injection hg1look with hg1d'; subst hg1d'
        rcases evalList_3_inv hg1vs with ⟨gn1, gst1, gv1, rfl, hgn1, hgst1, _⟩
        cases eval_var_eq hgn1 rfl; cases eval_var_eq hgst1 rfl
        rcases eval_global_inv hrnf with ⟨g2vs, g2d, hg2vs, hg2look, _, hg2body⟩
        rw [hp.l_rd_nat] at hg2look; injection hg2look with hg2d'; subst hg2d'
        rcases evalList_2_inv hg2vs with ⟨gn2, gv2, rfl, hgn2, _⟩
        cases eval_var_eq hgn2 rfl
        rcases eval_rd_nat_inv hp lineNo gv2 rnf hg2body with ⟨nf, rfl, hnf_ge⟩
        rcases eval_global_inv hrrhs with ⟨g3vs, g3d, hg3vs, hg3look, _, hg3body⟩
        rw [hp.l_rd_expr_ref] at hg3look; injection hg3look with hg3d'; subst hg3d'
        rcases evalList_3_inv hg3vs with ⟨gn3, gst3, gv3, rfl, hgn3, hgst3, _⟩
        cases eval_var_eq hgn3 rfl; cases eval_var_eq hgst3 rfl
        injection hreq with hc1_eq; subst hc1_eq
        rcases eval_global_inv hc2 with ⟨r2vs, r2d, hr2vs, hr2look, _, hr2body⟩
        rw [hp.l_rd_rules] at hr2look; injection hr2look with hr2d'; subst hr2d'
        rcases evalList_3_inv hr2vs with ⟨gn4, gst4, gr4, rfl, hgn4, hgst4, hgr4⟩
        cases eval_var_eq hgn4 rfl; cases eval_var_eq hgst4 rfl; cases eval_var_eq hgr4 rfl
        have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
        rcases ih (sizeOf vrest) hlt vrest rfl c2 hr2body with ⟨rs, rfl, hrs⟩
        injection hceq with hw
        refine ⟨Val.con "RuleClaim" [rc, Val.int nf, rrhs] :: rs, hw, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact ⟨rc, rrhs, nf, rfl, eval_rd_name_ref_inv hp lineNo st gv1 rc hst hg1body,
            hnf_ge, eval_rd_expr_ref_inv hp lineNo st gv3 rrhs hst hg3body⟩
        · exact hrs r hmem
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private def WFPairClaim (P : Val → Prop) (v : Val) : Prop :=
  ∃ c u : Val, v = Val.con "MkPair" [c, u] ∧ P c ∧ IsBoolVal u

private theorem eval_rd_type_records_inv {p : Prog} (hp : ReadProg p)
    (lineNo st : Val) (hst : StateOk hp st) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_type_records.body (Result.val w) →
    ∃ ts : List Val, w = encodeList ts ∧ ∀ t ∈ ts, WFPairClaim WFTypeClaim t := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_type_records.body (Result.val w) →
      ∃ ts : List Val, w = encodeList ts ∧ ∀ t ∈ ts, WFPairClaim WFTypeClaim t from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩
    cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], hw, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_matchE_inv hb with ⟨_, _, hmfmt⟩
        cases hmfmt with
        | conHit _ _ _ _ _ _ _ _ _ _ hbf32 =>
          -- Format 3.2.0: 15-field inductive type record with IndFlags
          rcases eval_letE_inv hbf32 with ⟨_, _, hcon⟩
          rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
          rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
          rcases eval_con_inv hc1 with ⟨pvs, hpvs, hpeq⟩
          rcases evalList_2_inv hpvs with ⟨vtc, vuns, rfl, hvtc, hvuns⟩
          rcases eval_con_inv hvtc with ⟨tvs, htvs, hteq⟩
          rcases evalList_10_inv htvs with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, rfl,
            ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10⟩
          rcases eval_global_inv ht1 with ⟨_, _, h1vs, h1l, _, h1b⟩
          rw [hp.l_rd_name_ref] at h1l; injection h1l with h1d; subst h1d
          rcases evalList_3_inv h1vs with ⟨gn, gst, gv1, rfl, hgn, hgst, _⟩
          cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
          have ht1_wf := eval_rd_name_ref_inv hp lineNo st gv1 t1 hst h1b
          rcases eval_global_inv ht2 with ⟨_, _, h2vs, h2l, _, h2b⟩
          rw [hp.l_rd_names] at h2l; injection h2l with h2d; subst h2d
          rcases evalList_3_inv h2vs with ⟨gn, gst, gv2, rfl, hgn, hgst, _⟩
          cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
          rcases eval_rd_names_inv hp lineNo st gv2 t2 hst h2b with ⟨us, rfl, hus_wf⟩
          rcases eval_global_inv ht3 with ⟨_, _, h3vs, h3l, _, h3b⟩
          rw [hp.l_rd_expr_ref] at h3l; injection h3l with h3d; subst h3d
          rcases evalList_3_inv h3vs with ⟨gn, gst, gv3, rfl, hgn, hgst, _⟩
          cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
          have ht3_wf := eval_rd_expr_ref_inv hp lineNo st gv3 t3 hst h3b
          rcases eval_global_inv ht4 with ⟨_, _, h4vs, h4l, _, h4b⟩
          rw [hp.l_rd_nat] at h4l; injection h4l with h4d; subst h4d
          rcases evalList_2_inv h4vs with ⟨gn, gv4, rfl, hgn, _⟩
          cases eval_var_eq hgn rfl
          rcases eval_rd_nat_inv hp lineNo gv4 t4 h4b with ⟨np, rfl, hnp_ge⟩
          rcases eval_global_inv ht5 with ⟨_, _, h5vs, h5l, _, h5b⟩
          rw [hp.l_rd_nat] at h5l; injection h5l with h5d; subst h5d
          rcases evalList_2_inv h5vs with ⟨gn, gv5, rfl, hgn, _⟩
          cases eval_var_eq hgn rfl
          rcases eval_rd_nat_inv hp lineNo gv5 t5 h5b with ⟨ni, rfl, hni_ge⟩
          rcases eval_global_inv ht6 with ⟨_, _, h6vs, h6l, _, h6b⟩
          rw [hp.l_rd_names] at h6l; injection h6l with h6d; subst h6d
          rcases evalList_3_inv h6vs with ⟨gn, gst, gv6, rfl, hgn, hgst, _⟩
          cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
          rcases eval_rd_names_inv hp lineNo st gv6 t6 hst h6b with ⟨all, rfl, hall_wf⟩
          rcases eval_global_inv ht7 with ⟨_, _, h7vs, h7l, _, h7b⟩
          rw [hp.l_rd_names] at h7l; injection h7l with h7d; subst h7d
          rcases evalList_3_inv h7vs with ⟨gn, gst, gv7, rfl, hgn, hgst, _⟩
          cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
          rcases eval_rd_names_inv hp lineNo st gv7 t7 hst h7b with ⟨ctors, rfl, hctors_wf⟩
          rcases eval_global_inv ht8 with ⟨_, _, h8vs, h8l, _, h8b⟩
          rw [hp.l_rd_nat] at h8l; injection h8l with h8d; subst h8d
          rcases evalList_2_inv h8vs with ⟨gn, gv8, rfl, hgn, _⟩
          cases eval_var_eq hgn rfl
          rcases eval_rd_nat_inv hp lineNo gv8 t8 h8b with ⟨nn, rfl, hnn_ge⟩
          rcases eval_global_inv ht9 with ⟨_, _, h9vs, h9l, _, h9b⟩
          rw [hp.l_rd_bool] at h9l; injection h9l with h9d; subst h9d
          rcases evalList_2_inv h9vs with ⟨gn, gv9, rfl, hgn, _⟩
          cases eval_var_eq hgn rfl
          have ht9_wf := eval_rd_bool_inv hp lineNo gv9 t9 h9b
          -- t10: IndFlags (5 bools)
          rcases eval_con_inv ht10 with ⟨fvs, hfvs, hfeq⟩
          rcases evalList_5_inv hfvs with ⟨f1, f2, f3, f4, f5, rfl, hf1, hf2, hf3, hf4, hf5⟩
          rcases eval_global_inv hf1 with ⟨_, _, b1vs, b1l, _, b1b⟩
          rw [hp.l_rd_bool] at b1l; injection b1l with b1d; subst b1d
          rcases evalList_2_inv b1vs with ⟨gn, gvb1, rfl, hgn, _⟩; cases eval_var_eq hgn rfl
          have hf1_wf := eval_rd_bool_inv hp lineNo gvb1 f1 b1b
          rcases eval_global_inv hf2 with ⟨_, _, b2vs, b2l, _, b2b⟩
          rw [hp.l_rd_bool] at b2l; injection b2l with b2d; subst b2d
          rcases evalList_2_inv b2vs with ⟨gn, gvb2, rfl, hgn, _⟩; cases eval_var_eq hgn rfl
          have hf2_wf := eval_rd_bool_inv hp lineNo gvb2 f2 b2b
          rcases eval_global_inv hf3 with ⟨_, _, b3vs, b3l, _, b3b⟩
          rw [hp.l_rd_bool] at b3l; injection b3l with b3d; subst b3d
          rcases evalList_2_inv b3vs with ⟨gn, gvb3, rfl, hgn, _⟩; cases eval_var_eq hgn rfl
          have hf3_wf := eval_rd_bool_inv hp lineNo gvb3 f3 b3b
          rcases eval_global_inv hf4 with ⟨_, _, b4vs, b4l, _, b4b⟩
          rw [hp.l_rd_bool] at b4l; injection b4l with b4d; subst b4d
          rcases evalList_2_inv b4vs with ⟨gn, gvb4, rfl, hgn, _⟩; cases eval_var_eq hgn rfl
          have hf4_wf := eval_rd_bool_inv hp lineNo gvb4 f4 b4b
          rcases eval_global_inv hf5 with ⟨_, _, b5vs, b5l, _, b5b⟩
          rw [hp.l_rd_bool] at b5l; injection b5l with b5d; subst b5d
          rcases evalList_2_inv b5vs with ⟨gn, gvb5, rfl, hgn, _⟩; cases eval_var_eq hgn rfl
          have hf5_wf := eval_rd_bool_inv hp lineNo gvb5 f5 b5b
          injection hfeq with ht10_eq; subst ht10_eq
          rcases eval_global_inv hvuns with ⟨_, _, huvs, hul, _, hub⟩
          rw [hp.l_rd_bool] at hul; injection hul with hud; subst hud
          rcases evalList_2_inv huvs with ⟨gn, gvu, rfl, hgn, _⟩
          cases eval_var_eq hgn rfl
          have huns_wf := eval_rd_bool_inv hp lineNo gvu vuns hub
          injection hteq with hvtc_eq; subst hvtc_eq
          injection hpeq with hc1_eq; subst hc1_eq
          rcases eval_global_inv hc2 with ⟨_, _, hrvs, hrl, _, hrb⟩
          rw [hp.l_rd_type_records] at hrl; injection hrl with hrd; subst hrd
          rcases evalList_3_inv hrvs with ⟨gn, gst, gr, rfl, hgn, hgst, hgr⟩
          cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgr rfl
          have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
          rcases ih (sizeOf vrest) hlt vrest rfl c2 hrb with ⟨ts, rfl, hts⟩
          injection hceq with hw
          refine ⟨_ :: ts, hw, fun t ht => ?_⟩
          rcases List.mem_cons.mp ht with rfl | hmem
          · exact ⟨_, vuns, rfl, ⟨t1, t3, t9, _, us, all, ctors, np, ni, nn, rfl,
              ht1_wf, hus_wf, ht3_wf, hnp_ge, hni_ge, hall_wf, hctors_wf, hnn_ge, ht9_wf,
              Or.inr ⟨f1, f2, f3, f4, f5, rfl, hf1_wf, hf2_wf, hf3_wf, hf4_wf, hf5_wf⟩⟩, huns_wf⟩
          · exact hts t hmem
        | conMiss _ _ _ _ _ _ _ _ hmfmt2 =>
          cases hmfmt2 with
          | conMiss _ _ _ _ _ _ _ _ hmfmt3 => exact absurd hmfmt3 matchClause_nil_false
          | conHit _ _ _ _ _ _ _ _ _ _ hbf31 =>
            -- Format 3.1.0: 11-field inductive type record with isReflexive
            rcases eval_letE_inv hbf31 with ⟨_, _, hcon⟩
            rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
            rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
            rcases eval_con_inv hc1 with ⟨pvs, hpvs, hpeq⟩
            rcases evalList_2_inv hpvs with ⟨vtc, vuns, rfl, hvtc, hvuns⟩
            -- TypeClaim (10 args)
            rcases eval_con_inv hvtc with ⟨tvs, htvs, hteq⟩
            rcases evalList_10_inv htvs with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, rfl,
              ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10⟩
            rcases eval_global_inv ht1 with ⟨_, _, h1vs, h1l, _, h1b⟩
            rw [hp.l_rd_name_ref] at h1l; injection h1l with h1d; subst h1d
            rcases evalList_3_inv h1vs with ⟨gn, gst, gv1, rfl, hgn, hgst, _⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
            have ht1_wf := eval_rd_name_ref_inv hp lineNo st gv1 t1 hst h1b
            rcases eval_global_inv ht2 with ⟨_, _, h2vs, h2l, _, h2b⟩
            rw [hp.l_rd_names] at h2l; injection h2l with h2d; subst h2d
            rcases evalList_3_inv h2vs with ⟨gn, gst, gv2, rfl, hgn, hgst, _⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
            rcases eval_rd_names_inv hp lineNo st gv2 t2 hst h2b with ⟨us, rfl, hus_wf⟩
            rcases eval_global_inv ht3 with ⟨_, _, h3vs, h3l, _, h3b⟩
            rw [hp.l_rd_expr_ref] at h3l; injection h3l with h3d; subst h3d
            rcases evalList_3_inv h3vs with ⟨gn, gst, gv3, rfl, hgn, hgst, _⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
            have ht3_wf := eval_rd_expr_ref_inv hp lineNo st gv3 t3 hst h3b
            rcases eval_global_inv ht4 with ⟨_, _, h4vs, h4l, _, h4b⟩
            rw [hp.l_rd_nat] at h4l; injection h4l with h4d; subst h4d
            rcases evalList_2_inv h4vs with ⟨gn, gv4, rfl, hgn, _⟩
            cases eval_var_eq hgn rfl
            rcases eval_rd_nat_inv hp lineNo gv4 t4 h4b with ⟨np, rfl, hnp_ge⟩
            rcases eval_global_inv ht5 with ⟨_, _, h5vs, h5l, _, h5b⟩
            rw [hp.l_rd_nat] at h5l; injection h5l with h5d; subst h5d
            rcases evalList_2_inv h5vs with ⟨gn, gv5, rfl, hgn, _⟩
            cases eval_var_eq hgn rfl
            rcases eval_rd_nat_inv hp lineNo gv5 t5 h5b with ⟨ni, rfl, hni_ge⟩
            rcases eval_global_inv ht6 with ⟨_, _, h6vs, h6l, _, h6b⟩
            rw [hp.l_rd_names] at h6l; injection h6l with h6d; subst h6d
            rcases evalList_3_inv h6vs with ⟨gn, gst, gv6, rfl, hgn, hgst, _⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
            rcases eval_rd_names_inv hp lineNo st gv6 t6 hst h6b with ⟨all, rfl, hall_wf⟩
            rcases eval_global_inv ht7 with ⟨_, _, h7vs, h7l, _, h7b⟩
            rw [hp.l_rd_names] at h7l; injection h7l with h7d; subst h7d
            rcases evalList_3_inv h7vs with ⟨gn, gst, gv7, rfl, hgn, hgst, _⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
            rcases eval_rd_names_inv hp lineNo st gv7 t7 hst h7b with ⟨ctors, rfl, hctors_wf⟩
            rcases eval_global_inv ht8 with ⟨_, _, h8vs, h8l, _, h8b⟩
            rw [hp.l_rd_nat] at h8l; injection h8l with h8d; subst h8d
            rcases evalList_2_inv h8vs with ⟨gn, gv8, rfl, hgn, _⟩
            cases eval_var_eq hgn rfl
            rcases eval_rd_nat_inv hp lineNo gv8 t8 h8b with ⟨nn, rfl, hnn_ge⟩
            rcases eval_global_inv ht9 with ⟨_, _, h9vs, h9l, _, h9b⟩
            rw [hp.l_rd_bool] at h9l; injection h9l with h9d; subst h9d
            rcases evalList_2_inv h9vs with ⟨gn, gv9, rfl, hgn, _⟩
            cases eval_var_eq hgn rfl
            have ht9_wf := eval_rd_bool_inv hp lineNo gv9 t9 h9b
            rcases eval_global_inv ht10 with ⟨_, _, h10vs, h10l, _, h10b⟩
            rw [hp.l_rd_bool] at h10l; injection h10l with h10d; subst h10d
            rcases evalList_2_inv h10vs with ⟨gn, gv10, rfl, hgn, _⟩
            cases eval_var_eq hgn rfl
            have ht10_wf := eval_rd_bool_inv hp lineNo gv10 t10 h10b
            rcases eval_global_inv hvuns with ⟨_, _, huvs, hul, _, hub⟩
            rw [hp.l_rd_bool] at hul; injection hul with hud; subst hud
            rcases evalList_2_inv huvs with ⟨gn, gvu, rfl, hgn, _⟩
            cases eval_var_eq hgn rfl
            have huns_wf := eval_rd_bool_inv hp lineNo gvu vuns hub
            injection hteq with hvtc_eq; subst hvtc_eq
            injection hpeq with hc1_eq; subst hc1_eq
            rcases eval_global_inv hc2 with ⟨_, _, hrvs, hrl, _, hrb⟩
            rw [hp.l_rd_type_records] at hrl; injection hrl with hrd; subst hrd
            rcases evalList_3_inv hrvs with ⟨gn, gst, gr, rfl, hgn, hgst, hgr⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgr rfl
            have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
            rcases ih (sizeOf vrest) hlt vrest rfl c2 hrb with ⟨ts, rfl, hts⟩
            injection hceq with hw
            refine ⟨_ :: ts, hw, fun t ht => ?_⟩
            rcases List.mem_cons.mp ht with rfl | hmem
            · exact ⟨_, vuns, rfl, ⟨t1, t3, t9, t10, us, all, ctors, np, ni, nn, rfl,
                ht1_wf, hus_wf, ht3_wf, hnp_ge, hni_ge, hall_wf, hctors_wf, hnn_ge, ht9_wf,
                Or.inl ht10_wf⟩, huns_wf⟩
            · exact hts t hmem
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_ctor_records_inv {p : Prog} (hp : ReadProg p)
    (lineNo st : Val) (hst : StateOk hp st) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_ctor_records.body (Result.val w) →
    ∃ cs : List Val, w = encodeList cs ∧ ∀ c ∈ cs, WFPairClaim WFCtorClaim c := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_ctor_records.body (Result.val w) →
      ∃ cs : List Val, w = encodeList cs ∧ ∀ c ∈ cs, WFPairClaim WFCtorClaim c from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩
    cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], hw, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_letE_inv hb with ⟨_, _, hcon⟩
        rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        rcases eval_con_inv hc1 with ⟨pvs, hpvs, hpeq⟩
        rcases evalList_2_inv hpvs with ⟨vcc, vuns, rfl, hvcc, hvuns⟩
        rcases eval_con_inv hvcc with ⟨tvs, htvs, hteq⟩
        rcases evalList_7_inv htvs with ⟨t1, t2, t3, t4, t5, t6, t7, rfl,
          ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩
        rcases eval_global_inv ht1 with ⟨_, _, h1vs, h1l, _, h1b⟩
        rw [hp.l_rd_name_ref] at h1l; injection h1l with h1d; subst h1d
        rcases evalList_3_inv h1vs with ⟨gn, gst, gv1, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        have ht1_wf := eval_rd_name_ref_inv hp lineNo st gv1 t1 hst h1b
        rcases eval_global_inv ht2 with ⟨_, _, h2vs, h2l, _, h2b⟩
        rw [hp.l_rd_names] at h2l; injection h2l with h2d; subst h2d
        rcases evalList_3_inv h2vs with ⟨gn, gst, gv2, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        rcases eval_rd_names_inv hp lineNo st gv2 t2 hst h2b with ⟨us, rfl, hus_wf⟩
        rcases eval_global_inv ht3 with ⟨_, _, h3vs, h3l, _, h3b⟩
        rw [hp.l_rd_expr_ref] at h3l; injection h3l with h3d; subst h3d
        rcases evalList_3_inv h3vs with ⟨gn, gst, gv3, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        have ht3_wf := eval_rd_expr_ref_inv hp lineNo st gv3 t3 hst h3b
        rcases eval_global_inv ht4 with ⟨_, _, h4vs, h4l, _, h4b⟩
        rw [hp.l_rd_name_ref] at h4l; injection h4l with h4d; subst h4d
        rcases evalList_3_inv h4vs with ⟨gn, gst, gv4, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        have ht4_wf := eval_rd_name_ref_inv hp lineNo st gv4 t4 hst h4b
        rcases eval_global_inv ht5 with ⟨_, _, h5vs, h5l, _, h5b⟩
        rw [hp.l_rd_nat] at h5l; injection h5l with h5d; subst h5d
        rcases evalList_2_inv h5vs with ⟨gn, gv5, rfl, hgn, _⟩
        cases eval_var_eq hgn rfl
        rcases eval_rd_nat_inv hp lineNo gv5 t5 h5b with ⟨cidx, rfl, hcidx_ge⟩
        rcases eval_global_inv ht6 with ⟨_, _, h6vs, h6l, _, h6b⟩
        rw [hp.l_rd_nat] at h6l; injection h6l with h6d; subst h6d
        rcases evalList_2_inv h6vs with ⟨gn, gv6, rfl, hgn, _⟩
        cases eval_var_eq hgn rfl
        rcases eval_rd_nat_inv hp lineNo gv6 t6 h6b with ⟨np, rfl, hnp_ge⟩
        rcases eval_global_inv ht7 with ⟨_, _, h7vs, h7l, _, h7b⟩
        rw [hp.l_rd_nat] at h7l; injection h7l with h7d; subst h7d
        rcases evalList_2_inv h7vs with ⟨gn, gv7, rfl, hgn, _⟩
        cases eval_var_eq hgn rfl
        rcases eval_rd_nat_inv hp lineNo gv7 t7 h7b with ⟨nf, rfl, hnf_ge⟩
        rcases eval_global_inv hvuns with ⟨_, _, huvs, hul, _, hub⟩
        rw [hp.l_rd_bool] at hul; injection hul with hud; subst hud
        rcases evalList_2_inv huvs with ⟨gn, gvu, rfl, hgn, _⟩
        cases eval_var_eq hgn rfl
        have huns_wf := eval_rd_bool_inv hp lineNo gvu vuns hub
        injection hteq with hvcc_eq; subst hvcc_eq
        injection hpeq with hc1_eq; subst hc1_eq
        rcases eval_global_inv hc2 with ⟨_, _, hrvs, hrl, _, hrb⟩
        rw [hp.l_rd_ctor_records] at hrl; injection hrl with hrd; subst hrd
        rcases evalList_3_inv hrvs with ⟨gn, gst, gr, rfl, hgn, hgst, hgr⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgr rfl
        have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
        rcases ih (sizeOf vrest) hlt vrest rfl c2 hrb with ⟨cs, rfl, hcs⟩
        injection hceq with hw
        refine ⟨_ :: cs, hw, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact ⟨_, vuns, rfl, ⟨t1, t3, t4, us, cidx, np, nf, rfl,
            ht1_wf, hus_wf, ht3_wf, ht4_wf, hcidx_ge, hnp_ge, hnf_ge⟩, huns_wf⟩
        · exact hcs c hmem
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_rec_records_inv {p : Prog} (hp : ReadProg p)
    (lineNo st : Val) (hst : StateOk hp st) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_rec_records.body (Result.val w) →
    ∃ rs : List Val, w = encodeList rs ∧ ∀ r ∈ rs, WFPairClaim WFRecClaim r := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_rec_records.body (Result.val w) →
      ∃ rs : List Val, w = encodeList rs ∧ ∀ r ∈ rs, WFPairClaim WFRecClaim r from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩
    cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], hw, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_letE_inv hb with ⟨_, _, hcon⟩
        rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        rcases eval_con_inv hc1 with ⟨pvs, hpvs, hpeq⟩
        rcases evalList_2_inv hpvs with ⟨vrc, vuns, rfl, hvrc, hvuns⟩
        rcases eval_con_inv hvrc with ⟨tvs, htvs, hteq⟩
        rcases evalList_10_inv htvs with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, rfl,
          ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10⟩
        rcases eval_global_inv ht1 with ⟨_, _, h1vs, h1l, _, h1b⟩
        rw [hp.l_rd_name_ref] at h1l; injection h1l with h1d; subst h1d
        rcases evalList_3_inv h1vs with ⟨gn, gst, gv1, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        have ht1_wf := eval_rd_name_ref_inv hp lineNo st gv1 t1 hst h1b
        rcases eval_global_inv ht2 with ⟨_, _, h2vs, h2l, _, h2b⟩
        rw [hp.l_rd_names] at h2l; injection h2l with h2d; subst h2d
        rcases evalList_3_inv h2vs with ⟨gn, gst, gv2, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        rcases eval_rd_names_inv hp lineNo st gv2 t2 hst h2b with ⟨us, rfl, hus_wf⟩
        rcases eval_global_inv ht3 with ⟨_, _, h3vs, h3l, _, h3b⟩
        rw [hp.l_rd_expr_ref] at h3l; injection h3l with h3d; subst h3d
        rcases evalList_3_inv h3vs with ⟨gn, gst, gv3, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        have ht3_wf := eval_rd_expr_ref_inv hp lineNo st gv3 t3 hst h3b
        rcases eval_global_inv ht4 with ⟨_, _, h4vs, h4l, _, h4b⟩
        rw [hp.l_rd_names] at h4l; injection h4l with h4d; subst h4d
        rcases evalList_3_inv h4vs with ⟨gn, gst, gv4, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        rcases eval_rd_names_inv hp lineNo st gv4 t4 hst h4b with ⟨all, rfl, hall_wf⟩
        rcases eval_global_inv ht5 with ⟨_, _, h5vs, h5l, _, h5b⟩
        rw [hp.l_rd_nat] at h5l; injection h5l with h5d; subst h5d
        rcases evalList_2_inv h5vs with ⟨gn, gv5, rfl, hgn, _⟩
        cases eval_var_eq hgn rfl
        rcases eval_rd_nat_inv hp lineNo gv5 t5 h5b with ⟨np, rfl, hnp_ge⟩
        rcases eval_global_inv ht6 with ⟨_, _, h6vs, h6l, _, h6b⟩
        rw [hp.l_rd_nat] at h6l; injection h6l with h6d; subst h6d
        rcases evalList_2_inv h6vs with ⟨gn, gv6, rfl, hgn, _⟩
        cases eval_var_eq hgn rfl
        rcases eval_rd_nat_inv hp lineNo gv6 t6 h6b with ⟨ni, rfl, hni_ge⟩
        rcases eval_global_inv ht7 with ⟨_, _, h7vs, h7l, _, h7b⟩
        rw [hp.l_rd_nat] at h7l; injection h7l with h7d; subst h7d
        rcases evalList_2_inv h7vs with ⟨gn, gv7, rfl, hgn, _⟩
        cases eval_var_eq hgn rfl
        rcases eval_rd_nat_inv hp lineNo gv7 t7 h7b with ⟨nm, rfl, hnm_ge⟩
        rcases eval_global_inv ht8 with ⟨_, _, h8vs, h8l, _, h8b⟩
        rw [hp.l_rd_nat] at h8l; injection h8l with h8d; subst h8d
        rcases evalList_2_inv h8vs with ⟨gn, gv8, rfl, hgn, _⟩
        cases eval_var_eq hgn rfl
        rcases eval_rd_nat_inv hp lineNo gv8 t8 h8b with ⟨nmin, rfl, hnmin_ge⟩
        rcases eval_global_inv ht9 with ⟨_, _, h9vs, h9l, _, h9b⟩
        rw [hp.l_rd_rules] at h9l; injection h9l with h9d; subst h9d
        rcases evalList_3_inv h9vs with ⟨gn, gst, gv9, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        rcases eval_rd_rules_inv hp lineNo st hst gv9 t9 h9b with ⟨rules, rfl, hrules_wf⟩
        rcases eval_global_inv ht10 with ⟨_, _, h10vs, h10l, _, h10b⟩
        rw [hp.l_rd_bool] at h10l; injection h10l with h10d; subst h10d
        rcases evalList_2_inv h10vs with ⟨gn, gv10, rfl, hgn, _⟩
        cases eval_var_eq hgn rfl
        have ht10_wf := eval_rd_bool_inv hp lineNo gv10 t10 h10b
        rcases eval_global_inv hvuns with ⟨_, _, huvs, hul, _, hub⟩
        rw [hp.l_rd_bool] at hul; injection hul with hud; subst hud
        rcases evalList_2_inv huvs with ⟨gn, gvu, rfl, hgn, _⟩
        cases eval_var_eq hgn rfl
        have huns_wf := eval_rd_bool_inv hp lineNo gvu vuns hub
        injection hteq with hvrc_eq; subst hvrc_eq
        injection hpeq with hc1_eq; subst hc1_eq
        rcases eval_global_inv hc2 with ⟨_, _, hrvs, hrl, _, hrb⟩
        rw [hp.l_rd_rec_records] at hrl; injection hrl with hrd; subst hrd
        rcases evalList_3_inv hrvs with ⟨gn, gst, gr, rfl, hgn, hgst, hgr⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgr rfl
        have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
        rcases ih (sizeOf vrest) hlt vrest rfl c2 hrb with ⟨rs, rfl, hrs⟩
        injection hceq with hw
        refine ⟨_ :: rs, hw, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact ⟨_, vuns, rfl, ⟨t1, t3, t10, us, all, rules, np, ni, nm, nmin, rfl,
            ht1_wf, hus_wf, ht3_wf, hall_wf, hnp_ge, hni_ge, hnm_ge, hnmin_ge, hrules_wf, ht10_wf⟩, huns_wf⟩
        · exact hrs r hmem
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_claims_inv {p : Prog} (hp : ReadProg p) {P : Val → Prop} :
    ∀ (rs : List Val) (w : Val), (∀ r ∈ rs, WFPairClaim P r) →
    Eval p [("rs", encodeList rs)] fn_rd_claims.body (Result.val w) →
    ∃ cs : List Val, w = encodeList cs ∧ ∀ c ∈ cs, P c
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩
    cases eval_var_eq hvr rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
    rw [evalList_nil_inv hnvs] at hr; injection hr with hw
    exact ⟨[], hw, by simp⟩
  | r :: rest, w, hrs, h => by
    rcases hrs r (List.mem_cons_self ..) with ⟨c, u, rfl, hc, _⟩
    rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩
    cases eval_var_eq hvr rfl
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit (vargs := [Val.con "MkPair" [c, u], encodeList rest]) rfl hm2
    rcases eval_matchE_inv hb with ⟨vr1, hvr1, hmr⟩
    cases eval_var_eq hvr1 rfl
    have hbr := matchClause_con_hit (vargs := [c, u]) rfl hmr
    rcases eval_con_inv hbr with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_rd_claims] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩
    cases eval_var_eq hgr rfl
    have hrest : ∀ x ∈ rest, WFPairClaim P x := fun x hx => hrs x (List.mem_cons_of_mem _ hx)
    rcases eval_rd_claims_inv hp rest c2 hrest hgbody with ⟨cs, rfl, hcs⟩
    injection hceq with hw
    refine ⟨c :: cs, hw, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hc
    · exact hcs x hmem

private theorem eval_rd_type_names_lists_inv {p : Prog} (hp : ReadProg p) :
    ∀ (ts : List Val) (w : Val), (∀ t ∈ ts, WFPairClaim WFTypeClaim t) →
    Eval p [("types", encodeList ts)] fn_rd_type_names_lists.body (Result.val w) →
    ∃ ns : List Val, w = encodeList ns ∧ ∀ n ∈ ns, WFName n
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩
    cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
    rw [evalList_nil_inv hnvs] at hr; injection hr with hw
    exact ⟨[], hw, by simp⟩
  | t :: rest, w, hts, h => by
    rcases hts t (List.mem_cons_self ..) with ⟨tc, u, rfl, ⟨name, ty, isRec, isRefl, us, all, ctors, np, ni, nn, rfl,
      hname, _, _, _, _, hall, hctors, _, _, _⟩, _⟩
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩
    cases eval_var_eq hvt rfl
    have hm2 := matchClause_con_miss (by decide) hm
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl hm2
    rcases eval_matchE_inv hb with ⟨vr, hvr, hmr⟩
    cases eval_var_eq hvr rfl
    have hbr := matchClause_con_hit (vargs := [_, u]) rfl hmr
    rcases eval_matchE_inv hbr with ⟨vc, hvc, hmc⟩
    cases eval_var_eq hvc rfl
    have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, Val.int np, Val.int ni,
      encodeList all, encodeList ctors, Val.int nn, isRec, isRefl]) rfl hmc
    rcases eval_con_inv hbc with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
    rw [hp.l_append] at ha1look; injection ha1look with ha1d'; subst ha1d'
    rcases evalList_2_inv ha1vs with ⟨a1x, a1y, rfl, ha1x, ha1y⟩
    cases eval_var_eq ha1x rfl
    rcases eval_global_inv ha1y with ⟨a2vs, a2d, ha2vs, ha2look, _, ha2body⟩
    rw [hp.l_append] at ha2look; injection ha2look with ha2d'; subst ha2d'
    rcases evalList_2_inv ha2vs with ⟨a2x, a2y, rfl, ha2x, ha2y⟩
    cases eval_var_eq ha2x rfl
    rcases eval_global_inv ha2y with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
    rw [hp.l_rd_type_names_lists] at hrlook; injection hrlook with hrd; subst hrd
    rcases evalList_1_inv hrvs with ⟨gr, rfl, hgr⟩
    cases eval_var_eq hgr rfl
    have hrest : ∀ x ∈ rest, WFPairClaim WFTypeClaim x := fun x hx => hts x (List.mem_cons_of_mem _ hx)
    rcases eval_rd_type_names_lists_inv hp rest a2y hrest hrbody with ⟨rns, rfl, hrns⟩
    have ha2_eq := eval_append_inv hp.l_append all rns a1y ha2body; subst ha2_eq
    have ha1_eq := eval_append_inv hp.l_append ctors (all ++ rns) c2 ha1body; subst ha1_eq
    injection hceq with hw
    refine ⟨name :: (ctors ++ (all ++ rns)), hw, fun x hx => ?_⟩
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h1 | h2 | h3
    · exact hname
    · exact hctors x h1
    · exact hall x h2
    · exact hrns x h3

private theorem eval_rd_claim_names_inv {p : Prog} (hp : ReadProg p) :
    ∀ (rs : List Val) (w : Val), (∀ r ∈ rs, WFPairClaim WFCtorClaim r ∨ WFPairClaim WFRecClaim r) →
    Eval p [("rs", encodeList rs)] fn_rd_claim_names.body (Result.val w) →
    ∃ ns : List Val, w = encodeList ns ∧ ∀ n ∈ ns, WFName n
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩
    cases eval_var_eq hvr rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
    rw [evalList_nil_inv hnvs] at hr; injection hr with hw
    exact ⟨[], hw, by simp⟩
  | r :: rest, w, hrs, h => by
    have hrest : ∀ x ∈ rest, WFPairClaim WFCtorClaim x ∨ WFPairClaim WFRecClaim x :=
      fun x hx => hrs x (List.mem_cons_of_mem _ hx)
    rcases hrs r (List.mem_cons_self ..) with ⟨c, u, rfl, hc, _⟩ | ⟨c, u, rfl, hc, _⟩
    · rcases hc with ⟨name, ty, induct, us, cidx, np, nf, rfl, hname, _, _, _, _, _, _⟩
      rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩; cases eval_var_eq hvr rfl
      have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
      rcases eval_matchE_inv hb with ⟨vr1, hvr1, hmr⟩; cases eval_var_eq hvr1 rfl
      have hbr := matchClause_con_hit (vargs := [_, u]) rfl hmr
      rcases eval_con_inv hbr with ⟨cvs, hcvs, hceq⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      rcases eval_matchE_inv hc1 with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
      have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, induct, Val.int cidx, Val.int np, Val.int nf]) rfl hmc
      cases eval_var_eq hbc rfl
      rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_claim_names] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
      rcases eval_rd_claim_names_inv hp rest c2 hrest hgbody with ⟨ns, rfl, hns⟩
      injection hceq with hw
      refine ⟨name :: ns, hw, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hm'; exact hname; exact hns x hm'
    · rcases hc with ⟨name, ty, k, us, all, rules, np, ni, nm, nmin, rfl, hname, _, _, _, _, _, _, _, _, _⟩
      rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩; cases eval_var_eq hvr rfl
      have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
      rcases eval_matchE_inv hb with ⟨vr1, hvr1, hmr⟩; cases eval_var_eq hvr1 rfl
      have hbr := matchClause_con_hit (vargs := [_, u]) rfl hmr
      rcases eval_con_inv hbr with ⟨cvs, hcvs, hceq⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      rcases eval_matchE_inv hc1 with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
      have hmc2 := matchClause_con_miss (by decide) hmc
      have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, encodeList all,
        Val.int np, Val.int ni, Val.int nm, Val.int nmin, encodeList rules, k]) rfl hmc2
      cases eval_var_eq hbc rfl
      rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_claim_names] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
      rcases eval_rd_claim_names_inv hp rest c2 hrest hgbody with ⟨ns, rfl, hns⟩
      injection hceq with hw
      refine ⟨name :: ns, hw, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hm'; exact hname; exact hns x hm'

private theorem eval_rd_pending_names_inv {p : Prog} (hp : ReadProg p)
    (ts cs rs : List Val) (w : Val)
    (hts : ∀ t ∈ ts, WFPairClaim WFTypeClaim t)
    (hcs : ∀ c ∈ cs, WFPairClaim WFCtorClaim c)
    (hrs : ∀ r ∈ rs, WFPairClaim WFRecClaim r)
    (h : Eval p [("types", encodeList ts), ("ctors", encodeList cs), ("recs", encodeList rs)]
      fn_rd_pending_names.body (Result.val w)) :
    ∃ ns : List Val, w = encodeList ns ∧ ∀ n ∈ ns, WFName n := by
  rcases eval_global_inv h with ⟨a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
  rw [hp.l_append] at ha1look; injection ha1look with ha1d'; subst ha1d'
  rcases evalList_2_inv ha1vs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_global_inv hv1 with ⟨tvs, td, htvs, htlook, _, htbody⟩
  rw [hp.l_rd_type_names_lists] at htlook; injection htlook with htd; subst htd
  rcases evalList_1_inv htvs with ⟨gt, rfl, hgt⟩; cases eval_var_eq hgt rfl
  rcases eval_rd_type_names_lists_inv hp ts v1 hts htbody with ⟨n1, rfl, hn1⟩
  rcases eval_global_inv hv2 with ⟨a2vs, a2d, ha2vs, ha2look, _, ha2body⟩
  rw [hp.l_append] at ha2look; injection ha2look with ha2d'; subst ha2d'
  rcases evalList_2_inv ha2vs with ⟨vc, vr, rfl, hvc, hvr⟩
  rcases eval_global_inv hvc with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
  rw [hp.l_rd_claim_names] at hclook; injection hclook with hcd; subst hcd
  rcases evalList_1_inv hcvs with ⟨gc, rfl, hgc⟩; cases eval_var_eq hgc rfl
  rcases eval_rd_claim_names_inv hp cs vc (fun x hx => Or.inl (hcs x hx)) hcbody with ⟨n2, rfl, hn2⟩
  rcases eval_global_inv hvr with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_claim_names] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_1_inv hrvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
  rcases eval_rd_claim_names_inv hp rs vr (fun x hx => Or.inr (hrs x hx)) hrbody with ⟨n3, rfl, hn3⟩
  have ha2_eq := eval_append_inv hp.l_append n2 n3 v2 ha2body; subst ha2_eq
  have ha1_eq := eval_append_inv hp.l_append n1 (n2 ++ n3) w ha1body
  refine ⟨n1 ++ (n2 ++ n3), ha1_eq, fun x hx => ?_⟩
  simp only [List.mem_append] at hx
  rcases hx with h1 | h2 | h3
  · exact hn1 x h1
  · exact hn2 x h2
  · exact hn3 x h3

private theorem eval_rd_ind_ctors_inv {p : Prog} (hp : ReadProg p) (tname : Val) :
    ∀ (ccs : List Val) (w : Val), (∀ c ∈ ccs, WFCtorClaim c) →
    Eval p [("tname", tname), ("ccs", encodeList ccs)] fn_rd_ind_ctors.body (Result.val w) →
    ∃ cs : List Val, w = encodeList cs ∧ ∀ c ∈ cs, WFIndCtor c
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
    rw [evalList_nil_inv hnvs] at hr; injection hr with hw
    exact ⟨[], hw, by simp⟩
  | c :: rest, w, hccs, h => by
    rcases hccs c (List.mem_cons_self ..) with ⟨name, ty, induct, us, cidx, np, nf, rfl, hname, _, hty, _, _, _, _⟩
    have hrest : ∀ x ∈ rest, WFCtorClaim x := fun x hx => hccs x (List.mem_cons_of_mem _ hx)
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vc1, hvc1, hmc⟩; cases eval_var_eq hvc1 rfl
    have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, induct, Val.int cidx, Val.int np, Val.int nf]) rfl hmc
    rcases eval_matchE_inv hbc with ⟨_, _, hmeq⟩
    cases hmeq with
    | conHit _ _ _ _ _ _ _ _ _ _ hbt =>
      rcases eval_con_inv hbt with ⟨cvs, hcvs, hceq⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      rcases eval_con_inv hc1 with ⟨ivs, hivs, hieq⟩
      rcases evalList_2_inv hivs with ⟨in_, ity, rfl, hin_, hity⟩
      cases eval_var_eq hin_ rfl; cases eval_var_eq hity rfl
      injection hieq with hc1_eq; subst hc1_eq
      rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_ind_ctors] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨gt, gr, rfl, hgt, hgr⟩
      cases eval_var_eq hgt rfl; cases eval_var_eq hgr rfl
      rcases eval_rd_ind_ctors_inv hp tname rest c2 hrest hgbody with ⟨cs, rfl, hcs⟩
      injection hceq with hw
      refine ⟨Val.con "IndCtor" [name, ty] :: cs, hw, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨name, ty, rfl, hname, hty⟩
      · exact hcs x hmem
    | conMiss _ _ _ _ _ _ _ _ hmeq2 =>
      cases hmeq2 with
      | conMiss _ _ _ _ _ _ _ _ hmeq3 => exact absurd hmeq3 matchClause_nil_false
      | conHit _ _ _ _ _ _ _ _ _ _ hbf =>
        rcases eval_global_inv hbf with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [hp.l_rd_ind_ctors] at hglook; injection hglook with hgd; subst hgd
        rcases evalList_2_inv hgvs with ⟨gt, gr, rfl, hgt, hgr⟩
        cases eval_var_eq hgt rfl; cases eval_var_eq hgr rfl
        exact eval_rd_ind_ctors_inv hp tname rest w hrest hgbody

private theorem eval_rd_ind_types_inv {p : Prog} (hp : ReadProg p) (ccs : List Val)
    (hccs : ∀ c ∈ ccs, WFCtorClaim c) :
    ∀ (tcs : List Val) (w : Val), (∀ t ∈ tcs, WFTypeClaim t) →
    Eval p [("tcs", encodeList tcs), ("ccs", encodeList ccs)] fn_rd_ind_types.body (Result.val w) →
    ∃ ts : List Val, w = encodeList ts ∧ ∀ t ∈ ts, WFIndType t
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
    rw [evalList_nil_inv hnvs] at hr; injection hr with hw
    exact ⟨[], hw, by simp⟩
  | t :: rest, w, htcs, h => by
    rcases htcs t (List.mem_cons_self ..) with ⟨name, ty, isRec, isRefl, us, all, ctors, np, ni, nn, rfl,
      hname, _, hty, _, _, _, _, _, _, _⟩
    have hrest : ∀ x ∈ rest, WFTypeClaim x := fun x hx => htcs x (List.mem_cons_of_mem _ hx)
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vt1, hvt1, hmt⟩; cases eval_var_eq hvt1 rfl
    have hbt := matchClause_con_hit (vargs := [name, encodeList us, ty, Val.int np, Val.int ni,
      encodeList all, encodeList ctors, Val.int nn, isRec, isRefl]) rfl hmt
    rcases eval_con_inv hbt with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    rcases eval_con_inv hc1 with ⟨ivs, hivs, hieq⟩
    rcases evalList_3_inv hivs with ⟨in_, ity, ics, rfl, hin_, hity, hics⟩
    cases eval_var_eq hin_ rfl; cases eval_var_eq hity rfl
    rcases eval_global_inv hics with ⟨icvs, icd, hicvs, hiclook, _, hicbody⟩
    rw [hp.l_rd_ind_ctors] at hiclook; injection hiclook with hicd'; subst hicd'
    rcases evalList_2_inv hicvs with ⟨gn, gcc, rfl, hgn, hgcc⟩
    cases eval_var_eq hgn rfl; cases eval_var_eq hgcc rfl
    rcases eval_rd_ind_ctors_inv hp name ccs ics hccs hicbody with ⟨ictors, rfl, hictors⟩
    injection hieq with hc1_eq; subst hc1_eq
    rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_rd_ind_types] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨gr, gcc2, rfl, hgr, hgcc2⟩
    cases eval_var_eq hgr rfl; cases eval_var_eq hgcc2 rfl
    rcases eval_rd_ind_types_inv hp ccs hccs rest c2 hrest hgbody with ⟨ts, rfl, hts⟩
    injection hceq with hw
    refine ⟨Val.con "IndType" [name, ty, encodeList ictors] :: ts, hw, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨name, ty, ictors, rfl, hname, hty, hictors⟩
    · exact hts x hmem

private theorem eval_rd_ctor_input_names_inv {p : Prog} (hp : ReadProg p) :
    ∀ (ctors : List Val) (w : Val), (∀ c ∈ ctors, WFIndCtor c) →
    Eval p [("ctors", encodeList ctors)] fn_rd_ctor_input_names.body (Result.val w) →
    ∃ ns : List Val, w = encodeList ns ∧ ∀ n ∈ ns, WFName n
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
    rw [evalList_nil_inv hnvs] at hr; injection hr with hw
    exact ⟨[], hw, by simp⟩
  | c :: rest, w, hctors, h => by
    rcases hctors c (List.mem_cons_self ..) with ⟨name, ty, rfl, hname, _⟩
    have hrest : ∀ x ∈ rest, WFIndCtor x := fun x hx => hctors x (List.mem_cons_of_mem _ hx)
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vc1, hvc1, hmc⟩; cases eval_var_eq hvc1 rfl
    have hbc := matchClause_con_hit (vargs := [name, ty]) rfl hmc
    rcases eval_con_inv hbc with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_rd_ctor_input_names] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
    rcases eval_rd_ctor_input_names_inv hp rest c2 hrest hgbody with ⟨ns, rfl, hns⟩
    injection hceq with hw
    refine ⟨name :: ns, hw, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem; exact hname; exact hns x hmem

private theorem eval_rd_input_names_inv {p : Prog} (hp : ReadProg p) :
    ∀ (types : List Val) (w : Val), (∀ t ∈ types, WFIndType t) →
    Eval p [("types", encodeList types)] fn_rd_input_names.body (Result.val w) →
    ∃ ns : List Val, w = encodeList ns ∧ ∀ n ∈ ns, WFName n
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
    rw [evalList_nil_inv hnvs] at hr; injection hr with hw
    exact ⟨[], hw, by simp⟩
  | t :: rest, w, htypes, h => by
    rcases htypes t (List.mem_cons_self ..) with ⟨name, ty, ctors, rfl, hname, _, hctors⟩
    have hrest : ∀ x ∈ rest, WFIndType x := fun x hx => htypes x (List.mem_cons_of_mem _ hx)
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vt1, hvt1, hmt⟩; cases eval_var_eq hvt1 rfl
    have hbt := matchClause_con_hit (vargs := [name, ty, encodeList ctors]) rfl hmt
    rcases eval_con_inv hbt with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨avs, ad, havs, halook, _, habody⟩
    rw [hp.l_append] at halook; injection halook with had; subst had
    rcases evalList_2_inv havs with ⟨a1, a2, rfl, ha1, ha2⟩
    rcases eval_global_inv ha1 with ⟨cnvs, cnd, hcnvs, hcnlook, _, hcnbody⟩
    rw [hp.l_rd_ctor_input_names] at hcnlook; injection hcnlook with hcnd; subst hcnd
    rcases evalList_1_inv hcnvs with ⟨gc, rfl, hgc⟩; cases eval_var_eq hgc rfl
    rcases eval_rd_ctor_input_names_inv hp ctors a1 hctors hcnbody with ⟨cns, rfl, hcns⟩
    rcases eval_con_inv ha2 with ⟨r2vs, hr2vs, hr2eq⟩
    rcases evalList_2_inv hr2vs with ⟨rrec, rrest, rfl, hrrec, hrrest⟩
    have hrec_eq := hp.rec_name_sound _ _ name rrec hname (Eval.var _ "name" _ rfl) hrrec
    have hrec_wf : WFName rrec := hrec_eq ▸ WFName.str name (encodeStr "rec") hname
    rcases eval_global_inv hrrest with ⟨invs, ind_, hinvs, hinlook, _, hinbody⟩
    rw [hp.l_rd_input_names] at hinlook; injection hinlook with hind; subst hind
    rcases evalList_1_inv hinvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
    rcases eval_rd_input_names_inv hp rest rrest hrest hinbody with ⟨rns, rfl, hrns⟩
    injection hr2eq with ha2_eq; subst ha2_eq
    have happ := eval_append_inv hp.l_append cns (rrec :: rns) c2 habody; subst happ
    injection hceq with hw
    refine ⟨name :: (cns ++ (rrec :: rns)), hw, fun x hx => ?_⟩
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h1 | rfl | h2
    · exact hname
    · exact hcns x h1
    · exact hrec_wf
    · exact hrns x h2

private theorem eval_rd_type_claim_names_inv {p : Prog} (hp : ReadProg p) :
    ∀ (tcs : List Val) (w : Val), (∀ t ∈ tcs, WFTypeClaim t) →
    Eval p [("tcs", encodeList tcs)] fn_rd_type_claim_names.body (Result.val w) →
    ∃ ns : List Val, w = encodeList ns ∧ ∀ n ∈ ns, WFName n
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
    rw [evalList_nil_inv hnvs] at hr; injection hr with hw
    exact ⟨[], hw, by simp⟩
  | t :: rest, w, htcs, h => by
    rcases htcs t (List.mem_cons_self ..) with ⟨name, ty, isRec, isRefl, us, all, ctors, np, ni, nn, rfl,
      hname, _, _, _, _, hall, hctors, _, _, _⟩
    have hrest : ∀ x ∈ rest, WFTypeClaim x := fun x hx => htcs x (List.mem_cons_of_mem _ hx)
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vt1, hvt1, hmt⟩; cases eval_var_eq hvt1 rfl
    have hbt := matchClause_con_hit (vargs := [name, encodeList us, ty, Val.int np, Val.int ni,
      encodeList all, encodeList ctors, Val.int nn, isRec, isRefl]) rfl hmt
    rcases eval_con_inv hbt with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
    rw [hp.l_append] at ha1look; injection ha1look with ha1d'; subst ha1d'
    rcases evalList_2_inv ha1vs with ⟨a1x, a1y, rfl, ha1x, ha1y⟩
    cases eval_var_eq ha1x rfl
    rcases eval_global_inv ha1y with ⟨a2vs, a2d, ha2vs, ha2look, _, ha2body⟩
    rw [hp.l_append] at ha2look; injection ha2look with ha2d'; subst ha2d'
    rcases evalList_2_inv ha2vs with ⟨a2x, a2y, rfl, ha2x, ha2y⟩
    cases eval_var_eq ha2x rfl
    rcases eval_global_inv ha2y with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
    rw [hp.l_rd_type_claim_names] at hrlook; injection hrlook with hrd; subst hrd
    rcases evalList_1_inv hrvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
    rcases eval_rd_type_claim_names_inv hp rest a2y hrest hrbody with ⟨rns, rfl, hrns⟩
    have ha2_eq := eval_append_inv hp.l_append ctors rns a1y ha2body; subst ha2_eq
    have ha1_eq := eval_append_inv hp.l_append all (ctors ++ rns) c2 ha1body; subst ha1_eq
    injection hceq with hw
    refine ⟨name :: (all ++ (ctors ++ rns)), hw, fun x hx => ?_⟩
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h1 | h2 | h3
    · exact hname
    · exact hall x h1
    · exact hctors x h2
    · exact hrns x h3

private theorem eval_rd_claim_list_names_inv {p : Prog} (hp : ReadProg p) :
    ∀ (cs : List Val) (w : Val), (∀ c ∈ cs, WFCtorClaim c ∨ WFRecClaim c) →
    Eval p [("cs", encodeList cs)] fn_rd_claim_list_names.body (Result.val w) →
    ∃ ns : List Val, w = encodeList ns ∧ ∀ n ∈ ns, WFName n
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
    rw [evalList_nil_inv hnvs] at hr; injection hr with hw
    exact ⟨[], hw, by simp⟩
  | c :: rest, w, hcs, h => by
    have hrest : ∀ x ∈ rest, WFCtorClaim x ∨ WFRecClaim x := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    rcases hcs c (List.mem_cons_self ..) with hc | hc
    · rcases hc with ⟨name, ty, induct, us, cidx, np, nf, rfl, hname, _, _, _, _, _, _⟩
      rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
      have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
      rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      rcases eval_matchE_inv hc1 with ⟨vc1, hvc1, hmc⟩; cases eval_var_eq hvc1 rfl
      have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, induct, Val.int cidx, Val.int np, Val.int nf]) rfl hmc
      cases eval_var_eq hbc rfl
      rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_claim_list_names] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
      rcases eval_rd_claim_list_names_inv hp rest c2 hrest hgbody with ⟨ns, rfl, hns⟩
      injection hceq with hw
      refine ⟨name :: ns, hw, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hm'; exact hname; exact hns x hm'
    · rcases hc with ⟨name, ty, k, us, all, rules, np, ni, nm, nmin, rfl, hname, _, _, _, _, _, _, _, _, _⟩
      rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
      have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
      rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      rcases eval_matchE_inv hc1 with ⟨vc1, hvc1, hmc⟩; cases eval_var_eq hvc1 rfl
      have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, encodeList all,
        Val.int np, Val.int ni, Val.int nm, Val.int nmin, encodeList rules, k]) rfl (matchClause_con_miss (by decide) hmc)
      cases eval_var_eq hbc rfl
      rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_claim_list_names] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
      rcases eval_rd_claim_list_names_inv hp rest c2 hrest hgbody with ⟨ns, rfl, hns⟩
      injection hceq with hw
      refine ⟨name :: ns, hw, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hm'; exact hname; exact hns x hm'

private theorem eval_rd_ind_names_inv {p : Prog} (hp : ReadProg p)
    (types tcs ccs rcs : List Val) (w : Val)
    (htypes : ∀ t ∈ types, WFIndType t) (htcs : ∀ t ∈ tcs, WFTypeClaim t)
    (hccs : ∀ c ∈ ccs, WFCtorClaim c) (hrcs : ∀ r ∈ rcs, WFRecClaim r)
    (h : Eval p [("types", encodeList types), ("tcs", encodeList tcs),
      ("ccs", encodeList ccs), ("rcs", encodeList rcs)] fn_rd_ind_names.body (Result.val w)) :
    ∃ ns : List Val, w = encodeList ns ∧ ∀ n ∈ ns, WFName n := by
  rcases eval_global_inv h with ⟨a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
  rw [hp.l_append] at ha1look; injection ha1look with ha1d'; subst ha1d'
  rcases evalList_2_inv ha1vs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_global_inv hv1 with ⟨ivs, id, hivs, hilook, _, hibody⟩
  rw [hp.l_rd_input_names] at hilook; injection hilook with hid; subst hid
  rcases evalList_1_inv hivs with ⟨gt, rfl, hgt⟩; cases eval_var_eq hgt rfl
  rcases eval_rd_input_names_inv hp types v1 htypes hibody with ⟨n1, rfl, hn1⟩
  rcases eval_global_inv hv2 with ⟨a2vs, a2d, ha2vs, ha2look, _, ha2body⟩
  rw [hp.l_append] at ha2look; injection ha2look with ha2d'; subst ha2d'
  rcases evalList_2_inv ha2vs with ⟨v2a, v2b, rfl, hv2a, hv2b⟩
  rcases eval_global_inv hv2a with ⟨tvs, td, htvs, htlook, _, htbody⟩
  rw [hp.l_rd_type_claim_names] at htlook; injection htlook with htd; subst htd
  rcases evalList_1_inv htvs with ⟨gtc, rfl, hgtc⟩; cases eval_var_eq hgtc rfl
  rcases eval_rd_type_claim_names_inv hp tcs v2a htcs htbody with ⟨n2, rfl, hn2⟩
  rcases eval_global_inv hv2b with ⟨a3vs, a3d, ha3vs, ha3look, _, ha3body⟩
  rw [hp.l_append] at ha3look; injection ha3look with ha3d'; subst ha3d'
  rcases evalList_2_inv ha3vs with ⟨vc, vr, rfl, hvc, hvr⟩
  rcases eval_global_inv hvc with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
  rw [hp.l_rd_claim_list_names] at hclook; injection hclook with hcd; subst hcd
  rcases evalList_1_inv hcvs with ⟨gcc, rfl, hgcc⟩; cases eval_var_eq hgcc rfl
  rcases eval_rd_claim_list_names_inv hp ccs vc (fun x hx => Or.inl (hccs x hx)) hcbody with ⟨n3, rfl, hn3⟩
  rcases eval_global_inv hvr with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_claim_list_names] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_1_inv hrvs with ⟨grc, rfl, hgrc⟩; cases eval_var_eq hgrc rfl
  rcases eval_rd_claim_list_names_inv hp rcs vr (fun x hx => Or.inr (hrcs x hx)) hrbody with ⟨n4, rfl, hn4⟩
  have ha3 := eval_append_inv hp.l_append n3 n4 v2b ha3body; subst ha3
  have ha2 := eval_append_inv hp.l_append n2 (n3 ++ n4) v2 ha2body; subst ha2
  have ha1 := eval_append_inv hp.l_append n1 (n2 ++ (n3 ++ n4)) w ha1body
  refine ⟨n1 ++ (n2 ++ (n3 ++ n4)), ha1, fun x hx => ?_⟩
  simp only [List.mem_append] at hx
  rcases hx with h1 | h2 | h3 | h4
  · exact hn1 x h1
  · exact hn2 x h2
  · exact hn3 x h3
  · exact hn4 x h4

private theorem eval_rd_inductive_item_inv {p : Prog} (hp : ReadProg p)
    (tcs ccs rcs : List Val) (w : Val)
    (htcs : ∀ t ∈ tcs, WFTypeClaim t) (hccs : ∀ c ∈ ccs, WFCtorClaim c)
    (hrcs : ∀ r ∈ rcs, WFRecClaim r)
    (h : Eval p [("tcs", encodeList tcs), ("ccs", encodeList ccs), ("rcs", encodeList rcs)]
      fn_rd_inductive_item.body (Result.val w)) :
    WFInputItem w := by
  cases tcs with
  | nil =>
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    exact absurd (matchClause_con_miss (by decide) hm) matchClause_nil_false
  | cons t0 rest =>
    rcases htcs t0 (List.mem_cons_self ..) with ⟨name, ty, isRec, isRefl, us, all, ctors, np, ni, nn, rfl,
      hname, hus, _, hnp, _, _, _, _, _, _⟩
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl hm
    rcases eval_matchE_inv hb with ⟨vt0, hvt0, hmt0⟩; cases eval_var_eq hvt0 rfl
    have hbt0 := matchClause_con_hit (vargs := [name, encodeList us, ty, Val.int np, Val.int ni,
      encodeList all, encodeList ctors, Val.int nn, isRec, isRefl]) rfl hmt0
    rcases eval_letE_inv hbt0 with ⟨vtypes, hvtypes, hcheck⟩
    rcases eval_global_inv hvtypes with ⟨itvs, itd, hitvs, hitlook, _, hitbody⟩
    rw [hp.l_rd_ind_types] at hitlook; injection hitlook with hitd'; subst hitd'
    rcases evalList_2_inv hitvs with ⟨gtcs, gccs, rfl, hgtcs, hgccs⟩
    cases eval_var_eq hgtcs rfl; cases eval_var_eq hgccs rfl
    rcases eval_rd_ind_types_inv hp ccs hccs (_ :: rest) vtypes htcs hitbody with ⟨types, rfl, htypes⟩
    rcases eval_con_inv hcheck with ⟨cvs, hcvs, hceq⟩
    rcases evalList_3_inv hcvs with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
    rw [hp.l_rd_dedup] at hdlook; injection hdlook with hdd; subst hdd
    rcases evalList_1_inv hdvs with ⟨vin, rfl, hvin⟩
    rcases eval_global_inv hvin with ⟨invs, ind_, hinvs, hinlook, _, hinbody⟩
    rw [hp.l_rd_ind_names] at hinlook; injection hinlook with hind; subst hind
    rcases evalList_4_inv hinvs with ⟨g1, g2, g3, g4, rfl, hg1, hg2, hg3, hg4⟩
    cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg3 rfl; cases eval_var_eq hg4 rfl
    rcases eval_rd_ind_names_inv hp types (_ :: rest) ccs rcs vin htypes htcs hccs hrcs hinbody with ⟨ns, rfl, hns⟩
    rcases eval_rd_dedup_inv hp.l_reverse hp.l_reverse_onto hp.l_rd_dedup_onto hp.l_adjoin hp.l_member_p
      ns c2 hdbody with ⟨dns, rfl, hdns⟩
    rcases eval_con_inv hc3 with ⟨ivs, hivs, hieq⟩
    rcases evalList_4_inv hivs with ⟨iu, inp, ity, icl, rfl, hiu, hinp, hity, hicl⟩
    cases eval_var_eq hiu rfl; cases eval_var_eq hinp rfl; cases eval_var_eq hity rfl
    rcases eval_con_inv hicl with ⟨clvs, hclvs, hcleq⟩
    rcases evalList_3_inv hclvs with ⟨cl1, cl2, cl3, rfl, hcl1, hcl2, hcl3⟩
    cases eval_var_eq hcl1 rfl; cases eval_var_eq hcl2 rfl; cases eval_var_eq hcl3 rfl
    injection hcleq with hicl_eq; subst hicl_eq
    injection hieq with hc3_eq; subst hc3_eq
    injection hceq with hw; subst hw
    exact WFInputItem.check name _ dns hname (fun x hx => hns x (hdns x hx))
      (WFDecl.inductive us types (_ :: rest) ccs rcs np hus hnp htypes htcs hccs hrcs)

private theorem eval_rd_inductive_inv {p : Prog} (hp : ReadProg p)
    (lineNo st v w : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_inductive.body (Result.val w)) :
    WFInputItem w := by
  rcases eval_letE_inv h with ⟨_, _, h2⟩
  rcases eval_letE_inv h2 with ⟨vtypes, hvtypes, h3⟩
  rcases eval_global_inv hvtypes with ⟨tvs, td, htvs, htlook, _, htbody⟩
  rw [hp.l_rd_type_records] at htlook; injection htlook with htd; subst htd
  rcases evalList_3_inv htvs with ⟨gn, gst, gva, rfl, hgn, hgst, _⟩
  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
  rcases eval_rd_type_records_inv hp lineNo st hst gva vtypes htbody with ⟨ts, rfl, hts⟩
  rcases eval_letE_inv h3 with ⟨vctors, hvctors, h4⟩
  rcases eval_global_inv hvctors with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
  rw [hp.l_rd_ctor_records] at hclook; injection hclook with hcd; subst hcd
  rcases evalList_3_inv hcvs with ⟨gn, gst, gva2, rfl, hgn, hgst, _⟩
  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
  rcases eval_rd_ctor_records_inv hp lineNo st hst gva2 vctors hcbody with ⟨cs, rfl, hcs⟩
  rcases eval_letE_inv h4 with ⟨vrecs, hvrecs, h5⟩
  rcases eval_global_inv hvrecs with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_rec_records] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_3_inv hrvs with ⟨gn, gst, gva3, rfl, hgn, hgst, _⟩
  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
  rcases eval_rd_rec_records_inv hp lineNo st hst gva3 vrecs hrbody with ⟨rs, rfl, hrs⟩
  rcases eval_letE_inv h5 with ⟨vnames, hvnames, hcond⟩
  rcases eval_global_inv hvnames with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_rd_dedup] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_1_inv hdvs with ⟨vpn, rfl, hvpn⟩
  rcases eval_global_inv hvpn with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
  rw [hp.l_rd_pending_names] at hplook; injection hplook with hpd; subst hpd
  rcases evalList_3_inv hpvs with ⟨gt, gc, gr, rfl, hgt, hgc, hgr⟩
  cases eval_var_eq hgt rfl; cases eval_var_eq hgc rfl; cases eval_var_eq hgr rfl
  rcases eval_rd_pending_names_inv hp ts cs rs vpn hts hcs hrs hpbody with ⟨pns, rfl, hpns⟩
  rcases eval_rd_dedup_inv hp.l_reverse hp.l_reverse_onto hp.l_rd_dedup_onto hp.l_adjoin hp.l_member_p
    pns vnames hdbody with ⟨dns, rfl, hdns⟩
  rcases eval_matchE_inv hcond with ⟨_, _, hm1⟩
  cases hm1 with
  | conHit _ _ _ _ _ _ _ _ _ _ hb1 =>
    rcases eval_con_inv hb1 with ⟨pvs, hpvs, hpeq⟩
    rcases evalList_2_inv hpvs with ⟨pn, pt, rfl, hpn, hpt⟩
    cases eval_var_eq hpn rfl
    rcases eval_con_inv hpt with ⟨tvs2, htvs2, hteq2⟩
    rw [evalList_nil_inv htvs2] at hteq2; injection hteq2 with hteq2'; subst hteq2'
    injection hpeq with hw; subst hw
    exact WFInputItem.pending dns (Val.con "True" []) (fun x hx => hpns x (hdns x hx)) (Or.inl rfl)
  | conMiss _ _ _ _ _ _ _ _ hm1' =>
    cases hm1' with
    | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
    | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
      rcases eval_matchE_inv hb1f with ⟨_, _, hm2⟩
      cases hm2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hb2 =>
        rcases eval_con_inv hb2 with ⟨pvs, hpvs, hpeq⟩
        rcases evalList_2_inv hpvs with ⟨pn, pf, rfl, hpn, hpf⟩
        cases eval_var_eq hpn rfl
        rcases eval_con_inv hpf with ⟨fvs2, hfvs2, hfeq2⟩
        rw [evalList_nil_inv hfvs2] at hfeq2; injection hfeq2 with hfeq2'; subst hfeq2'
        injection hpeq with hw; subst hw
        exact WFInputItem.pending dns (Val.con "False" []) (fun x hx => hpns x (hdns x hx)) (Or.inr rfl)
      | conMiss _ _ _ _ _ _ _ _ hm2' =>
        cases hm2' with
        | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
        | conHit _ _ _ _ _ _ _ _ _ _ hb2f =>
          rcases eval_global_inv hb2f with ⟨ivs, id, hivs, hilook, _, hibody⟩
          rw [hp.l_rd_inductive_item] at hilook; injection hilook with hid; subst hid
          rcases evalList_3_inv hivs with ⟨vtcs, vccs, vrcs, rfl, hvtcs, hvccs, hvrcs⟩
          rcases eval_global_inv hvtcs with ⟨c1vs, c1d, hc1vs, hc1look, _, hc1body⟩
          rw [hp.l_rd_claims] at hc1look; injection hc1look with hc1d'; subst hc1d'
          rcases evalList_1_inv hc1vs with ⟨gt, rfl, hgt⟩; cases eval_var_eq hgt rfl
          rcases eval_rd_claims_inv hp ts vtcs hts hc1body with ⟨tcs, rfl, htcs⟩
          rcases eval_global_inv hvccs with ⟨c2vs, c2d, hc2vs, hc2look, _, hc2body⟩
          rw [hp.l_rd_claims] at hc2look; injection hc2look with hc2d'; subst hc2d'
          rcases evalList_1_inv hc2vs with ⟨gc, rfl, hgc⟩; cases eval_var_eq hgc rfl
          rcases eval_rd_claims_inv hp cs vccs hcs hc2body with ⟨ccs, rfl, hccs⟩
          rcases eval_global_inv hvrcs with ⟨c3vs, c3d, hc3vs, hc3look, _, hc3body⟩
          rw [hp.l_rd_claims] at hc3look; injection hc3look with hc3d'; subst hc3d'
          rcases evalList_1_inv hc3vs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
          rcases eval_rd_claims_inv hp rs vrcs hrs hc3body with ⟨rcs, rfl, hrcs⟩
          exact eval_rd_inductive_item_inv hp tcs ccs rcs w htcs hccs hrcs hibody

private theorem eval_rd_decl_inv {p : Prog} (hp : ReadProg p)
    (lineNo st kind v w : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("st", st), ("kind", kind), ("v", v)] fn_rd_decl.body (Result.val w)) :
    WFInputItem w := by
  -- 1. axiom
  rcases eval_matchE_inv h with ⟨_, _, hm1⟩
  cases hm1 with
  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
    rcases eval_letE_inv hb with ⟨_, _, hl2⟩
    rcases eval_letE_inv hl2 with ⟨vname, hvname, hl3⟩
    rcases eval_global_inv hvname with ⟨_, _, h1vs, h1l, _, h1b⟩
    rw [hp.l_rd_name_ref] at h1l; injection h1l with h1d; subst h1d
    rcases evalList_3_inv h1vs with ⟨gn, gst, gv1, rfl, hgn, hgst, _⟩
    cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
    have hname_wf := eval_rd_name_ref_inv hp lineNo st gv1 vname hst h1b
    rcases eval_letE_inv hl3 with ⟨vus, hvus, hl4⟩
    rcases eval_global_inv hvus with ⟨_, _, h2vs, h2l, _, h2b⟩
    rw [hp.l_rd_names] at h2l; injection h2l with h2d; subst h2d
    rcases evalList_3_inv h2vs with ⟨gn, gst, gv2, rfl, hgn, hgst, _⟩
    cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
    rcases eval_rd_names_inv hp lineNo st gv2 vus hst h2b with ⟨us, rfl, hus_wf⟩
    rcases eval_letE_inv hl4 with ⟨vty, hvty, hif⟩
    rcases eval_global_inv hvty with ⟨_, _, h3vs, h3l, _, h3b⟩
    rw [hp.l_rd_expr_ref] at h3l; injection h3l with h3d; subst h3d
    rcases evalList_3_inv h3vs with ⟨gn, gst, gv3, rfl, hgn, hgst, _⟩
    cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
    have hty_wf := eval_rd_expr_ref_inv hp lineNo st gv3 vty hst h3b
    rcases eval_matchE_inv hif with ⟨_, _, hmif⟩
    cases hmif with
    | conHit _ _ _ _ _ _ _ _ _ _ hbt =>
      rcases eval_con_inv hbt with ⟨pvs, hpvs, hpeq⟩
      rcases evalList_2_inv hpvs with ⟨pn, pt, rfl, hpn, hpt⟩
      rcases eval_con_inv hpn with ⟨lvs, hlvs, hleq⟩
      rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
      cases eval_var_eq hl1 rfl
      rcases eval_con_inv hl2 with ⟨nvs, hnvs, hneq⟩
      rw [evalList_nil_inv hnvs] at hneq; injection hneq with hneq'; subst hneq'
      injection hleq with hpn_eq; subst hpn_eq
      rcases eval_con_inv hpt with ⟨tvs, htvs, hteq⟩
      rw [evalList_nil_inv htvs] at hteq; injection hteq with hteq'; subst hteq'
      injection hpeq with hw; subst hw
      exact WFInputItem.pending [vname] (Val.con "True" []) (by simp [hname_wf]) (Or.inl rfl)
    | conMiss _ _ _ _ _ _ _ _ hmif2 =>
      cases hmif2 with
      | conMiss _ _ _ _ _ _ _ _ hmif3 => exact absurd hmif3 matchClause_nil_false
      | conHit _ _ _ _ _ _ _ _ _ _ hbf =>
        rcases eval_global_inv hbf with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
        rw [hp.l_rd_plain] at hplook; injection hplook with hpd; subst hpd
        rcases evalList_6_inv hpvs with ⟨p1, p2, p3, p4, p5, p6, rfl, hp1, hp2, hp3, hp4, hp5, hp6⟩
        rcases eval_con_inv hp1 with ⟨k1, hk1, hr1⟩; rw [evalList_nil_inv hk1] at hr1; injection hr1 with hk1'; subst hk1'
        cases eval_var_eq hp2 rfl; cases eval_var_eq hp3 rfl; cases eval_var_eq hp4 rfl
        rcases eval_con_inv hp5 with ⟨k5, hk5, hr5⟩; rw [evalList_nil_inv hk5] at hr5; injection hr5 with hk5'; subst hk5'
        rcases eval_con_inv hp6 with ⟨k6, hk6, hr6⟩; rw [evalList_nil_inv hk6] at hr6; injection hr6 with hk6'; subst hk6'
        exact eval_rd_plain_inv _ vname vty _ _ w us (Or.inl rfl) hname_wf hus_wf hty_wf
          (Or.inl rfl) WFHint.noHint hpbody
  | conMiss _ _ _ _ _ _ _ _ hm1' =>
    cases hm1' with
    | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
    | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
      -- 2. def
      rcases eval_matchE_inv hb1f with ⟨_, _, hm2⟩
      cases hm2 with
      | conHit _ _ _ _ _ _ _ _ _ _ hb =>
        rcases eval_letE_inv hb with ⟨_, _, hl2⟩
        rcases eval_letE_inv hl2 with ⟨vname, hvname, hl3⟩
        rcases eval_global_inv hvname with ⟨_, _, h1vs, h1l, _, h1b⟩
        rw [hp.l_rd_name_ref] at h1l; injection h1l with h1d; subst h1d
        rcases evalList_3_inv h1vs with ⟨gn, gst, gv1, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        have hname_wf := eval_rd_name_ref_inv hp lineNo st gv1 vname hst h1b
        rcases eval_letE_inv hl3 with ⟨vus, hvus, hl4⟩
        rcases eval_global_inv hvus with ⟨_, _, h2vs, h2l, _, h2b⟩
        rw [hp.l_rd_names] at h2l; injection h2l with h2d; subst h2d
        rcases evalList_3_inv h2vs with ⟨gn, gst, gv2, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        rcases eval_rd_names_inv hp lineNo st gv2 vus hst h2b with ⟨us, rfl, hus_wf⟩
        rcases eval_letE_inv hl4 with ⟨vty, hvty, hl5⟩
        rcases eval_global_inv hvty with ⟨_, _, h3vs, h3l, _, h3b⟩
        rw [hp.l_rd_expr_ref] at h3l; injection h3l with h3d; subst h3d
        rcases evalList_3_inv h3vs with ⟨gn, gst, gv3, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        have hty_wf := eval_rd_expr_ref_inv hp lineNo st gv3 vty hst h3b
        rcases eval_letE_inv hl5 with ⟨vval, hvval, hl6⟩
        rcases eval_global_inv hvval with ⟨_, _, h4vs, h4l, _, h4b⟩
        rw [hp.l_rd_expr_ref] at h4l; injection h4l with h4d; subst h4d
        rcases evalList_3_inv h4vs with ⟨gn, gst, gv4, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        have hval_wf := eval_rd_expr_ref_inv hp lineNo st gv4 vval hst h4b
        rcases eval_letE_inv hl6 with ⟨vhint, hvhint, hl7⟩
        rcases eval_global_inv hvhint with ⟨_, _, h5vs, h5l, _, h5b⟩
        rw [hp.l_rd_hints] at h5l; injection h5l with h5d; subst h5d
        rcases evalList_2_inv h5vs with ⟨gn, gv5, rfl, hgn, _⟩
        cases eval_var_eq hgn rfl
        have hhint_wf := eval_rd_hints_inv hp lineNo gv5 vhint h5b
        rcases eval_letE_inv hl7 with ⟨_, _, hl8⟩
        rcases eval_letE_inv hl8 with ⟨_, _, hif⟩
        rcases eval_matchE_inv hif with ⟨_, _, hmif⟩
        cases hmif with
        | conHit _ _ _ _ _ _ _ _ _ _ hbt =>
          rcases eval_global_inv hbt with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
          rw [hp.l_rd_plain] at hplook; injection hplook with hpd; subst hpd
          rcases evalList_6_inv hpvs with ⟨p1, p2, p3, p4, p5, p6, rfl, hp1, hp2, hp3, hp4, hp5, hp6⟩
          rcases eval_con_inv hp1 with ⟨k1, hk1, hr1⟩; rw [evalList_nil_inv hk1] at hr1; injection hr1 with hk1'; subst hk1'
          cases eval_var_eq hp2 rfl; cases eval_var_eq hp3 rfl; cases eval_var_eq hp4 rfl
          rcases eval_con_inv hp5 with ⟨s5, hs5, hr5⟩
          rcases evalList_1_inv hs5 with ⟨sv, rfl, hsv⟩; cases eval_var_eq hsv rfl
          injection hr5 with hp5_eq; subst hp5_eq
          cases eval_var_eq hp6 rfl
          exact eval_rd_plain_inv _ vname vty _ vhint w us (Or.inr (Or.inl rfl)) hname_wf hus_wf hty_wf
            (Or.inr ⟨vval, rfl, hval_wf⟩) hhint_wf hpbody
        | conMiss _ _ _ _ _ _ _ _ hmif2 =>
          cases hmif2 with
          | conMiss _ _ _ _ _ _ _ _ hmif3 => exact absurd hmif3 matchClause_nil_false
          | conHit _ _ _ _ _ _ _ _ _ _ hbf =>
            rcases eval_con_inv hbf with ⟨pvs, hpvs, hpeq⟩
            rcases evalList_2_inv hpvs with ⟨pn, pt, rfl, hpn, hpt⟩
            rcases eval_con_inv hpn with ⟨lvs, hlvs, hleq⟩
            rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
            cases eval_var_eq hl1 rfl
            rcases eval_con_inv hl2 with ⟨nvs, hnvs, hneq⟩
            rw [evalList_nil_inv hnvs] at hneq; injection hneq with hneq'; subst hneq'
            injection hleq with hpn_eq; subst hpn_eq
            rcases eval_con_inv hpt with ⟨tvs, htvs, hteq⟩
            rw [evalList_nil_inv htvs] at hteq; injection hteq with hteq'; subst hteq'
            injection hpeq with hw; subst hw
            exact WFInputItem.pending [vname] (Val.con "True" []) (by simp [hname_wf]) (Or.inl rfl)
      | conMiss _ _ _ _ _ _ _ _ hm2' =>
        cases hm2' with
        | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
        | conHit _ _ _ _ _ _ _ _ _ _ hb2f =>
          -- 3. thm
          rcases eval_matchE_inv hb2f with ⟨_, _, hm3⟩
          cases hm3 with
          | conHit _ _ _ _ _ _ _ _ _ _ hb =>
            rcases eval_letE_inv hb with ⟨_, _, hl2⟩
            rcases eval_letE_inv hl2 with ⟨vname, hvname, hl3⟩
            rcases eval_global_inv hvname with ⟨_, _, h1vs, h1l, _, h1b⟩
            rw [hp.l_rd_name_ref] at h1l; injection h1l with h1d; subst h1d
            rcases evalList_3_inv h1vs with ⟨gn, gst, gv1, rfl, hgn, hgst, _⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
            have hname_wf := eval_rd_name_ref_inv hp lineNo st gv1 vname hst h1b
            rcases eval_letE_inv hl3 with ⟨vus, hvus, hl4⟩
            rcases eval_global_inv hvus with ⟨_, _, h2vs, h2l, _, h2b⟩
            rw [hp.l_rd_names] at h2l; injection h2l with h2d; subst h2d
            rcases evalList_3_inv h2vs with ⟨gn, gst, gv2, rfl, hgn, hgst, _⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
            rcases eval_rd_names_inv hp lineNo st gv2 vus hst h2b with ⟨us, rfl, hus_wf⟩
            rcases eval_letE_inv hl4 with ⟨vty, hvty, hl5⟩
            rcases eval_global_inv hvty with ⟨_, _, h3vs, h3l, _, h3b⟩
            rw [hp.l_rd_expr_ref] at h3l; injection h3l with h3d; subst h3d
            rcases evalList_3_inv h3vs with ⟨gn, gst, gv3, rfl, hgn, hgst, _⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
            have hty_wf := eval_rd_expr_ref_inv hp lineNo st gv3 vty hst h3b
            rcases eval_letE_inv hl5 with ⟨vval, hvval, hl6⟩
            rcases eval_global_inv hvval with ⟨_, _, h4vs, h4l, _, h4b⟩
            rw [hp.l_rd_expr_ref] at h4l; injection h4l with h4d; subst h4d
            rcases evalList_3_inv h4vs with ⟨gn, gst, gv4, rfl, hgn, hgst, _⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
            have hval_wf := eval_rd_expr_ref_inv hp lineNo st gv4 vval hst h4b
            rcases eval_letE_inv hl6 with ⟨_, _, hpl⟩
            rcases eval_global_inv hpl with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
            rw [hp.l_rd_plain] at hplook; injection hplook with hpd; subst hpd
            rcases evalList_6_inv hpvs with ⟨p1, p2, p3, p4, p5, p6, rfl, hp1, hp2, hp3, hp4, hp5, hp6⟩
            rcases eval_con_inv hp1 with ⟨k1, hk1, hr1⟩; rw [evalList_nil_inv hk1] at hr1; injection hr1 with hk1'; subst hk1'
            cases eval_var_eq hp2 rfl; cases eval_var_eq hp3 rfl; cases eval_var_eq hp4 rfl
            rcases eval_con_inv hp5 with ⟨s5, hs5, hr5⟩
            rcases evalList_1_inv hs5 with ⟨sv, rfl, hsv⟩; cases eval_var_eq hsv rfl
            injection hr5 with hp5_eq; subst hp5_eq
            rcases eval_con_inv hp6 with ⟨k6, hk6, hr6⟩; rw [evalList_nil_inv hk6] at hr6; injection hr6 with hk6'; subst hk6'
            exact eval_rd_plain_inv _ vname vty _ _ w us (Or.inr (Or.inr (Or.inl rfl))) hname_wf hus_wf hty_wf
              (Or.inr ⟨vval, rfl, hval_wf⟩) WFHint.noHint hpbody
          | conMiss _ _ _ _ _ _ _ _ hm3' =>
            cases hm3' with
            | conMiss _ _ _ _ _ _ _ _ hm3'' => exact absurd hm3'' matchClause_nil_false
            | conHit _ _ _ _ _ _ _ _ _ _ hb3f =>
              -- 4. opaque
              rcases eval_matchE_inv hb3f with ⟨_, _, hm4⟩
              cases hm4 with
              | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                rcases eval_letE_inv hb with ⟨_, _, hl2⟩
                rcases eval_letE_inv hl2 with ⟨vname, hvname, hl3⟩
                rcases eval_global_inv hvname with ⟨_, _, h1vs, h1l, _, h1b⟩
                rw [hp.l_rd_name_ref] at h1l; injection h1l with h1d; subst h1d
                rcases evalList_3_inv h1vs with ⟨gn, gst, gv1, rfl, hgn, hgst, _⟩
                cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                have hname_wf := eval_rd_name_ref_inv hp lineNo st gv1 vname hst h1b
                rcases eval_letE_inv hl3 with ⟨vus, hvus, hl4⟩
                rcases eval_global_inv hvus with ⟨_, _, h2vs, h2l, _, h2b⟩
                rw [hp.l_rd_names] at h2l; injection h2l with h2d; subst h2d
                rcases evalList_3_inv h2vs with ⟨gn, gst, gv2, rfl, hgn, hgst, _⟩
                cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                rcases eval_rd_names_inv hp lineNo st gv2 vus hst h2b with ⟨us, rfl, hus_wf⟩
                rcases eval_letE_inv hl4 with ⟨vty, hvty, hl5⟩
                rcases eval_global_inv hvty with ⟨_, _, h3vs, h3l, _, h3b⟩
                rw [hp.l_rd_expr_ref] at h3l; injection h3l with h3d; subst h3d
                rcases evalList_3_inv h3vs with ⟨gn, gst, gv3, rfl, hgn, hgst, _⟩
                cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                have hty_wf := eval_rd_expr_ref_inv hp lineNo st gv3 vty hst h3b
                rcases eval_letE_inv hl5 with ⟨vval, hvval, hl6⟩
                rcases eval_global_inv hvval with ⟨_, _, h4vs, h4l, _, h4b⟩
                rw [hp.l_rd_expr_ref] at h4l; injection h4l with h4d; subst h4d
                rcases evalList_3_inv h4vs with ⟨gn, gst, gv4, rfl, hgn, hgst, _⟩
                cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                have hval_wf := eval_rd_expr_ref_inv hp lineNo st gv4 vval hst h4b
                rcases eval_letE_inv hl6 with ⟨_, _, hl7⟩
                rcases eval_letE_inv hl7 with ⟨_, _, hif⟩
                rcases eval_matchE_inv hif with ⟨_, _, hmif⟩
                cases hmif with
                | conHit _ _ _ _ _ _ _ _ _ _ hbt =>
                  rcases eval_con_inv hbt with ⟨pvs, hpvs, hpeq⟩
                  rcases evalList_2_inv hpvs with ⟨pn, pt, rfl, hpn, hpt⟩
                  rcases eval_con_inv hpn with ⟨lvs, hlvs, hleq⟩
                  rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
                  cases eval_var_eq hl1 rfl
                  rcases eval_con_inv hl2 with ⟨nvs, hnvs, hneq⟩
                  rw [evalList_nil_inv hnvs] at hneq; injection hneq with hneq'; subst hneq'
                  injection hleq with hpn_eq; subst hpn_eq
                  rcases eval_con_inv hpt with ⟨tvs, htvs, hteq⟩
                  rw [evalList_nil_inv htvs] at hteq; injection hteq with hteq'; subst hteq'
                  injection hpeq with hw; subst hw
                  exact WFInputItem.pending [vname] (Val.con "True" []) (by simp [hname_wf]) (Or.inl rfl)
                | conMiss _ _ _ _ _ _ _ _ hmif2 =>
                  cases hmif2 with
                  | conMiss _ _ _ _ _ _ _ _ hmif3 => exact absurd hmif3 matchClause_nil_false
                  | conHit _ _ _ _ _ _ _ _ _ _ hbf =>
                    rcases eval_global_inv hbf with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
                    rw [hp.l_rd_plain] at hplook; injection hplook with hpd; subst hpd
                    rcases evalList_6_inv hpvs with ⟨p1, p2, p3, p4, p5, p6, rfl, hp1, hp2, hp3, hp4, hp5, hp6⟩
                    rcases eval_con_inv hp1 with ⟨k1, hk1, hr1⟩; rw [evalList_nil_inv hk1] at hr1; injection hr1 with hk1'; subst hk1'
                    cases eval_var_eq hp2 rfl; cases eval_var_eq hp3 rfl; cases eval_var_eq hp4 rfl
                    rcases eval_con_inv hp5 with ⟨s5, hs5, hr5⟩
                    rcases evalList_1_inv hs5 with ⟨sv, rfl, hsv⟩; cases eval_var_eq hsv rfl
                    injection hr5 with hp5_eq; subst hp5_eq
                    rcases eval_con_inv hp6 with ⟨k6, hk6, hr6⟩; rw [evalList_nil_inv hk6] at hr6; injection hr6 with hk6'; subst hk6'
                    exact eval_rd_plain_inv _ vname vty _ _ w us (Or.inr (Or.inr (Or.inr rfl))) hname_wf hus_wf hty_wf
                      (Or.inr ⟨vval, rfl, hval_wf⟩) WFHint.noHint hpbody
              | conMiss _ _ _ _ _ _ _ _ hm4' =>
                cases hm4' with
                | conMiss _ _ _ _ _ _ _ _ hm4'' => exact absurd hm4'' matchClause_nil_false
                | conHit _ _ _ _ _ _ _ _ _ _ hb4f =>
                  -- 5. quot
                  rcases eval_matchE_inv hb4f with ⟨_, _, hm5⟩
                  cases hm5 with
                  | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                    rcases eval_letE_inv hb with ⟨_, _, hl2⟩
                    rcases eval_letE_inv hl2 with ⟨vname, hvname, hl3⟩
                    rcases eval_global_inv hvname with ⟨_, _, h1vs, h1l, _, h1b⟩
                    rw [hp.l_rd_name_ref] at h1l; injection h1l with h1d; subst h1d
                    rcases evalList_3_inv h1vs with ⟨gn, gst, gv1, rfl, hgn, hgst, _⟩
                    cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                    have hname_wf := eval_rd_name_ref_inv hp lineNo st gv1 vname hst h1b
                    rcases eval_letE_inv hl3 with ⟨vus, hvus, hl4⟩
                    rcases eval_global_inv hvus with ⟨_, _, h2vs, h2l, _, h2b⟩
                    rw [hp.l_rd_names] at h2l; injection h2l with h2d; subst h2d
                    rcases evalList_3_inv h2vs with ⟨gn, gst, gv2, rfl, hgn, hgst, _⟩
                    cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                    rcases eval_rd_names_inv hp lineNo st gv2 vus hst h2b with ⟨us, rfl, hus_wf⟩
                    rcases eval_letE_inv hl4 with ⟨vty, hvty, hl5⟩
                    rcases eval_global_inv hvty with ⟨_, _, h3vs, h3l, _, h3b⟩
                    rw [hp.l_rd_expr_ref] at h3l; injection h3l with h3d; subst h3d
                    rcases evalList_3_inv h3vs with ⟨gn, gst, gv3, rfl, hgn, hgst, _⟩
                    cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
                    have hty_wf := eval_rd_expr_ref_inv hp lineNo st gv3 vty hst h3b
                    rcases eval_letE_inv hl5 with ⟨vq, hvq, hchk⟩
                    rcases eval_global_inv hvq with ⟨_, _, h4vs, h4l, _, h4b⟩
                    rw [hp.l_rd_quot_kind] at h4l; injection h4l with h4d; subst h4d
                    rcases evalList_2_inv h4vs with ⟨gn, gv4, rfl, hgn, _⟩
                    cases eval_var_eq hgn rfl
                    have hq_wf := eval_rd_quot_kind_inv hp lineNo gv4 vq h4b
                    rcases eval_con_inv hchk with ⟨cvs, hcvs, hceq⟩
                    rcases evalList_3_inv hcvs with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
                    cases eval_var_eq hc1 rfl
                    rcases eval_con_inv hc2 with ⟨lvs, hlvs, hleq⟩
                    rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
                    cases eval_var_eq hl1 rfl
                    rcases eval_con_inv hl2 with ⟨nvs, hnvs, hneq⟩
                    rw [evalList_nil_inv hnvs] at hneq; injection hneq with hneq'; subst hneq'
                    injection hleq with hc2_eq; subst hc2_eq
                    rcases eval_con_inv hc3 with ⟨qvs, hqvs, hqeq⟩
                    rcases evalList_4_inv hqvs with ⟨q1, q2, q3, q4, rfl, hq1, hq2, hq3, hq4⟩
                    cases eval_var_eq hq1 rfl; cases eval_var_eq hq2 rfl
                    cases eval_var_eq hq3 rfl; cases eval_var_eq hq4 rfl
                    injection hqeq with hc3_eq; subst hc3_eq
                    injection hceq with hw; subst hw
                    exact WFInputItem.check vname _ [vname] hname_wf (by simp [hname_wf])
                      (WFDecl.quot vname vty vq us hname_wf hus_wf hty_wf hq_wf)
                  | conMiss _ _ _ _ _ _ _ _ hm5' =>
                    cases hm5' with
                    | conMiss _ _ _ _ _ _ _ _ hm5'' => exact absurd hm5'' matchClause_nil_false
                    | conHit _ _ _ _ _ _ _ _ _ _ hb5f =>
                      -- 6. inductive
                      rcases eval_matchE_inv hb5f with ⟨_, _, hm6⟩
                      cases hm6 with
                      | conHit _ _ _ _ _ _ _ _ _ _ hb =>
                        rcases eval_global_inv hb with ⟨ivs, id, hivs, hilook, _, hibody⟩
                        rw [hp.l_rd_inductive] at hilook; injection hilook with hid; subst hid
                        rcases evalList_3_inv hivs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
                        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
                        exact eval_rd_inductive_inv hp lineNo st v w hst hibody
                      | conMiss _ _ _ _ _ _ _ _ hm6' =>
                        cases hm6' with
                        | conMiss _ _ _ _ _ _ _ _ hm6'' => exact absurd hm6'' matchClause_nil_false
                        | conHit _ _ _ _ _ _ _ _ _ _ hb6f =>
                          exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hb6f)

private theorem eval_rd_add_item_inv {p : Prog} (hp : ReadProg p)
    (st item st' : Val) (hst : StateOk hp st) (hit : WFInputItem item)
    (h : Eval p [("st", st), ("item", item)] fn_rd_add_item.body (Result.val st')) :
    StateOk hp st' := by
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, hfmt, hns, hls, hes, hns0, hls0, hitems⟩
  rcases eval_matchE_inv h with ⟨vst, hvst, hm⟩; cases eval_var_eq hvst rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hm
  rcases eval_con_inv hb with ⟨svs, hsvs, hseq⟩
  rcases evalList_5_inv hsvs with ⟨s0, s1, s2, s3, s4, rfl, hs0, hs1, hs2, hs3, hs4⟩
  cases eval_var_eq hs0 rfl; cases eval_var_eq hs1 rfl; cases eval_var_eq hs2 rfl; cases eval_var_eq hs3 rfl
  rcases eval_con_inv hs4 with ⟨cvs, hcvs, hceq⟩
  rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
  cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
  injection hceq with hs4_eq; subst hs4_eq
  injection hseq with hst'_eq
  refine ⟨fmt, ns, ls, es, item :: items, hst'_eq, hfmt, hns, hls, hes, hns0, hls0, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hr; exact hit; exact hitems x hr

private theorem eval_rd_index_record_inv {p : Prog} (hp : ReadProg p)
    (lineNo fields key st st' : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("fields", fields), ("key", key), ("st", st)]
      fn_rd_index_record.body (Result.val st')) :
    StateOk hp st' := by
  rcases eval_matchE_inv h with ⟨_, _, hm⟩
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm' =>
    cases hm' with
    | conHit _ _ _ _ _ _ _ _ _ _ hbf =>
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hbf)
    | conMiss _ _ _ _ _ _ _ _ hm'' => exact absurd hm'' matchClause_nil_false
  | conHit _ _ _ _ _ _ _ _ _ _ hbt =>
    rcases eval_letE_inv hbt with ⟨vidx, _, hl2⟩
    rcases eval_letE_inv hl2 with ⟨vother, _, hmo⟩
    rcases eval_matchE_inv hmo with ⟨vo, hvo, hmoth⟩
    cases eval_var_eq hvo rfl
    cases hmoth with
    | conMiss _ _ _ _ _ _ _ _ hm_nil => exact absurd hm_nil matchClause_nil_false
    | conHit _ _ _ _ _ _ fargs _ hfeq hflen hbf =>
      rcases vargs_2_of_len2 hflen with ⟨vkind, vpay, rfl⟩; subst hfeq
      rcases eval_matchE_inv hbf with ⟨_, _, hm1⟩
      cases hm1 with
      | conHit _ _ _ _ _ _ _ _ _ _ hbn =>
        rcases eval_global_inv hbn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
        rw [hp.l_rd_name_record] at hnlook; injection hnlook with hnd; subst hnd
        rcases evalList_5_inv hnvs with ⟨g1, g2, g3, g4, g5, rfl, hg1, hg2, hg3, hg4, hg5⟩
        cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg3 rfl
        cases eval_var_eq hg4 rfl; cases eval_var_eq hg5 rfl
        exact eval_rd_name_record_inv hp lineNo st vidx vkind vpay st' hst hnbody
      | conMiss _ _ _ _ _ _ _ _ hm1' =>
        cases hm1' with
        | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
        | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
          rcases eval_matchE_inv hb1f with ⟨_, _, hm2⟩
          cases hm2 with
          | conHit _ _ _ _ _ _ _ _ _ _ hbl =>
            rcases eval_global_inv hbl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
            rw [hp.l_rd_level_record] at hllook; injection hllook with hld; subst hld
            rcases evalList_5_inv hlvs with ⟨g1, g2, g3, g4, g5, rfl, hg1, hg2, hg3, hg4, hg5⟩
            cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg3 rfl
            cases eval_var_eq hg4 rfl; cases eval_var_eq hg5 rfl
            exact eval_rd_level_record_inv hp lineNo st vidx vkind vpay st' hst hlbody
          | conMiss _ _ _ _ _ _ _ _ hm2' =>
            cases hm2' with
            | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
            | conHit _ _ _ _ _ _ _ _ _ _ hbe =>
              rcases eval_global_inv hbe with ⟨evs, ed, hevs, helook, _, hebody⟩
              rw [hp.l_rd_expr_record] at helook; injection helook with hed; subst hed
              rcases evalList_5_inv hevs with ⟨g1, g2, g3, g4, g5, rfl, hg1, hg2, hg3, hg4, hg5⟩
              cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg3 rfl
              cases eval_var_eq hg4 rfl; cases eval_var_eq hg5 rfl
              exact eval_rd_expr_record_inv hp lineNo st vidx vkind vpay st' hst hebody

private theorem eval_rd_record_inv {p : Prog} (hp : ReadProg p)
    (lineNo v st st' : Val) (hst : StateOk hp st)
    (h : Eval p [("n", lineNo), ("v", v), ("st", st)] fn_rd_record.body (Result.val st')) :
    StateOk hp st' := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ oargs _ hoeq holen hbo =>
    rcases vargs_1_of_len1 holen with ⟨vf, rfl⟩; subst hoeq
    rcases eval_matchE_inv hbo with ⟨_, _, hm1⟩
    cases hm1 with
    | conHit _ _ _ _ _ _ _ _ _ _ hbie =>
      rcases eval_global_inv hbie with ⟨ivs, id, hivs, hilook, _, hibody⟩
      rw [hp.l_rd_index_record] at hilook; injection hilook with hid; subst hid
      rcases evalList_4_inv hivs with ⟨g1, g2, g3, g4, rfl, hg1, hg2, _, hg4⟩
      cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg4 rfl
      exact eval_rd_index_record_inv hp lineNo vf g3 st st' hst hibody
    | conMiss _ _ _ _ _ _ _ _ hm1' =>
      cases hm1' with
      | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
      | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
        rcases eval_matchE_inv hb1f with ⟨_, _, hm2⟩
        cases hm2 with
        | conHit _ _ _ _ _ _ _ _ _ _ hbin =>
          rcases eval_global_inv hbin with ⟨ivs, id, hivs, hilook, _, hibody⟩
          rw [hp.l_rd_index_record] at hilook; injection hilook with hid; subst hid
          rcases evalList_4_inv hivs with ⟨g1, g2, g3, g4, rfl, hg1, hg2, _, hg4⟩
          cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg4 rfl
          exact eval_rd_index_record_inv hp lineNo vf g3 st st' hst hibody
        | conMiss _ _ _ _ _ _ _ _ hm2' =>
          cases hm2' with
          | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
          | conHit _ _ _ _ _ _ _ _ _ _ hb2f =>
            rcases eval_matchE_inv hb2f with ⟨_, _, hm3⟩
            cases hm3 with
            | conHit _ _ _ _ _ _ _ _ _ _ hbil =>
              rcases eval_global_inv hbil with ⟨ivs, id, hivs, hilook, _, hibody⟩
              rw [hp.l_rd_index_record] at hilook; injection hilook with hid; subst hid
              rcases evalList_4_inv hivs with ⟨g1, g2, g3, g4, rfl, hg1, hg2, _, hg4⟩
              cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg4 rfl
              exact eval_rd_index_record_inv hp lineNo vf g3 st st' hst hibody
            | conMiss _ _ _ _ _ _ _ _ hm3' =>
              cases hm3' with
              | conMiss _ _ _ _ _ _ _ _ hm3'' => exact absurd hm3'' matchClause_nil_false
              | conHit _ _ _ _ _ _ _ _ _ _ hb3f =>
                rcases eval_matchE_inv hb3f with ⟨vf', hvf', hmf⟩
                cases eval_var_eq hvf' rfl
                cases hmf with
                | conMiss _ _ _ _ _ _ _ _ hmf2 =>
                  cases hmf2 with
                  | conHit _ _ _ _ _ _ _ _ _ _ hbnil =>
                    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hbnil)
                  | conMiss _ _ _ _ _ _ _ _ hmf3 => exact absurd hmf3 matchClause_nil_false
                | conHit _ _ _ _ _ _ cargs _ hceq hclen hbc =>
                  rcases vargs_2_of_len2 hclen with ⟨vf1, vrest, rfl⟩; subst hceq
                  rcases eval_matchE_inv hbc with ⟨vr, hvr, hmr⟩
                  cases eval_var_eq hvr rfl
                  cases hmr with
                  | conMiss _ _ _ _ _ _ _ _ hmr_def =>
                    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hmr_def))
                  | conHit _ _ _ _ _ _ nargs _ hneq hnlen hbn =>
                    rw [vargs_nil_of_len0 hnlen] at hneq; subst hneq
                    rcases eval_matchE_inv hbn with ⟨vf1', hvf1', hmf1⟩
                    cases eval_var_eq hvf1' rfl
                    cases hmf1 with
                    | conMiss _ _ _ _ _ _ _ _ hmf1' => exact absurd hmf1' matchClause_nil_false
                    | conHit _ _ _ _ _ _ fargs _ hfeq hflen hbf1 =>
                      rcases vargs_2_of_len2 hflen with ⟨vkind, vpay, rfl⟩; subst hfeq
                      rcases eval_global_inv hbf1 with ⟨avs, ad, havs, halook, _, habody⟩
                      rw [hp.l_rd_add_item] at halook; injection halook with had; subst had
                      rcases evalList_2_inv havs with ⟨ast, ait, rfl, hast, hait⟩
                      cases eval_var_eq hast rfl
                      rcases eval_global_inv hait with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
                      rw [hp.l_rd_decl] at hdlook; injection hdlook with hdd; subst hdd
                      rcases evalList_4_inv hdvs with ⟨g1, g2, g3, g4, rfl, hg1, hg2, hg3, hg4⟩
                      cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl
                      cases eval_var_eq hg3 rfl; cases eval_var_eq hg4 rfl
                      have hit_wf := eval_rd_decl_inv hp lineNo st vkind vpay ait hst hdbody
                      exact eval_rd_add_item_inv hp st ait st' hst hit_wf habody

/-- **O-READ-1 (Theorem 3.1): Chunking equivalence (left-fold property) of `read-lines`**
    directly on `Lean4Lisp.Kernel.prog`.
    Evaluating `read-lines` on `xs ++ ys` splits into evaluating `read-lines` on `xs`
    followed by `ys` at line number `n + xs.length`, and conversely. -/
theorem O_READ_1_read_lines_fold :
    ∀ (xs ys : List Val) (n : Int) (st : Val),
    (∀ st'',
      Eval prog [("lines", encodeList (xs ++ ys)), ("n", Val.int n), ("st", st)]
        fn_read_lines.body (Result.val st'') →
      ∃ st',
        Eval prog [("lines", encodeList xs), ("n", Val.int n), ("st", st)]
          fn_read_lines.body (Result.val st') ∧
        Eval prog [("lines", encodeList ys), ("n", Val.int (n + xs.length)), ("st", st')]
          fn_read_lines.body (Result.val st'')) ∧
    (∀ st' r,
      Eval prog [("lines", encodeList xs), ("n", Val.int n), ("st", st)]
        fn_read_lines.body (Result.val st') →
      Eval prog [("lines", encodeList ys), ("n", Val.int (n + xs.length)), ("st", st')]
        fn_read_lines.body r →
      Eval prog [("lines", encodeList (xs ++ ys)), ("n", Val.int n), ("st", st)]
        fn_read_lines.body r)
  | [], ys, n, st => by
    refine ⟨?_, ?_⟩
    · intro st'' h
      refine ⟨st, ?_, ?_⟩
      · exact Eval.matchE _ _ _ _ _ (Eval.var _ "lines" _ rfl)
          (MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl (Eval.var _ "st" _ rfl))
      · simp only [List.length_nil, Int.ofNat_zero, Int.add_zero]
        exact h
    · intro st' r h1 h2
      rcases eval_matchE_inv h1 with ⟨vl, hvl, hm⟩; cases eval_var_eq hvl rfl
      have hb := matchClause_con_hit rfl hm
      cases eval_var_eq hb rfl
      simp only [List.length_nil, Int.ofNat_zero, Int.add_zero] at h2
      exact h2
  | v :: rest, ys, n, st => by
    have ih := O_READ_1_read_lines_fold rest ys (n + 1)
    refine ⟨?_, ?_⟩
    · intro st'' h
      rcases eval_matchE_inv h with ⟨vl, hvl, hm⟩; cases eval_var_eq hvl rfl
      have hb := matchClause_con_hit (vargs := [v, encodeList (rest ++ ys)]) rfl (matchClause_con_miss (by decide) hm)
      rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [lookup_read_lines] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_3_inv hgvs with ⟨gr, gn1, gst1, rfl, hgr, hgn1, hgst1⟩
      cases eval_var_eq hgr rfl
      rcases eval_prim_inv hgn1 with ⟨pvs, hpvs, hprim⟩
      rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
      cases eval_var_eq hp1 rfl
      have hp2' := eval_int_inv hp2; injection hp2' with hp2''; subst hp2''
      simp only [evalPrim] at hprim; injection hprim with hgn1_eq; subst hgn1_eq
      rcases (ih gst1).1 st'' hgbody with ⟨st', hst', hst''⟩
      refine ⟨st', ?_, ?_⟩
      · refine Eval.matchE _ _ _ _ _ (Eval.var _ "lines" _ rfl)
          (MatchClause.conMiss _ _ _ _ _ _ _ (fun _ heq => by injection heq with h; exact absurd h (by decide))
            (MatchClause.conHit _ _ _ _ _ _ [v, encodeList rest] _ rfl rfl ?_))
        refine Eval.global _ "read-lines" _ [encodeList rest, Val.int (n + 1), gst1] fn_read_lines _ ?_
          lookup_read_lines rfl hst'
        refine EvalList.cons _ _ _ _ _ (Eval.var _ "rest" _ rfl)
          (EvalList.cons _ _ _ _ _ (Eval.prim _ "+" _ [Val.int n, Val.int 1] _
            (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl)
              (EvalList.cons _ _ _ _ _ (Eval.int _ 1) (EvalList.nil _))) rfl)
            (EvalList.cons _ _ _ _ _ ?_ (EvalList.nil _)))
        -- hgst1 evaluates rd-record n (rd-json n v) st in env with v, rest, lines=v::(rest++ys), n, st
        -- The exact same sub-expression evaluates to gst1 when lines=v::rest (it never references lines!)
        rcases eval_global_inv hgst1 with ⟨rvs, rd, hrvs, hrlook, hrl, hrbody⟩
        rcases evalList_3_inv hrvs with ⟨rn, rj, rst, rfl, hrn, hrj, hrst⟩
        cases eval_var_eq hrn rfl; cases eval_var_eq hrst rfl
        rcases eval_global_inv hrj with ⟨jvs, jd, hjvs, hjlook, hjl, hjbody⟩
        rcases evalList_2_inv hjvs with ⟨jn, jv, rfl, hjn, hjv⟩
        cases eval_var_eq hjn rfl; cases eval_var_eq hjv rfl
        exact Eval.global _ "rd-record" _ [Val.int n, rj, st] rd _
          (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl)
            (EvalList.cons _ _ _ _ _
              (Eval.global _ "rd-json" _ [Val.int n, v] jd _
                (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl)
                  (EvalList.cons _ _ _ _ _ (Eval.var _ "v" _ rfl) (EvalList.nil _)))
                hjlook hjl hjbody)
              (EvalList.cons _ _ _ _ _ (Eval.var _ "st" _ rfl) (EvalList.nil _))))
          hrlook hrl hrbody
      · have hlen : n + ((v :: rest).length : Int) = (n + 1) + (rest.length : Int) := by
          simp [List.length_cons]; omega
        rw [hlen]; exact hst''
    · intro st' r h1 h2
      rcases eval_matchE_inv h1 with ⟨vl, hvl, hm⟩; cases eval_var_eq hvl rfl
      have hb := matchClause_con_hit (vargs := [v, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
      rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [lookup_read_lines] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_3_inv hgvs with ⟨gr, gn1, gst1, rfl, hgr, hgn1, hgst1⟩
      cases eval_var_eq hgr rfl
      rcases eval_prim_inv hgn1 with ⟨pvs, hpvs, hprim⟩
      rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
      cases eval_var_eq hp1 rfl
      have hp2' := eval_int_inv hp2; injection hp2' with hp2''; subst hp2''
      simp only [evalPrim] at hprim; injection hprim with hgn1_eq; subst hgn1_eq
      have hlen : n + ((v :: rest).length : Int) = (n + 1) + (rest.length : Int) := by
        simp [List.length_cons]; omega
      rw [hlen] at h2
      have hrec := (ih gst1).2 st' r hgbody h2
      refine Eval.matchE _ _ _ _ _ (Eval.var _ "lines" _ rfl)
        (MatchClause.conMiss _ _ _ _ _ _ _ (fun _ heq => by injection heq with h; exact absurd h (by decide))
          (MatchClause.conHit _ _ _ _ _ _ [v, encodeList (rest ++ ys)] _ rfl rfl ?_))
      refine Eval.global _ "read-lines" _ [encodeList (rest ++ ys), Val.int (n + 1), gst1] fn_read_lines _ ?_
        lookup_read_lines rfl hrec
      refine EvalList.cons _ _ _ _ _ (Eval.var _ "rest" _ rfl)
        (EvalList.cons _ _ _ _ _ (Eval.prim _ "+" _ [Val.int n, Val.int 1] _
          (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl)
            (EvalList.cons _ _ _ _ _ (Eval.int _ 1) (EvalList.nil _))) rfl)
          (EvalList.cons _ _ _ _ _ ?_ (EvalList.nil _)))
      rcases eval_global_inv hgst1 with ⟨rvs, rd, hrvs, hrlook, hrl, hrbody⟩
      rcases evalList_3_inv hrvs with ⟨rn, rj, rst, rfl, hrn, hrj, hrst⟩
      cases eval_var_eq hrn rfl; cases eval_var_eq hrst rfl
      rcases eval_global_inv hrj with ⟨jvs, jd, hjvs, hjlook, hjl, hjbody⟩
      rcases evalList_2_inv hjvs with ⟨jn, jv, rfl, hjn, hjv⟩
      cases eval_var_eq hjn rfl; cases eval_var_eq hjv rfl
      exact Eval.global _ "rd-record" _ [Val.int n, rj, st] rd _
        (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl)
          (EvalList.cons _ _ _ _ _
            (Eval.global _ "rd-json" _ [Val.int n, v] jd _
              (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl)
                (EvalList.cons _ _ _ _ _ (Eval.var _ "v" _ rfl) (EvalList.nil _)))
              hjlook hjl hjbody)
            (EvalList.cons _ _ _ _ _ (Eval.var _ "st" _ rfl) (EvalList.nil _))))
        hrlook hrl hrbody

/-! ### 10b. Independent declarative denotational specification (Lean 4 export format 3.1.0, M-1..M-7) -/

/-- Pure index tables mapping natural-number indices to decoded KC values (M-1). -/
abbrev NameTable := Nat → Option Val
abbrev LevelTable := Nat → Option Val
abbrev ExprTable := Nat → Option Val

/-- Functional extension of an index table at a single natural index. -/
def tableUpdate (t : Nat → Option Val) (idx : Nat) (v : Val) : Nat → Option Val :=
  fun j => if j = idx then some v else t j

/-- Declarative reader state: index tables and decoded declaration items in file order. -/
structure DeclReadState where
  names  : NameTable
  levels : LevelTable
  exprs  : ExprTable
  items  : List Val

/-- Initial declarative reader state (RD-9):
    name index 0 ↦ `(Anon)`, level index 0 ↦ `(Zero)`, empty expression table, empty items. -/
def initDeclState : DeclReadState where
  names  := fun i => if i = 0 then some (Val.con "Anon" []) else none
  levels := fun i => if i = 0 then some (Val.con "Zero" []) else none
  exprs  := fun _ => none
  items  := []

/-- Declarative JSON object exact-key predicate (RD-6): `v = JObj kvs`, `kvs.length = reqKeys.length`,
    and every required string key appears in `kvs`. -/
def JsonObjExact (v : Val) (reqKeys : List String) (kvs : List (Val × Val)) : Prop :=
  v = Val.con "JObj" [encodeFields kvs] ∧
  kvs.length = reqKeys.length ∧
  ∀ k ∈ reqKeys, encodeStr k ∈ kvs.map Prod.fst

/-- Declarative field membership in a JSON object's field list. -/
def FieldVal (kvs : List (Val × Val)) (k : String) (v : Val) : Prop :=
  (encodeStr k, v) ∈ kvs

/-- Independent declarative header specification (RD-1, RD-2):
    `{"meta": {"format": {"version": "3.1.p", ...}, ...}}`. -/
def DenotesHeader (v : Val) : Prop :=
  ∃ mfields ffields : List (Val × Val), ∃ cs : List Int,
    v = Val.con "JObj" [encodeFields [(encodeStr "meta", Val.con "JObj" [encodeFields mfields])]] ∧
    FieldVal mfields "format" (Val.con "JObj" [encodeFields ffields]) ∧
    FieldVal ffields "version" (Val.con "JStr" [encodeIntList cs]) ∧
    ValidVersionStr cs

/-- JSON natural number `JInt idx` denoting `idx : Nat` (RD-7, RD-8). -/
def DenotesNat (v : Val) (n : Nat) : Prop :=
  v = Val.con "JInt" [Val.int n]

/-- JSON boolean `JTrue` / `JFalse` denoting `(True)` / `(False)` (RD-7). -/
def DenotesBool (v b : Val) : Prop :=
  (v = Val.con "JTrue" [] ∧ b = Val.con "True" []) ∨
  (v = Val.con "JFalse" [] ∧ b = Val.con "False" [])

/-- JSON string `JStr s` denoting codepoint list `s` (RD-7). -/
def DenotesString (v s : Val) : Prop :=
  v = Val.con "JStr" [s]

/-- JSON array `JArr (encodeList vs)` denoting element list `vs` (RD-7). -/
def DenotesArray (v : Val) (vs : List Val) : Prop :=
  v = Val.con "JArr" [encodeList vs]

/-- JSON nat-string (RD-12): non-empty ASCII digits, no leading zero except `"0"`. -/
def DenotesNatString (v : Val) (n : Int) : Prop :=
  ∃ cs : List Int,
    v = Val.con "JStr" [encodeIntList cs] ∧
    IsAsciiDigits cs ∧
    (cs.length > 1 → cs.head? ≠ some 48) ∧
    n = digitsVal cs

/-- Index reference resolving in a table (RD-10, M-1). -/
def DenotesRef (t : Nat → Option Val) (v x : Val) : Prop :=
  ∃ idx : Nat, v = Val.con "JInt" [Val.int idx] ∧ t idx = some x

/-- Pairwise relation on two lists. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)

/-- Pairwise resolution of a list of JSON index references. -/
def DenotesRefList (t : Nat → Option Val) (vs xs : List Val) : Prop :=
  Forall₂ (DenotesRef t) vs xs

/-- JSON array of name references. -/
def DenotesNames (names : NameTable) (v : Val) (xs : List Val) : Prop :=
  ∃ vs : List Val, DenotesArray v vs ∧ DenotesRefList names vs xs

/-- JSON array of level references. -/
def DenotesLevels (levels : LevelTable) (v : Val) (xs : List Val) : Prop :=
  ∃ vs : List Val, DenotesArray v vs ∧ DenotesRefList levels vs xs

/-- Binder info enum (RD-11). -/
def DenotesBinderInfo (v : Val) : Prop :=
  v = Val.con "JStr" [encodeStr "default"] ∨
  v = Val.con "JStr" [encodeStr "implicit"] ∨
  v = Val.con "JStr" [encodeStr "strictImplicit"] ∨
  v = Val.con "JStr" [encodeStr "instImplicit"]

/-- Definition reducibility hints (RD-11). -/
def DenotesHint (v h : Val) : Prop :=
  (v = Val.con "JStr" [encodeStr "opaque"] ∧ h = Val.con "HintOpaque" []) ∨
  (v = Val.con "JStr" [encodeStr "abbrev"] ∧ h = Val.con "HintAbbrev" []) ∨
  (∃ kvs rv, ∃ n : Nat,
    JsonObjExact v ["regular"] kvs ∧
    FieldVal kvs "regular" rv ∧ DenotesNat rv n ∧
    h = Val.con "HintRegular" [Val.int n])

/-- Safety enum (RD-11): `"safe"` ↦ `(True)`, `"unsafe"` | `"partial"` ↦ `(False)`. -/
def DenotesSafety (v s : Val) : Prop :=
  (v = Val.con "JStr" [encodeStr "safe"] ∧ s = Val.con "True" []) ∨
  ((v = Val.con "JStr" [encodeStr "unsafe"] ∨ v = Val.con "JStr" [encodeStr "partial"]) ∧
    s = Val.con "False" [])

/-- Quotient kind enum (RD-11). -/
def DenotesQuotKind (v q : Val) : Prop :=
  (v = Val.con "JStr" [encodeStr "type"] ∧ q = Val.con "QType" []) ∨
  (v = Val.con "JStr" [encodeStr "ctor"] ∧ q = Val.con "QCtor" []) ∨
  (v = Val.con "JStr" [encodeStr "lift"] ∧ q = Val.con "QLift" []) ∨
  (v = Val.con "JStr" [encodeStr "ind"] ∧ q = Val.con "QInd" [])

/-- A 2-field JSON index record object with table key `tableKey` ("in", "il", or "ie")
    mapped to `JInt idx`, and a second field `(encodeStr kind, payload)` (RD-4). -/
def JsonIndexObj (json : Val) (tableKey : String) (idx : Nat) (kind : String) (payload : Val) : Prop :=
  ∃ kvs : List (Val × Val),
    json = Val.con "JObj" [encodeFields kvs] ∧
    kvs.length = 2 ∧
    (encodeStr tableKey, Val.con "JInt" [Val.int idx]) ∈ kvs ∧
    (encodeStr kind, payload) ∈ kvs

/-- **M-1 (Name record denotation):**
    `{"in": idx, "str": {"pre": p, "str": s}}` ↦ `(Str pre s)`
    `{"in": idx, "num": {"pre": p, "i": i}}`   ↦ `(Num pre i)`. -/
def DenotesNameRecord (names : NameTable) (json : Val) (idx : Nat) (n : Val) : Prop :=
  (∃ payload kvs vpre vstr pre s,
    JsonIndexObj json "in" idx "str" payload ∧
    JsonObjExact payload ["pre", "str"] kvs ∧
    FieldVal kvs "pre" vpre ∧ DenotesRef names vpre pre ∧
    FieldVal kvs "str" vstr ∧ DenotesString vstr s ∧
    n = Val.con "Str" [pre, s]) ∨
  (∃ payload kvs vpre vi pre, ∃ i : Nat,
    JsonIndexObj json "in" idx "num" payload ∧
    JsonObjExact payload ["pre", "i"] kvs ∧
    FieldVal kvs "pre" vpre ∧ DenotesRef names vpre pre ∧
    FieldVal kvs "i" vi ∧ DenotesNat vi i ∧
    n = Val.con "Num" [pre, Val.int i])

/-- **M-2 (Level record denotation):**
    `{"il": idx, "succ": l}` ↦ `(Succ l)`,
    `{"il": idx, "max": [a, b]}` ↦ `(Max a b)`,
    `{"il": idx, "imax": [a, b]}` ↦ `(IMax a b)`,
    `{"il": idx, "param": n}` ↦ `(Param n)`. -/
def DenotesLevelRecord (names : NameTable) (levels : LevelTable) (json : Val) (idx : Nat) (l : Val) : Prop :=
  (∃ payload a,
    JsonIndexObj json "il" idx "succ" payload ∧
    DenotesRef levels payload a ∧
    l = Val.con "Succ" [a]) ∨
  (∃ payload va vb a b,
    JsonIndexObj json "il" idx "max" payload ∧
    DenotesArray payload [va, vb] ∧
    DenotesRef levels va a ∧ DenotesRef levels vb b ∧
    l = Val.con "Max" [a, b]) ∨
  (∃ payload va vb a b,
    JsonIndexObj json "il" idx "imax" payload ∧
    DenotesArray payload [va, vb] ∧
    DenotesRef levels va a ∧ DenotesRef levels vb b ∧
    l = Val.con "IMax" [a, b]) ∨
  (∃ payload n,
    JsonIndexObj json "il" idx "param" payload ∧
    DenotesRef names payload n ∧
    l = Val.con "Param" [n])

/-- Expression payload denotation (M-1, M-2 `mdata` stripping, M-3 binder metadata dropping). -/
def DenotesExprPayload (names : NameTable) (levels : LevelTable) (exprs : ExprTable)
    (kind : String) (payload e : Val) : Prop :=
  (kind = "const" ∧ ∃ kvs vname vus name us,
    JsonObjExact payload ["name", "us"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "us" vus ∧ DenotesLevels levels vus us ∧
    e = Val.con "Const" [name, encodeList us]) ∨
  (kind = "app" ∧ ∃ kvs vfn varg fn arg,
    JsonObjExact payload ["fn", "arg"] kvs ∧
    FieldVal kvs "fn" vfn ∧ DenotesRef exprs vfn fn ∧
    FieldVal kvs "arg" varg ∧ DenotesRef exprs varg arg ∧
    e = Val.con "App" [fn, arg]) ∨
  (kind = "bvar" ∧ ∃ i : Nat,
    DenotesNat payload i ∧ e = Val.con "BVar" [Val.int i]) ∨
  (kind = "sort" ∧ ∃ l,
    DenotesRef levels payload l ∧ e = Val.con "Sort" [l]) ∨
  (kind = "lam" ∧ ∃ kvs vname vty vbody vbi name ty body,
    JsonObjExact payload ["name", "type", "body", "binderInfo"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "binderInfo" vbi ∧ DenotesBinderInfo vbi ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "body" vbody ∧ DenotesRef exprs vbody body ∧
    e = Val.con "Lam" [ty, body]) ∨
  (kind = "forallE" ∧ ∃ kvs vname vty vbody vbi name ty body,
    JsonObjExact payload ["name", "type", "body", "binderInfo"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "binderInfo" vbi ∧ DenotesBinderInfo vbi ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "body" vbody ∧ DenotesRef exprs vbody body ∧
    e = Val.con "Pi" [ty, body]) ∨
  (kind = "letE" ∧ ∃ kvs vname vty vval vbody vnd name ty val body nd,
    JsonObjExact payload ["name", "type", "value", "body", "nondep"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "nondep" vnd ∧ DenotesBool vnd nd ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "value" vval ∧ DenotesRef exprs vval val ∧
    FieldVal kvs "body" vbody ∧ DenotesRef exprs vbody body ∧
    e = Val.con "Let" [ty, val, body]) ∨
  (kind = "proj" ∧ ∃ kvs vtn vidx vst tn st, ∃ i : Nat,
    JsonObjExact payload ["typeName", "idx", "struct"] kvs ∧
    FieldVal kvs "typeName" vtn ∧ DenotesRef names vtn tn ∧
    FieldVal kvs "idx" vidx ∧ DenotesNat vidx i ∧
    FieldVal kvs "struct" vst ∧ DenotesRef exprs vst st ∧
    e = Val.con "Proj" [tn, Val.int i, st]) ∨
  (kind = "natVal" ∧ ∃ n : Int,
    DenotesNatString payload n ∧ e = Val.con "NatLit" [Val.int n]) ∨
  (kind = "strVal" ∧ ∃ s,
    DenotesString payload s ∧ e = Val.con "StrLit" [s]) ∨
  (kind = "byteArrayVal" ∧ ∃ s bs,
    DenotesString payload s ∧ e = Val.con "ByteArrayLit" [bs]) ∨
  (kind = "mdata" ∧ ∃ kvs vexpr vdata dfields,
    JsonObjExact payload ["expr", "data"] kvs ∧
    FieldVal kvs "data" vdata ∧ vdata = Val.con "JObj" [dfields] ∧
    FieldVal kvs "expr" vexpr ∧ DenotesRef exprs vexpr e)

/-- **M-3 (Expression record denotation):** `{"ie": idx, kind: payload}` ↦ `e`. -/
def DenotesExprRecord (names : NameTable) (levels : LevelTable) (exprs : ExprTable)
    (json : Val) (idx : Nat) (e : Val) : Prop :=
  ∃ kind payload,
    JsonIndexObj json "ie" idx kind payload ∧
    DenotesExprPayload names levels exprs kind payload e

/-- Declarative first-occurrence deduplication relation (M-5, M-6). -/
inductive DedupOnto : List Val → List Val → List Val → Prop where
  | nil (seen : List Val) : DedupOnto [] seen seen
  | skip (x : Val) (rest seen res : List Val) :
      x ∈ seen → DedupOnto rest seen res → DedupOnto (x :: rest) seen res
  | keep (x : Val) (rest seen res : List Val) :
      x ∉ seen → DedupOnto rest (x :: seen) res → DedupOnto (x :: rest) seen res

def Dedup (xs ys : List Val) : Prop :=
  ∃ rev, DedupOnto xs [] rev ∧ ys = rev.reverse

/-- Declarative constructor-filtering relation for `IndType` construction (M-6). -/
inductive FilterIndCtors (tname : Val) : List Val → List Val → Prop where
  | nil : FilterIndCtors tname [] []
  | hit (name us ty cidx np nf : Val) (rest out : List Val) :
      FilterIndCtors tname rest out →
      FilterIndCtors tname
        (Val.con "CtorClaim" [name, us, ty, tname, cidx, np, nf] :: rest)
        (Val.con "IndCtor" [name, ty] :: out)
  | miss (name us ty induct cidx np nf : Val) (rest out : List Val) :
      induct ≠ tname →
      FilterIndCtors tname rest out →
      FilterIndCtors tname
        (Val.con "CtorClaim" [name, us, ty, induct, cidx, np, nf] :: rest)
        out

/-- Declarative `IndType` list construction from `TypeClaim` and `CtorClaim` lists (M-6). -/
inductive IndTypesRel (ccs : List Val) : List Val → List Val → Prop where
  | nil : IndTypesRel ccs [] []
  | cons (name us ty np ni all ctors nn isRec isRefl : Val) (rest inds out : List Val) :
      FilterIndCtors name ccs inds →
      IndTypesRel ccs rest out →
      IndTypesRel ccs
        (Val.con "TypeClaim" [name, us, ty, np, ni, all, ctors, nn, isRec, isRefl] :: rest)
        (Val.con "IndType" [name, ty, encodeList inds] :: out)

/-- Pure helper: does any `(claim, isUnsafe)` pair have `isUnsafe = (True)`? -/
def anyUnsafePairs : List (Val × Val) → Bool
  | [] => false
  | (_, Val.con "True" []) :: _ => true
  | _ :: rest => anyUnsafePairs rest

/-- Pure helper: decode an encoded KC list value into a Lean `List Val`. -/
def decodeValList : Val → List Val
  | Val.con "Cons" [x, xs] => x :: decodeValList xs
  | _ => []

private theorem decodeValList_encodeList : ∀ xs : List Val, decodeValList (encodeList xs) = xs
  | [] => rfl
  | x :: xs => by simp [encodeList, decodeValList, decodeValList_encodeList xs]

/-- Pure helper: extract constructor names from an encoded KC list of `IndCtor`. -/
def decodeIndCtorNames : Val → List Val
  | Val.con "Cons" [Val.con "IndCtor" [cn, _], xs] => cn :: decodeIndCtorNames xs
  | _ => []

/-- Pure helper: names of type claims in pending order (name, ctors, all). -/
def pendingTypeNames : List Val → List Val
  | [] => []
  | Val.con "TypeClaim" [name, _, _, _, _, allV, ctorsV, _, _, _] :: rest =>
      name :: (decodeValList ctorsV ++ decodeValList allV ++ pendingTypeNames rest)
  | _ :: rest => pendingTypeNames rest

/-- Pure helper: names of `CtorClaim` or `RecClaim` entries. -/
def claimNames : List Val → List Val
  | [] => []
  | Val.con "CtorClaim" [name, _, _, _, _, _, _] :: rest => name :: claimNames rest
  | Val.con "RecClaim" [name, _, _, _, _, _, _, _, _, _] :: rest => name :: claimNames rest
  | _ :: rest => claimNames rest

/-- Pure helper: names of `IndType` entries (type name, ctor names, recursor name `Str name "rec"`). -/
def inputTypeNames : List Val → List Val
  | [] => []
  | Val.con "IndType" [name, _, ctorsV] :: rest =>
      name :: (decodeIndCtorNames ctorsV ++ (Val.con "Str" [name, encodeStr "rec"] :: inputTypeNames rest))
  | _ :: rest => inputTypeNames rest

/-- Pure helper: names of type claims in inductive check order (name, all, ctors). -/
def checkTypeClaimNames : List Val → List Val
  | [] => []
  | Val.con "TypeClaim" [name, _, _, _, _, allV, ctorsV, _, _, _] :: rest =>
      name :: (decodeValList allV ++ decodeValList ctorsV ++ checkTypeClaimNames rest)
  | _ :: rest => checkTypeClaimNames rest

/-- Declarative denotation of an inductive recursor rule record. -/
def DenotesRuleRecord (names : NameTable) (exprs : ExprTable) (v rule : Val) : Prop :=
  ∃ kvs vc vnf vrhs ctor rhs, ∃ nf : Nat,
    JsonObjExact v ["ctor", "nfields", "rhs"] kvs ∧
    FieldVal kvs "ctor" vc ∧ DenotesRef names vc ctor ∧
    FieldVal kvs "nfields" vnf ∧ DenotesNat vnf nf ∧
    FieldVal kvs "rhs" vrhs ∧ DenotesRef exprs vrhs rhs ∧
    rule = Val.con "RuleClaim" [ctor, Val.int nf, rhs]

/-- Declarative denotation of an inductive type record paired with its `isUnsafe` flag
    (format 3.1.0 11-field record with `isReflexive`, or format 3.2.0 15-field record with `IndFlags`). -/
def DenotesTypeRecord (names : NameTable) (exprs : ExprTable) (v tc uns : Val) : Prop :=
  (∃ kvs vname vus vty vnp vni vall vctors vnn vrec vrefl vuns
    name ty isRec isRefl us all ctors, ∃ np ni nn : Nat,
    JsonObjExact v ["name", "levelParams", "type", "numParams", "numIndices",
      "all", "ctors", "numNested", "isRec", "isReflexive", "isUnsafe"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "levelParams" vus ∧ DenotesNames names vus us ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "numParams" vnp ∧ DenotesNat vnp np ∧
    FieldVal kvs "numIndices" vni ∧ DenotesNat vni ni ∧
    FieldVal kvs "all" vall ∧ DenotesNames names vall all ∧
    FieldVal kvs "ctors" vctors ∧ DenotesNames names vctors ctors ∧
    FieldVal kvs "numNested" vnn ∧ DenotesNat vnn nn ∧
    FieldVal kvs "isRec" vrec ∧ DenotesBool vrec isRec ∧
    FieldVal kvs "isReflexive" vrefl ∧ DenotesBool vrefl isRefl ∧
    FieldVal kvs "isUnsafe" vuns ∧ DenotesBool vuns uns ∧
    tc = Val.con "TypeClaim" [name, encodeList us, ty, Val.int np, Val.int ni,
      encodeList all, encodeList ctors, Val.int nn, isRec, isRefl]) ∨
  (∃ kvs vname vus vty vnp vni vall vctors vnn vrec vimp vk vproj veta vlarge vuns
    name ty isRec imp isK hasProj hasEta hasLarge us all ctors, ∃ np ni nn : Nat,
    JsonObjExact v ["name", "levelParams", "type", "numParams", "numIndices",
      "all", "ctors", "numNested", "isRec", "isImpredicative", "isK",
      "hasProjections", "hasEta", "hasLargeElim", "isUnsafe"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "levelParams" vus ∧ DenotesNames names vus us ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "numParams" vnp ∧ DenotesNat vnp np ∧
    FieldVal kvs "numIndices" vni ∧ DenotesNat vni ni ∧
    FieldVal kvs "all" vall ∧ DenotesNames names vall all ∧
    FieldVal kvs "ctors" vctors ∧ DenotesNames names vctors ctors ∧
    FieldVal kvs "numNested" vnn ∧ DenotesNat vnn nn ∧
    FieldVal kvs "isRec" vrec ∧ DenotesBool vrec isRec ∧
    FieldVal kvs "isImpredicative" vimp ∧ DenotesBool vimp imp ∧
    FieldVal kvs "isK" vk ∧ DenotesBool vk isK ∧
    FieldVal kvs "hasProjections" vproj ∧ DenotesBool vproj hasProj ∧
    FieldVal kvs "hasEta" veta ∧ DenotesBool veta hasEta ∧
    FieldVal kvs "hasLargeElim" vlarge ∧ DenotesBool vlarge hasLarge ∧
    FieldVal kvs "isUnsafe" vuns ∧ DenotesBool vuns uns ∧
    tc = Val.con "TypeClaim" [name, encodeList us, ty, Val.int np, Val.int ni,
      encodeList all, encodeList ctors, Val.int nn, isRec,
      Val.con "IndFlags" [imp, isK, hasProj, hasEta, hasLarge]])

/-- Declarative denotation of an inductive constructor record paired with its `isUnsafe` flag. -/
def DenotesCtorRecord (names : NameTable) (exprs : ExprTable) (v cc uns : Val) : Prop :=
  ∃ kvs vname vus vty vind vcidx vnp vnf vuns
    name ty induct us, ∃ cidx np nf : Nat,
    JsonObjExact v ["name", "levelParams", "type", "induct", "cidx",
      "numParams", "numFields", "isUnsafe"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "levelParams" vus ∧ DenotesNames names vus us ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "induct" vind ∧ DenotesRef names vind induct ∧
    FieldVal kvs "cidx" vcidx ∧ DenotesNat vcidx cidx ∧
    FieldVal kvs "numParams" vnp ∧ DenotesNat vnp np ∧
    FieldVal kvs "numFields" vnf ∧ DenotesNat vnf nf ∧
    FieldVal kvs "isUnsafe" vuns ∧ DenotesBool vuns uns ∧
    cc = Val.con "CtorClaim" [name, encodeList us, ty, induct, Val.int cidx, Val.int np, Val.int nf]

/-- Declarative denotation of an inductive recursor record paired with its `isUnsafe` flag. -/
def DenotesRecRecord (names : NameTable) (exprs : ExprTable) (v rc uns : Val) : Prop :=
  ∃ kvs vname vus vty vall vnp vni vnm vnmin vrules vk vuns
    name ty k us all ruleVs rules, ∃ np ni nm nmin : Nat,
    JsonObjExact v ["name", "levelParams", "type", "all", "numParams", "numIndices",
      "numMotives", "numMinors", "rules", "k", "isUnsafe"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "levelParams" vus ∧ DenotesNames names vus us ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "all" vall ∧ DenotesNames names vall all ∧
    FieldVal kvs "numParams" vnp ∧ DenotesNat vnp np ∧
    FieldVal kvs "numIndices" vni ∧ DenotesNat vni ni ∧
    FieldVal kvs "numMotives" vnm ∧ DenotesNat vnm nm ∧
    FieldVal kvs "numMinors" vnmin ∧ DenotesNat vnmin nmin ∧
    FieldVal kvs "rules" vrules ∧ DenotesArray vrules ruleVs ∧
    Forall₂ (DenotesRuleRecord names exprs) ruleVs rules ∧
    FieldVal kvs "k" vk ∧ DenotesBool vk k ∧
    FieldVal kvs "isUnsafe" vuns ∧ DenotesBool vuns uns ∧
    rc = Val.con "RecClaim" [name, encodeList us, ty, encodeList all,
      Val.int np, Val.int ni, Val.int nm, Val.int nmin, encodeList rules, k]

/-- Declarative denotation of an inductive declaration payload (M-5, M-6). -/
def DenotesInductivePayload (names : NameTable) (exprs : ExprTable) (payload item : Val) : Prop :=
  ∃ kvs vtypes vctors vrecs tvs cvs rvs, ∃ tps cps rps : List (Val × Val),
    JsonObjExact payload ["types", "ctors", "recs"] kvs ∧
    FieldVal kvs "types" vtypes ∧ DenotesArray vtypes tvs ∧
    FieldVal kvs "ctors" vctors ∧ DenotesArray vctors cvs ∧
    FieldVal kvs "recs" vrecs ∧ DenotesArray vrecs rvs ∧
    Forall₂ (fun v p => DenotesTypeRecord names exprs v p.1 p.2) tvs tps ∧
    Forall₂ (fun v p => DenotesCtorRecord names exprs v p.1 p.2) cvs cps ∧
    Forall₂ (fun v p => DenotesRecRecord names exprs v p.1 p.2) rvs rps ∧
    let tcs := tps.map Prod.fst
    let ccs := cps.map Prod.fst
    let rcs := rps.map Prod.fst
    if (anyUnsafePairs tps || anyUnsafePairs cps || anyUnsafePairs rps) then
      ∃ pnames,
        Dedup (pendingTypeNames tcs ++ (claimNames ccs ++ claimNames rcs)) pnames ∧
        item = Val.con "Pending" [encodeList pnames, Val.con "True" []]
    else match tcs with
    | [] =>
      ∃ pnames,
        Dedup (pendingTypeNames tcs ++ (claimNames ccs ++ claimNames rcs)) pnames ∧
        item = Val.con "Pending" [encodeList pnames, Val.con "False" []]
    | Val.con "TypeClaim" [name, us, ty, np, ni, all, ctors, nn, isRec, isRefl] :: rest =>
      ∃ types inames,
        IndTypesRel ccs (Val.con "TypeClaim" [name, us, ty, np, ni, all, ctors, nn, isRec, isRefl] :: rest) types ∧
        Dedup (inputTypeNames types ++ (checkTypeClaimNames (Val.con "TypeClaim" [name, us, ty, np, ni, all, ctors, nn, isRec, isRefl] :: rest) ++ (claimNames ccs ++ claimNames rcs))) inames ∧
        item = Val.con "Check" [name, encodeList inames,
          Val.con "InductiveDecl" [us, np, encodeList types,
            Val.con "Claims" [encodeList (Val.con "TypeClaim" [name, us, ty, np, ni, all, ctors, nn, isRec, isRefl] :: rest),
              encodeList ccs, encodeList rcs]]]
    | _ => False

/-- Declaration payload denotation (M-4, M-5, M-6, M-7). -/
def DenotesDeclPayload (names : NameTable) (_levels : LevelTable) (exprs : ExprTable)
    (kind : String) (payload item : Val) : Prop :=
  (kind = "axiom" ∧ ∃ kvs vname vus vty vuns name ty uns us,
    JsonObjExact payload ["name", "levelParams", "type", "isUnsafe"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "levelParams" vus ∧ DenotesNames names vus us ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "isUnsafe" vuns ∧ DenotesBool vuns uns ∧
    ((uns = Val.con "True" [] ∧ item = Val.con "Pending" [encodeList [name], Val.con "True" []]) ∨
     (uns = Val.con "False" [] ∧ item = Val.con "Check" [name, encodeList [name],
        Val.con "Declaration" [Val.con "AxiomK" [], name, encodeList us, ty,
          Val.con "None" [], Val.con "NoHint" []]]))) ∨
  (kind = "def" ∧ ∃ kvs vname vus vty vval vhint vsafe vall name ty val hint safe us all,
    JsonObjExact payload ["name", "levelParams", "type", "value", "hints", "safety", "all"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "levelParams" vus ∧ DenotesNames names vus us ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "value" vval ∧ DenotesRef exprs vval val ∧
    FieldVal kvs "hints" vhint ∧ DenotesHint vhint hint ∧
    FieldVal kvs "safety" vsafe ∧ DenotesSafety vsafe safe ∧
    FieldVal kvs "all" vall ∧ DenotesNames names vall all ∧
    ((safe = Val.con "True" [] ∧ item = Val.con "Check" [name, encodeList [name],
        Val.con "Declaration" [Val.con "DefK" [], name, encodeList us, ty,
          Val.con "Some" [val], hint]]) ∨
     (safe = Val.con "False" [] ∧ item = Val.con "Pending" [encodeList [name], Val.con "True" []]))) ∨
  (kind = "thm" ∧ ∃ kvs vname vus vty vval vall name ty val us all,
    JsonObjExact payload ["name", "levelParams", "type", "value", "all"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "levelParams" vus ∧ DenotesNames names vus us ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "value" vval ∧ DenotesRef exprs vval val ∧
    FieldVal kvs "all" vall ∧ DenotesNames names vall all ∧
    item = Val.con "Check" [name, encodeList [name],
      Val.con "Declaration" [Val.con "ThmK" [], name, encodeList us, ty,
        Val.con "Some" [val], Val.con "NoHint" []]]) ∨
  (kind = "opaque" ∧ ∃ kvs vname vus vty vval vuns vall name ty val uns us all,
    JsonObjExact payload ["name", "levelParams", "type", "value", "isUnsafe", "all"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "levelParams" vus ∧ DenotesNames names vus us ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "value" vval ∧ DenotesRef exprs vval val ∧
    FieldVal kvs "isUnsafe" vuns ∧ DenotesBool vuns uns ∧
    FieldVal kvs "all" vall ∧ DenotesNames names vall all ∧
    ((uns = Val.con "True" [] ∧ item = Val.con "Pending" [encodeList [name], Val.con "True" []]) ∨
     (uns = Val.con "False" [] ∧ item = Val.con "Check" [name, encodeList [name],
        Val.con "Declaration" [Val.con "OpaqueK" [], name, encodeList us, ty,
          Val.con "Some" [val], Val.con "NoHint" []]]))) ∨
  (kind = "quot" ∧ ∃ kvs vname vus vty vq name ty q us,
    JsonObjExact payload ["name", "levelParams", "type", "kind"] kvs ∧
    FieldVal kvs "name" vname ∧ DenotesRef names vname name ∧
    FieldVal kvs "levelParams" vus ∧ DenotesNames names vus us ∧
    FieldVal kvs "type" vty ∧ DenotesRef exprs vty ty ∧
    FieldVal kvs "kind" vq ∧ DenotesQuotKind vq q ∧
    item = Val.con "Check" [name, encodeList [name],
      Val.con "QuotDecl" [name, encodeList us, ty, q]]) ∨
  (kind = "inductive" ∧ DenotesInductivePayload names exprs payload item)

/-- **M-4..M-7 (Declaration record denotation):** single-field JSON object `{kind: payload}` ↦ `item`. -/
def DenotesDeclRecord (names : NameTable) (levels : LevelTable) (exprs : ExprTable)
    (json : Val) (item : Val) : Prop :=
  ∃ kind payload,
    json = Val.con "JObj" [encodeFields [(encodeStr kind, payload)]] ∧
    DenotesDeclPayload names levels exprs kind payload item

/-- Declarative single-line transition of the Lean 4 export format 3.1.0 (M-1..M-7):
    each line either defines a fresh name/level/expr index in its table,
    or appends the exact denoted declaration item to `st.items`. -/
inductive DenotesLine : DeclReadState → DeclReadState → Val → Prop where
  | nameRec (st : DeclReadState) (json : Val) (idx : Nat) (n : Val) :
      st.names idx = none →
      DenotesNameRecord st.names json idx n →
      DenotesLine st { st with names := tableUpdate st.names idx n } json
  | levelRec (st : DeclReadState) (json : Val) (idx : Nat) (l : Val) :
      st.levels idx = none →
      DenotesLevelRecord st.names st.levels json idx l →
      DenotesLine st { st with levels := tableUpdate st.levels idx l } json
  | exprRec (st : DeclReadState) (json : Val) (idx : Nat) (e : Val) :
      st.exprs idx = none →
      DenotesExprRecord st.names st.levels st.exprs json idx e →
      DenotesLine st { st with exprs := tableUpdate st.exprs idx e } json
  | declRec (st : DeclReadState) (json : Val) (item : Val) :
      DenotesDeclRecord st.names st.levels st.exprs json item →
      DenotesLine st { st with items := st.items ++ [item] } json

/-- Exact line-by-line relational fold over the JSON lines after the header. -/
inductive DenotesLines : DeclReadState → List Val → DeclReadState → Prop where
  | nil (st : DeclReadState) : DenotesLines st [] st
  | cons (st st₁ st₂ : DeclReadState) (v : Val) (rest : List Val) :
      DenotesLine st st₁ v →
      DenotesLines st₁ rest st₂ →
      DenotesLines st (v :: rest) st₂

/-- **Independent declarative denotational specification of Lean 4 export format 3.1.0 (M-1..M-7):**
    `lines = first :: rest` where `first` denotes a valid v3.m.p (`m ≥ 1`) header,
    and `rest` folds line-by-line from `initDeclState` to `st_final` with `items = st_final.items`. -/
def DenotesExport (lines : List Val) (items : List Val) : Prop :=
  ∃ first rest st_final,
    lines = first :: rest ∧
    DenotesHeader first ∧
    DenotesLines initDeclState rest st_final ∧
    items = st_final.items

/-- Syntactic classifier for declaration lines (single-field JSON objects `{kind: payload}`)
    vs index records (2-field JSON objects `{"in"/"il"/"ie": idx, kind: payload}`). -/
def isDeclLineBool : Val → Bool
  | Val.con "JObj" [Val.con "Cons" [Val.con "JField" [_, _], Val.con "Nil" []]] => true
  | _ => false

private theorem isDeclLineBool_indexObj_false {json : Val} {tk : String} {idx : Nat}
    {kind : String} {payload : Val} (h : JsonIndexObj json tk idx kind payload) :
    isDeclLineBool json = false := by
  rcases h with ⟨kvs, rfl, hlen, _, _⟩
  cases kvs with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b more => rfl

private theorem denotesLines_preserves_decl_count {st st' : DeclReadState} {lines : List Val}
    (h : DenotesLines st lines st') :
    st'.items.length = st.items.length + (lines.filter isDeclLineBool).length := by
  induction h with
  | nil _ => simp
  | cons st st₁ st₂ v rest hline _ ih =>
    cases hline with
    | nameRec _ _ _ _ hnr =>
      have hf : isDeclLineBool v = false := by
        rcases hnr with ⟨_, _, _, _, _, _, hidx, _⟩ | ⟨_, _, _, _, _, _, hidx, _⟩ <;>
          exact isDeclLineBool_indexObj_false hidx
      simp only [List.filter, hf] at *
      exact ih
    | levelRec _ _ _ _ hlr =>
      have hf : isDeclLineBool v = false := by
        rcases hlr with ⟨_, _, hidx, _⟩ | ⟨_, _, _, _, _, hidx, _⟩ | ⟨_, _, _, _, _, hidx, _⟩ | ⟨_, _, hidx, _⟩ <;>
          exact isDeclLineBool_indexObj_false hidx
      simp only [List.filter, hf] at *
      exact ih
    | exprRec _ _ _ _ her =>
      have hf : isDeclLineBool v = false := by
        rcases her with ⟨_, _, hidx, _⟩
        exact isDeclLineBool_indexObj_false hidx
      simp only [List.filter, hf] at *
      exact ih
    | declRec _ item hdr =>
      rcases hdr with ⟨kind, payload, rfl, _⟩
      have ht : isDeclLineBool (Val.con "JObj" [encodeFields [(encodeStr kind, payload)]]) = true := rfl
      simp only [List.filter, ht, List.length_cons, List.length_append, List.length_nil] at *
      omega

/-- **Sanity / non-triviality theorem (exact declaration count):**
    If `DenotesExport (first :: rest) items`, then `items.length` equals the exact number of
    declaration record lines in `rest` (zero dropped or fabricated declarations). -/
theorem DenotesExport_preserves_decl_count {first : Val} {rest items : List Val}
    (h : DenotesExport (first :: rest) items) :
    items.length = (rest.filter isDeclLineBool).length := by
  rcases h with ⟨first', rest', st_final, heq, _, hlines, rfl⟩
  injection heq with _ hrest; subst hrest
  have hc := denotesLines_preserves_decl_count hlines
  simpa [initDeclState] using hc

/-- **Sanity / non-triviality theorem (rules out trivial empty-list reader):**
    If `DenotesExport (first :: rest) items` and `rest` contains at least one declaration line,
    then `items ≠ []`. -/
theorem DenotesExport_decl_nonempty {first : Val} {rest items : List Val}
    (h : DenotesExport (first :: rest) items)
    (hdecl : ∃ v ∈ rest, isDeclLineBool v = true) :
    items ≠ [] := by
  intro hempty
  have hc := DenotesExport_preserves_decl_count h
  rw [hempty, List.length_nil] at hc
  rcases hdecl with ⟨v, hv_mem, hv_true⟩
  have hmem : v ∈ rest.filter isDeclLineBool := List.mem_filter.mpr ⟨hv_mem, hv_true⟩
  cases hf : rest.filter isDeclLineBool with
  | nil => rw [hf] at hmem; cases hmem
  | cons _ _ => rw [hf, List.length_cons] at hc; omega

/-! ### 10c. Denotational refinement of `kernel/export.kc` into `DenotesExport` -/

/-- AST constructor for an integer-list literal (string code points). -/
def exprIntList : List Int → Expr
  | [] => Expr.con "Nil" []
  | c :: cs => Expr.con "Cons" [Expr.int c, exprIntList cs]

private theorem eval_nil_inv {p : Prog} {env : Env} {w : Val}
    (h : Eval p env (Expr.con "Nil" []) (Result.val w)) :
    w = Val.con "Nil" [] := by
  rcases eval_con_inv h with ⟨vs, hvs, hreq⟩
  rw [evalList_nil_inv hvs] at hreq; injection hreq

private theorem eval_cons_int_inv {p : Prog} {env : Env} {c : Int} {rest : Expr} {w : Val}
    (h : Eval p env (Expr.con "Cons" [Expr.int c, rest]) (Result.val w)) :
    ∃ r, Eval p env rest (Result.val r) ∧ w = Val.con "Cons" [Val.int c, r] := by
  rcases eval_con_inv h with ⟨vs, hvs, hreq⟩
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  have h1' := eval_int_inv h1; injection h1' with h1''; subst h1''
  injection hreq with hw; exact ⟨v2, h2, hw⟩

theorem eval_exprIntList {p : Prog} {env : Env} :
    ∀ (cs : List Int) (w : Val), Eval p env (exprIntList cs) (Result.val w) → w = encodeIntList cs
  | [], w, h => eval_nil_inv h
  | c :: cs, w, h => by
    rcases eval_cons_int_inv h with ⟨r, hr, rfl⟩
    rw [eval_exprIntList cs r hr]; rfl

/-- AST constructor for a KC string literal. -/
def exprStr (s : String) : Expr :=
  exprIntList (s.toList.map fun c => (c.toNat : Int))

theorem eval_exprStr {p : Prog} {env : Env} (s : String) (w : Val)
    (h : Eval p env (exprStr s) (Result.val w)) : w = encodeStr s :=
  eval_exprIntList _ w h

/-- AST constructor for a list of KC string literals. -/
def exprStrList : List String → Expr
  | [] => Expr.con "Nil" []
  | s :: ss => Expr.con "Cons" [exprStr s, exprStrList ss]

private theorem eval_exprStrList {p : Prog} {env : Env} :
    ∀ (ss : List String) (w : Val), Eval p env (exprStrList ss) (Result.val w) →
      w = encodeList (ss.map encodeStr)
  | [], w, h => eval_nil_inv h
  | s :: ss, w, h => by
    rcases eval_con_inv h with ⟨vs, hvs, hreq⟩
    rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
    rw [eval_exprStr s v1 h1, eval_exprStrList ss v2 h2] at hreq
    injection hreq

/-- Refinement relation between a runtime KC `RdState` value and a declarative `DeclReadState`. -/
def StateRefines {p : Prog} (hp : ReadProg p) (st : Val) (dst : DeclReadState) : Prop :=
  ∃ fmt ns ls es : Val, ∃ items : List Val,
    st = Val.con "RdState" [fmt, ns, ls, es, encodeList items] ∧
    (∀ i : Nat, hp.tableMap ns i = dst.names i) ∧
    (∀ i : Nat, hp.tableMap ls i = dst.levels i) ∧
    (∀ i : Nat, hp.tableMap es i = dst.exprs i) ∧
    items.reverse = dst.items

private theorem eval_equal_var_str_true_inv {p : Prog} {env : Env} {x : String} {v : Val} (s : String)
    (hx : lookupEnv env x = some v)
    (h : Eval p env (Expr.prim "equal" [Expr.var x, exprStr s]) (Result.val (Val.con "True" []))) :
    v = encodeStr s := by
  rcases eval_equal_true_inv h with ⟨v1, v2, h1, h2, heq⟩
  cases eval_var_eq h1 hx
  rw [eval_exprStr s v2 h2] at heq
  exact heq

private theorem eval_rd_object_str_inv {p : Prog} (hp : ReadProg p)
    {env : Env} {nvar vvar : String} {lineNo v w : Val} {keys : List String}
    (hn : lookupEnv env nvar = some lineNo)
    (hv : lookupEnv env vvar = some v)
    (h : Eval p env (Expr.global "rd-object" [Expr.var nvar, Expr.var vvar, exprStrList keys]) (Result.val w)) :
    ∃ kvs : List (Val × Val), w = encodeFields kvs ∧ JsonObjExact v keys kvs := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_rd_object] at hlook; injection hlook with hd; subst hd
  rcases evalList_3_inv hvs with ⟨v1, v2, v3, rfl, h1, h2, h3⟩
  cases eval_var_eq h1 hn; cases eval_var_eq h2 hv
  have h3' := eval_exprStrList keys v3 h3; subst h3'
  rcases eval_rd_object_inv hp.l_rd_bad hp.l_length hp.l_all_members_p hp.l_member_p hp.l_field_keys
    lineNo v (keys.map encodeStr) w hbody with ⟨kvs, hv_eq, hw_eq, hlen, hsub⟩
  refine ⟨kvs, hw_eq, hv_eq, ?_, fun k hk => hsub (encodeStr k) (List.mem_map.mpr ⟨k, hk, rfl⟩)⟩
  rw [List.length_map] at hlen; exact hlen

private theorem eval_rd_get_str_inv {p : Prog} (hp : ReadProg p)
    {env : Env} {fvar : String} {kvs : List (Val × Val)} {k : String} {w : Val}
    (hf : lookupEnv env fvar = some (encodeFields kvs))
    (h : Eval p env (Expr.global "rd-get" [Expr.var fvar, exprStr k]) (Result.val w)) :
    FieldVal kvs k w := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_rd_get] at hlook; injection hlook with hd; subst hd
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases eval_var_eq h1 hf
  have h2' := eval_exprStr k v2 h2; subst h2'
  rcases eval_matchE_inv hbody with ⟨vr, hvr, hm⟩
  rcases eval_global_inv hvr with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
  rw [hp.l_rd_field] at hflook; injection hflook with hfd; subst hfd
  rcases evalList_2_inv hfvs with ⟨f1, f2, rfl, hf1, hf2⟩
  cases eval_var_eq hf1 rfl; cases eval_var_eq hf2 rfl
  rcases eval_rd_field_inv hp.l_rd_field kvs (encodeStr k) vr hfbody with ⟨rfl, _⟩ | ⟨v, hmem, rfl⟩
  · exact absurd (matchClause_con_miss (by decide) hm) matchClause_nil_false
  · have hb := matchClause_con_hit (vargs := [v]) rfl hm
    cases eval_var_eq hb rfl
    exact hmem

private theorem eval_rd_member_nonnull_inv {p : Prog} (hp : ReadProg p)
    (v key w : Val) (hjk : JsonKeysOk v) (hne : w ≠ Val.con "JNull" [])
    (h : Eval p [("v", v), ("key", key)] fn_rd_member.body (Result.val w)) :
    ∃ kvs : List (Val × Val), v = Val.con "JObj" [encodeFields kvs] ∧ (key, w) ∈ kvs ∧ JsonKeysOk w := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩
  cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    rcases eval_con_inv (matchClause_default_inv hm_def) with ⟨nvs, hnvs, hneq⟩
    rw [evalList_nil_inv hnvs] at hneq; injection hneq with hw
    exact absurd hw hne
  | conHit _ _ _ _ _ _ oargs _ hoeq holen hbo =>
    rcases vargs_1_of_len1 holen with ⟨vf, rfl⟩; subst hoeq
    have hobj : ∃ kvs : List (Val × Val), vf = encodeFields kvs ∧ ∀ kv ∈ kvs, JsonKeysOk kv.2 := by
      generalize hveq : Val.con "JObj" [vf] = vj at hjk
      cases hjk with
      | obj kvs _ hsub =>
        injection hveq with _ ha; injection ha with hvf; exact ⟨kvs, hvf, hsub⟩
      | arr _ _ => injection hveq with htag; exact absurd htag (by decide)
      | other _ hnotobj _ => exact absurd hveq.symm (hnotobj vf)
    rcases hobj with ⟨kvs, rfl, hsub⟩
    rcases eval_matchE_inv hbo with ⟨vr, hvr, hmr⟩
    rcases eval_global_inv hvr with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
    rw [hp.l_rd_field] at hflook; injection hflook with hfd; subst hfd
    rcases evalList_2_inv hfvs with ⟨f1, f2, rfl, hf1, hf2⟩
    cases eval_var_eq hf1 rfl; cases eval_var_eq hf2 rfl
    rcases eval_rd_field_inv hp.l_rd_field kvs key vr hfbody with ⟨rfl, _⟩ | ⟨val, hmem, rfl⟩
    · have hmr2 := matchClause_con_miss (by decide) hmr
      have hbn := matchClause_con_hit rfl hmr2
      rcases eval_con_inv hbn with ⟨nvs, hnvs, hneq⟩
      rw [evalList_nil_inv hnvs] at hneq; injection hneq with hw
      exact absurd hw hne
    · have hbs := matchClause_con_hit (vargs := [val]) rfl hmr
      cases eval_var_eq hbs rfl
      exact ⟨kvs, rfl, hmem, hsub (key, w) hmem⟩

private theorem validHeader_denotes {p : Prog} (hp : ReadProg p) {v : Val}
    (hjk : JsonKeysOk v) (hvh : ValidHeader p v) : DenotesHeader v := by
  rcases hvh with ⟨mval, cs, rfl, ⟨fmt, hfmt, hver⟩, hcs⟩
  have hmjk : JsonKeysOk mval := by
    generalize hveq : Val.con "JObj" [encodeFields [(encodeStr "meta", mval)]] = vj at hjk
    cases hjk with
    | obj kvs _ hsub =>
      injection hveq with _ ha; injection ha with heq
      have h1 := encodeList_injective (by simpa [encodeFields] using heq)
      cases kvs with
      | nil => simp at h1
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Val.con.injEq, true_and, and_true] at h1
          rcases a with ⟨ak, av⟩
          rcases h1 with ⟨rfl, rfl⟩
          exact hsub (encodeStr "meta", mval) (List.mem_cons_self ..)
        | cons _ _ => simp at h1
    | arr _ _ => injection hveq with htag; exact absurd htag (by decide)
    | other _ hnotobj _ => exact absurd hveq.symm (hnotobj _)
  have hfmt_ne : fmt ≠ Val.con "JNull" [] := by
    intro hnull; subst hnull
    rcases eval_matchE_inv hver with ⟨vv, hvv, hm⟩; cases eval_var_eq hvv rfl
    have hbd := matchClause_default_inv (matchClause_con_miss (by decide) hm)
    rcases eval_con_inv hbd with ⟨nvs, hnvs, hneq⟩
    rw [evalList_nil_inv hnvs] at hneq
    injection hneq with hneq'; injection hneq' with htag; exact absurd htag (by decide)
  rcases eval_rd_member_nonnull_inv hp mval (encodeStr "format") fmt hmjk hfmt_ne hfmt with
    ⟨mfields, rfl, hmem_fmt, hfmt_jk⟩
  rcases eval_rd_member_nonnull_inv hp fmt (encodeStr "version") (Val.con "JStr" [encodeIntList cs])
    hfmt_jk (fun h => by injection h with ht; exact absurd ht (by decide)) hver with ⟨ffields, rfl, hmem_ver, _⟩
  exact ⟨mfields, ffields, cs, rfl, hmem_fmt, hmem_ver, hcs⟩

private theorem eval_rd_name_ref_den {p : Prog} (hp : ReadProg p)
    {lineNo st v x : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_name_ref.body (Result.val x)) :
    DenotesRef dst.names v x := by
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, _, hns, _, _, _, _, _⟩
  rcases href with ⟨fmt', ns', ls', es', items', heq, hns_ref, _, _, _⟩
  injection heq with _ ha; injection ha with _ hr0; injection hr0 with h1 _; subst h1
  rcases eval_matchE_inv h with ⟨vs, hvs, hm⟩; cases eval_var_eq hvs rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hm
  rcases eval_global_inv hb with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_ref] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_3_inv hrvs with ⟨rn, rt, rv, rfl, hrn, hrt, hrv⟩
  cases eval_var_eq hrn rfl; cases eval_var_eq hrt rfl; cases eval_var_eq hrv rfl
  rcases eval_rd_ref_inv hp lineNo ns v x hns hrbody with ⟨i, rfl, hi_ge, hmap, _⟩
  refine ⟨i.toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hi_ge]
  · rw [← hns_ref i.toNat, Int.toNat_of_nonneg hi_ge]; exact hmap

private theorem eval_rd_level_ref_den {p : Prog} (hp : ReadProg p)
    {lineNo st v x : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_level_ref.body (Result.val x)) :
    DenotesRef dst.levels v x := by
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, _, _, hls, _, _, _, _⟩
  rcases href with ⟨fmt', ns', ls', es', items', heq, _, hls_ref, _, _⟩
  injection heq with _ ha; injection ha with _ hr0; injection hr0 with _ hr1; injection hr1 with h2 _; subst h2
  rcases eval_matchE_inv h with ⟨vs, hvs, hm⟩; cases eval_var_eq hvs rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hm
  rcases eval_global_inv hb with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_ref] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_3_inv hrvs with ⟨rn, rt, rv, rfl, hrn, hrt, hrv⟩
  cases eval_var_eq hrn rfl; cases eval_var_eq hrt rfl; cases eval_var_eq hrv rfl
  rcases eval_rd_ref_inv hp lineNo ls v x hls hrbody with ⟨i, rfl, hi_ge, hmap, _⟩
  refine ⟨i.toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hi_ge]
  · rw [← hls_ref i.toNat, Int.toNat_of_nonneg hi_ge]; exact hmap

private theorem eval_rd_expr_ref_den {p : Prog} (hp : ReadProg p)
    {lineNo st v x : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_expr_ref.body (Result.val x)) :
    DenotesRef dst.exprs v x := by
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, _, _, _, hes, _, _, _⟩
  rcases href with ⟨fmt', ns', ls', es', items', heq, _, _, hes_ref, _⟩
  injection heq with _ ha; injection ha with _ hr0; injection hr0 with _ hr1; injection hr1 with _ hr2; injection hr2 with h3 _; subst h3
  rcases eval_matchE_inv h with ⟨vs, hvs, hm⟩; cases eval_var_eq hvs rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hm
  rcases eval_global_inv hb with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_ref] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_3_inv hrvs with ⟨rn, rt, rv, rfl, hrn, hrt, hrv⟩
  cases eval_var_eq hrn rfl; cases eval_var_eq hrt rfl; cases eval_var_eq hrv rfl
  rcases eval_rd_ref_inv hp lineNo es v x hes hrbody with ⟨i, rfl, hi_ge, hmap, _⟩
  refine ⟨i.toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hi_ge]
  · rw [← hes_ref i.toNat, Int.toNat_of_nonneg hi_ge]; exact hmap

private theorem eval_rd_nat_den {p : Prog} (hp : ReadProg p)
    {lineNo v w : Val}
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_nat.body (Result.val w)) :
    ∃ n : Nat, DenotesNat v n ∧ w = Val.int n := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩; cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ iargs _ hieq hilen hbi =>
    rcases vargs_1_of_len1 hilen with ⟨vi, rfl⟩; subst hieq
    rcases eval_matchE_inv hbi with ⟨vlt, hvlt, hmlt⟩
    rcases eval_int_lt_inv hvlt with ⟨a, b, ha, hb, hvlt_eq⟩
    cases eval_var_eq ha rfl; cases eval_int_eq hb; subst hvlt_eq
    cases hd : decide (a < 0) with
    | true =>
      rw [hd] at hmlt
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_con_hit rfl hmlt))
    | false =>
      rw [hd] at hmlt
      have hbf := matchClause_con_hit rfl (matchClause_con_miss (by decide) hmlt)
      cases eval_var_eq hbf rfl
      have hge : 0 ≤ a := by have := of_decide_eq_false hd; omega
      exact ⟨a.toNat, by simp [DenotesNat, Int.toNat_of_nonneg hge], by simp [Int.toNat_of_nonneg hge]⟩

private theorem eval_rd_bool_den {p : Prog} (hp : ReadProg p)
    {lineNo v w : Val}
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_bool.body (Result.val w)) :
    DenotesBool v w := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩; cases eval_var_eq hvv rfl
  cases hm with
  | conHit _ _ _ _ _ _ args _ heq hlen hb =>
    rw [vargs_nil_of_len0 hlen] at heq; subst heq
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr with hw; exact Or.inl ⟨rfl, hw⟩
  | conMiss _ _ _ _ _ _ _ _ hm2 =>
    cases hm2 with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr with hw; exact Or.inr ⟨rfl, hw⟩
    | conMiss _ _ _ _ _ _ _ _ hm3 =>
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm3))

private theorem eval_rd_string_den {p : Prog} (hp : ReadProg p)
    {lineNo v w : Val}
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_string.body (Result.val w)) :
    DenotesString v w := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩; cases eval_var_eq hvv rfl
  cases hm with
  | conHit _ _ _ _ _ _ args _ heq hlen hb =>
    rcases vargs_1_of_len1 hlen with ⟨cs, rfl⟩; subst heq
    cases eval_var_eq hb rfl; rfl
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))

private theorem eval_rd_array_val_inv {p : Prog} (hp : ReadProg p)
    {lineNo v w : Val}
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_array.body (Result.val w)) :
    v = Val.con "JArr" [w] := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩; cases eval_var_eq hvv rfl
  cases hm with
  | conHit _ _ _ _ _ _ args _ heq hlen hb =>
    rcases vargs_1_of_len1 hlen with ⟨its, rfl⟩; subst heq
    cases eval_var_eq hb rfl; rfl
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))

private theorem eval_rd_name_refs_den {p : Prog} (hp : ReadProg p)
    {lineNo st : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_name_refs.body (Result.val w) →
    ∃ vxs xs : List Val, vs = encodeList vxs ∧ w = encodeList xs ∧ DenotesRefList dst.names vxs xs := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_name_refs.body (Result.val w) →
      ∃ vxs xs : List Val, vs = encodeList vxs ∧ w = encodeList xs ∧ DenotesRefList dst.names vxs xs from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩; cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], [], rfl, hw, Forall₂.nil⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        rcases eval_global_inv hc1 with ⟨n1vs, n1d, hn1vs, hn1look, _, hn1body⟩
        rw [hp.l_rd_name_ref] at hn1look; injection hn1look with hn1d'; subst hn1d'
        rcases evalList_3_inv hn1vs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
        have hc1_den := eval_rd_name_ref_den hp hst href hn1body
        rcases eval_global_inv hc2 with ⟨n2vs, n2d, hn2vs, hn2look, _, hn2body⟩
        rw [hp.l_rd_name_refs] at hn2look; injection hn2look with hn2d'; subst hn2d'
        rcases evalList_3_inv hn2vs with ⟨gn2, gst2, gr2, rfl, hgn2, hgst2, hgr2⟩
        cases eval_var_eq hgn2 rfl; cases eval_var_eq hgst2 rfl; cases eval_var_eq hgr2 rfl
        have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
        rcases ih (sizeOf vrest) hlt vrest rfl c2 hn2body with ⟨vxs, xs, rfl, rfl, hrest⟩
        injection hceq with hw
        exact ⟨vv :: vxs, c1 :: xs, rfl, hw, Forall₂.cons hc1_den hrest⟩
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_names_den {p : Prog} (hp : ReadProg p)
    {lineNo st v w : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_names.body (Result.val w)) :
    ∃ xs : List Val, w = encodeList xs ∧ DenotesNames dst.names v xs := by
  rcases eval_global_inv h with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_name_refs] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_3_inv hrvs with ⟨gn, gst, garr, rfl, hgn, hgst, hgarr⟩
  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
  rcases eval_global_inv hgarr with ⟨avs, ad, havs, halook, _, habody⟩
  rw [hp.l_rd_array] at halook; injection halook with had; subst had
  rcases evalList_2_inv havs with ⟨an, av, rfl, han, hav⟩
  cases eval_var_eq han rfl; cases eval_var_eq hav rfl
  have harr := eval_rd_array_val_inv hp habody
  rcases eval_rd_name_refs_den hp hst href garr w hrbody with ⟨vxs, xs, rfl, rfl, hrefs⟩
  exact ⟨xs, rfl, vxs, harr, hrefs⟩

private theorem eval_rd_level_refs_den {p : Prog} (hp : ReadProg p)
    {lineNo st : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_level_refs.body (Result.val w) →
    ∃ vxs xs : List Val, vs = encodeList vxs ∧ w = encodeList xs ∧ DenotesRefList dst.levels vxs xs := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_level_refs.body (Result.val w) →
      ∃ vxs xs : List Val, vs = encodeList vxs ∧ w = encodeList xs ∧ DenotesRefList dst.levels vxs xs from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩; cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], [], rfl, hw, Forall₂.nil⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        rcases eval_global_inv hc1 with ⟨n1vs, n1d, hn1vs, hn1look, _, hn1body⟩
        rw [hp.l_rd_level_ref] at hn1look; injection hn1look with hn1d'; subst hn1d'
        rcases evalList_3_inv hn1vs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
        have hc1_den := eval_rd_level_ref_den hp hst href hn1body
        rcases eval_global_inv hc2 with ⟨n2vs, n2d, hn2vs, hn2look, _, hn2body⟩
        rw [hp.l_rd_level_refs] at hn2look; injection hn2look with hn2d'; subst hn2d'
        rcases evalList_3_inv hn2vs with ⟨gn2, gst2, gr2, rfl, hgn2, hgst2, hgr2⟩
        cases eval_var_eq hgn2 rfl; cases eval_var_eq hgst2 rfl; cases eval_var_eq hgr2 rfl
        have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
        rcases ih (sizeOf vrest) hlt vrest rfl c2 hn2body with ⟨vxs, xs, rfl, rfl, hrest⟩
        injection hceq with hw
        exact ⟨vv :: vxs, c1 :: xs, rfl, hw, Forall₂.cons hc1_den hrest⟩
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_enum_den {p : Prog} (hp : ReadProg p)
    (lineNo v : Val) (names values : List Val) (w : Val)
    (h : Eval p [("n", lineNo), ("v", v), ("names", encodeList names), ("values", encodeList values)]
      fn_rd_enum.body (Result.val w)) :
    ∃ k : Nat, ∃ cs : Val, v = Val.con "JStr" [cs] ∧ names[k]? = some cs ∧ values[k]? = some w := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩; cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ sargs _ hseq hslen hbs =>
    rcases vargs_1_of_len1 hslen with ⟨vcs, rfl⟩; subst hseq
    rcases eval_matchE_inv hbs with ⟨vpos, hvpos, hmpos⟩
    rcases eval_global_inv hvpos with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
    rw [hp.l_position] at hplook; injection hplook with hpd; subst hpd
    rcases evalList_2_inv hpvs with ⟨px, pxs, rfl, hpx, hpxs⟩
    cases eval_var_eq hpx rfl; cases eval_var_eq hpxs rfl
    rcases eval_global_inv hpbody with ⟨pfvs, pfd, hpfvs, hpflook, _, hpfbody⟩
    rw [hp.l_position_from] at hpflook; injection hpflook with hpfd; subst hpfd
    rcases evalList_3_inv hpfvs with ⟨pfx, pfxs, pfi, rfl, hpfx, hpfxs, hpfi⟩
    cases eval_var_eq hpfx rfl; cases eval_var_eq hpfxs rfl
    have hpfi' := eval_int_inv hpfi; injection hpfi' with hpfi''; subst hpfi''
    rcases eval_position_from_inv hp.l_position_from vcs names 0 vpos hpfbody with ⟨rfl, _⟩ | ⟨k, hk, hget, rfl⟩
    · have hmpos2 := matchClause_con_miss (by decide) hmpos
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_con_hit rfl hmpos2))
    · have hbsome := matchClause_con_hit (vargs := [Val.int (0 + k)]) rfl hmpos
      rcases eval_global_inv hbsome with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [hp.l_nth] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_2_inv hnvs with ⟨nxs, ni, rfl, hnxs, hni⟩
      cases eval_var_eq hnxs rfl; cases eval_var_eq hni rfl
      have h0k : (0 : Int) + (k : Int) = (k : Int) := by omega
      rw [h0k] at hnbody
      exact ⟨k, vcs, rfl, hget, eval_nth_inv hp.l_nth values k w hnbody⟩

private theorem eval_rd_binder_info_den {p : Prog} (hp : ReadProg p)
    {lineNo v w : Val}
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_binder_info.body (Result.val w)) :
    DenotesBinderInfo v := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_rd_enum] at hlook; injection hlook with hd; subst hd
  rcases evalList_4_inv hvs with ⟨v1, v2, v3, v4, rfl, h1, h2, h3, h4⟩
  cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl
  have h3' := eval_exprStrList ["default", "implicit", "strictImplicit", "instImplicit"] v3 h3; subst h3'
  -- v4 is encodeList [True, True, True, True]
  rcases eval_con_inv h4 with ⟨_, h4a, h4r⟩; rcases evalList_2_inv h4a with ⟨b1, _, rfl, _, h4b⟩
  rcases eval_con_inv h4b with ⟨_, h4c, h4r2⟩; rcases evalList_2_inv h4c with ⟨b2, _, rfl, _, h4d⟩
  rcases eval_con_inv h4d with ⟨_, h4e, h4r3⟩; rcases evalList_2_inv h4e with ⟨b3, _, rfl, _, h4f⟩
  rcases eval_con_inv h4f with ⟨_, h4g, h4r4⟩; rcases evalList_2_inv h4g with ⟨b4, _, rfl, _, h4h⟩
  have h4h' := eval_nil_inv h4h; subst h4h'
  injection h4r4 with e4; subst e4; injection h4r3 with e3; subst e3
  injection h4r2 with e2; subst e2; injection h4r with e1; subst e1
  rcases eval_rd_enum_den hp lineNo v
    (["default", "implicit", "strictImplicit", "instImplicit"].map encodeStr) [b1, b2, b3, b4] w hbody with
    ⟨k, cs, rfl, hget, _⟩
  match k with
  | 0 => simp at hget; subst hget; exact Or.inl rfl
  | 1 => simp at hget; subst hget; exact Or.inr (Or.inl rfl)
  | 2 => simp at hget; subst hget; exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => simp at hget; subst hget; exact Or.inr (Or.inr (Or.inr rfl))
  | n + 4 => simp at hget

private theorem eval_rd_nat_string_den {p : Prog} (hp : ReadProg p)
    {lineNo v w : Val}
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_nat_string.body (Result.val w)) :
    ∃ n : Int, DenotesNatString v n ∧ w = Val.int n := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩; cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ sargs _ hseq hslen hbs =>
    rcases vargs_1_of_len1 hslen with ⟨vcs, rfl⟩; subst hseq
    rcases eval_letE_inv hbs with ⟨vk, hvk, hcond1⟩
    rcases eval_global_inv hvk with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_length] at hllook; injection hllook with hld; subst hld
    rcases evalList_1_inv hlvs with ⟨gl, rfl, hgl⟩; cases eval_var_eq hgl rfl
    rcases eval_matchE_inv hcond1 with ⟨vnot, hvnot, hmnot⟩
    cases hmnot with
    | conHit _ _ _ _ _ _ _ _ _ _ hbt =>
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hbt)
    | conMiss _ _ _ _ _ _ _ _ hmnot2 =>
      cases hmnot2 with
      | conMiss _ _ _ _ _ _ _ _ hmnot3 => exact absurd hmnot3 matchClause_nil_false
      | conHit _ _ _ _ _ _ fargs _ hfeq hflen hbf =>
        rw [vargs_nil_of_len0 hflen] at hfeq; subst hfeq
        rcases eval_global_inv hvnot with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
        rw [hp.l_not] at hnlook; injection hnlook with hnd; subst hnd
        rcases evalList_1_inv hnvs with ⟨vdig, rfl, hvdig⟩
        rcases eval_not_inv hnbody with ⟨rfl, _⟩ | ⟨_, hne⟩
        · rcases eval_global_inv hvdig with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
          rw [hp.l_digits_p] at hdlook; injection hdlook with hdd; subst hdd
          rcases evalList_1_inv hdvs with ⟨gd, rfl, hgd⟩; cases eval_var_eq hgd rfl
          rcases eval_digits_true_inv hp.l_all_digits_p vcs hdbody with ⟨cs, rfl, hne_cs, hdig⟩
          rcases eval_length_inv hp.l_length _ vk hlbody with ⟨cvals, hcvals, rfl⟩
          rw [encodeIntList_eq_encodeList] at hcvals
          have := encodeList_injective hcvals; subst this
          rw [List.length_map] at hbf
          rcases eval_matchE_inv hbf with ⟨vlead, hvlead, hmlead⟩
          cases hmlead with
          | conHit _ _ _ _ _ _ _ _ _ _ hbl =>
            exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hbl)
          | conMiss _ _ _ _ _ _ _ _ hmlead2 =>
            cases hmlead2 with
            | conMiss _ _ _ _ _ _ _ _ hmlead3 => exact absurd hmlead3 matchClause_nil_false
            | conHit _ _ _ _ _ _ f2args _ hf2eq hf2len hbelse =>
              rw [vargs_nil_of_len0 hf2len] at hf2eq; subst hf2eq
              -- Show (cs.length > 1 → cs.head? ≠ some 48) from hvlead = False
              have hno_lead : cs.length > 1 → cs.head? ≠ some 48 := by
                intro hgt hhead
                cases cs with
                | nil => simp at hhead
                | cons c0 crest =>
                  simp only [List.head?, Option.some.injEq] at hhead; subst hhead
                  rcases eval_matchE_inv hvlead with ⟨v1, hv1, hm1⟩
                  rcases eval_int_lt_inv hv1 with ⟨a, b, ha, hb, hv1_eq⟩
                  cases eval_int_eq ha
                  cases eval_var_eq hb rfl; subst hv1_eq
                  have hlt_true : decide ((1 : Int) < ((48 :: crest).length : Int)) = true := by
                    simp only [decide_eq_true_eq]; omega
                  rw [hlt_true] at hm1
                  have hbt := matchClause_con_hit rfl hm1
                  rcases eval_equal_inv hbt with ⟨e1, e2, b, he1, he2, hbw, _, hbf_ne⟩
                  cases b with
                  | true => simp [boolVal] at hbw
                  | false =>
                    -- e1 = take 1 (48 :: crest) = [48], e2 = [48], contradiction with hbf_ne
                    rcases eval_global_inv he1 with ⟨tvs, td, htvs, htlook, _, htbody⟩
                    rw [hp.l_take] at htlook; injection htlook with htd; subst htd
                    rcases evalList_2_inv htvs with ⟨tn, txs, rfl, htn, htxs⟩
                    have htn' := eval_int_inv htn; injection htn' with htn''; subst htn''
                    cases eval_var_eq htxs rfl
                    have he1_eq : e1 = Val.con "Cons" [Val.int 48, Val.con "Nil" []] :=
                      eval_take_inv hp.l_take 1 (48 :: crest) e1 htbody
                    have he2_eq : e2 = Val.con "Cons" [Val.int 48, Val.con "Nil" []] := by
                      rcases eval_cons_int_inv he2 with ⟨r, hr, rfl⟩
                      rw [eval_nil_inv hr]
                    exact hbf_ne rfl (he1_eq.trans he2_eq.symm)
              rcases eval_global_inv hbelse with ⟨dvvs, dvd, hdvvs, hdvlook, _, hdvbody⟩
              rw [hp.l_digits_value] at hdvlook; injection hdvlook with hdvd'; subst hdvd'
              rcases evalList_2_inv hdvvs with ⟨dvc, dvk, rfl, hdvc, hdvk⟩
              cases eval_var_eq hdvc rfl; cases eval_var_eq hdvk rfl
              have hw := eval_digits_value_inv hp cs w hdvbody
              exact ⟨digitsVal cs, ⟨cs, rfl, ⟨hne_cs, hdig⟩, hno_lead, rfl⟩, hw⟩
        · simp at hne

private theorem eval_rd_hints_den {p : Prog} (hp : ReadProg p)
    {lineNo v w : Val}
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_hints.body (Result.val w)) :
    DenotesHint v w := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩; cases eval_var_eq hvv rfl
  cases hm with
  | conHit _ _ _ _ _ _ sargs _ hseq hslen hbs =>
    rcases vargs_1_of_len1 hslen with ⟨vcs, rfl⟩; subst hseq
    rcases eval_global_inv hbs with ⟨evs, ed, hevs, helook, _, hebody⟩
    rw [hp.l_rd_enum] at helook; injection helook with hed; subst hed
    rcases evalList_4_inv hevs with ⟨e1, e2, e3, e4, rfl, he1, he2, he3, he4⟩
    cases eval_var_eq he1 rfl; cases eval_var_eq he2 rfl
    have he3' := eval_exprStrList ["opaque", "abbrev"] e3 he3; subst he3'
    rcases eval_con_inv he4 with ⟨c1, hc1, hr1⟩
    rcases evalList_2_inv hc1 with ⟨v1, v1r, rfl, hv1, hv1r⟩
    rcases eval_con_inv hv1 with ⟨z1, hz1, hz1r⟩; rw [evalList_nil_inv hz1] at hz1r; injection hz1r with hv1'; subst hv1'
    rcases eval_con_inv hv1r with ⟨c2, hc2, hr2⟩
    rcases evalList_2_inv hc2 with ⟨v2, v2r, rfl, hv2, hv2r⟩
    rcases eval_con_inv hv2 with ⟨z2, hz2, hz2r⟩; rw [evalList_nil_inv hz2] at hz2r; injection hz2r with hv2'; subst hv2'
    have hv2r' := eval_nil_inv hv2r; subst hv2r'
    injection hr2 with e2'; subst e2'; injection hr1 with e1'; subst e1'
    rcases eval_rd_enum_den hp lineNo _ (["opaque", "abbrev"].map encodeStr)
      [Val.con "HintOpaque" [], Val.con "HintAbbrev" []] w hebody with ⟨k, cs, hjeq, hget, hval⟩
    injection hjeq with _ hja; injection hja with hcs; subst hcs
    match k with
    | 0 => simp at hget hval; subst hget; subst hval; exact Or.inl ⟨rfl, rfl⟩
    | 1 => simp at hget hval; subst hget; subst hval; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | n + 2 => simp at hget
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    have hb := matchClause_default_inv hm_def
    rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
    rcases evalList_1_inv hcvs with ⟨vn, rfl, hvn⟩
    rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
    rw [hp.l_rd_nat] at hnlook; injection hnlook with hnd; subst hnd
    rcases evalList_2_inv hnvs with ⟨gn, gget, rfl, hgn, hgget⟩
    cases eval_var_eq hgn rfl
    rcases eval_rd_nat_den hp hnbody with ⟨n, hnat, rfl⟩
    rcases eval_global_inv hgget with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_rd_get] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨gobj, gkey, rfl, hgobj, hgkey⟩
    rcases eval_rd_object_str_inv hp (keys := ["regular"]) rfl rfl hgobj with ⟨kvs, rfl, hobj⟩
    have hkey' := eval_exprStr "regular" gkey hgkey; subst hkey'
    rcases eval_matchE_inv hgbody with ⟨vr, hvr, hm2⟩
    rcases eval_global_inv hvr with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
    rw [hp.l_rd_field] at hflook; injection hflook with hfd; subst hfd
    rcases evalList_2_inv hfvs with ⟨f1, f2, rfl, hf1, hf2⟩
    cases eval_var_eq hf1 rfl; cases eval_var_eq hf2 rfl
    rcases eval_rd_field_inv hp.l_rd_field kvs (encodeStr "regular") vr hfbody with ⟨rfl, _⟩ | ⟨fv, hmem, rfl⟩
    · exact absurd (matchClause_con_miss (by decide) hm2) matchClause_nil_false
    · have hbs := matchClause_con_hit (vargs := [fv]) rfl hm2
      cases eval_var_eq hbs rfl
      injection hceq with hw
      exact Or.inr (Or.inr ⟨kvs, gget, n, hobj, hmem, hnat, hw⟩)

private theorem eval_rd_safety_den {p : Prog} (hp : ReadProg p)
    {lineNo v w : Val}
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_safety.body (Result.val w)) :
    DenotesSafety v w := by
  rcases eval_global_inv h with ⟨evs, ed, hevs, helook, _, hebody⟩
  rw [hp.l_rd_enum] at helook; injection helook with hed; subst hed
  rcases evalList_4_inv hevs with ⟨e1, e2, e3, e4, rfl, he1, he2, he3, he4⟩
  cases eval_var_eq he1 rfl; cases eval_var_eq he2 rfl
  have he3' := eval_exprStrList ["unsafe", "safe", "partial"] e3 he3; subst he3'
  rcases eval_con_inv he4 with ⟨c1, hc1, hr1⟩
  rcases evalList_2_inv hc1 with ⟨v1, v1r, rfl, hv1, hv1r⟩
  rcases eval_con_inv hv1 with ⟨z1, hz1, hz1r⟩; rw [evalList_nil_inv hz1] at hz1r; injection hz1r with hv1'; subst hv1'
  rcases eval_con_inv hv1r with ⟨c2, hc2, hr2⟩
  rcases evalList_2_inv hc2 with ⟨v2, v2r, rfl, hv2, hv2r⟩
  rcases eval_con_inv hv2 with ⟨z2, hz2, hz2r⟩; rw [evalList_nil_inv hz2] at hz2r; injection hz2r with hv2'; subst hv2'
  rcases eval_con_inv hv2r with ⟨c3, hc3, hr3⟩
  rcases evalList_2_inv hc3 with ⟨v3, v3r, rfl, hv3, hv3r⟩
  rcases eval_con_inv hv3 with ⟨z3, hz3, hz3r⟩; rw [evalList_nil_inv hz3] at hz3r; injection hz3r with hv3'; subst hv3'
  have hv3r' := eval_nil_inv hv3r; subst hv3r'
  injection hr3 with e3'; subst e3'; injection hr2 with e2'; subst e2'; injection hr1 with e1'; subst e1'
  rcases eval_rd_enum_den hp lineNo v (["unsafe", "safe", "partial"].map encodeStr)
    [Val.con "False" [], Val.con "True" [], Val.con "False" []] w hebody with ⟨k, cs, rfl, hget, hval⟩
  match k with
  | 0 => simp at hget hval; subst hget; subst hval; exact Or.inr ⟨Or.inl rfl, rfl⟩
  | 1 => simp at hget hval; subst hget; subst hval; exact Or.inl ⟨rfl, rfl⟩
  | 2 => simp at hget hval; subst hget; subst hval; exact Or.inr ⟨Or.inr rfl, rfl⟩
  | n + 3 => simp at hget

private theorem eval_rd_quot_kind_den {p : Prog} (hp : ReadProg p)
    {lineNo v w : Val}
    (h : Eval p [("n", lineNo), ("v", v)] fn_rd_quot_kind.body (Result.val w)) :
    DenotesQuotKind v w := by
  rcases eval_global_inv h with ⟨evs, ed, hevs, helook, _, hebody⟩
  rw [hp.l_rd_enum] at helook; injection helook with hed; subst hed
  rcases evalList_4_inv hevs with ⟨e1, e2, e3, e4, rfl, he1, he2, he3, he4⟩
  cases eval_var_eq he1 rfl; cases eval_var_eq he2 rfl
  have he3' := eval_exprStrList ["type", "ctor", "lift", "ind"] e3 he3; subst he3'
  rcases eval_con_inv he4 with ⟨c1, hc1, hr1⟩
  rcases evalList_2_inv hc1 with ⟨v1, v1r, rfl, hv1, hv1r⟩
  rcases eval_con_inv hv1 with ⟨z1, hz1, hz1r⟩; rw [evalList_nil_inv hz1] at hz1r; injection hz1r with hv1'; subst hv1'
  rcases eval_con_inv hv1r with ⟨c2, hc2, hr2⟩
  rcases evalList_2_inv hc2 with ⟨v2, v2r, rfl, hv2, hv2r⟩
  rcases eval_con_inv hv2 with ⟨z2, hz2, hz2r⟩; rw [evalList_nil_inv hz2] at hz2r; injection hz2r with hv2'; subst hv2'
  rcases eval_con_inv hv2r with ⟨c3, hc3, hr3⟩
  rcases evalList_2_inv hc3 with ⟨v3, v3r, rfl, hv3, hv3r⟩
  rcases eval_con_inv hv3 with ⟨z3, hz3, hz3r⟩; rw [evalList_nil_inv hz3] at hz3r; injection hz3r with hv3'; subst hv3'
  rcases eval_con_inv hv3r with ⟨c4, hc4, hr4⟩
  rcases evalList_2_inv hc4 with ⟨v4, v4r, rfl, hv4, hv4r⟩
  rcases eval_con_inv hv4 with ⟨z4, hz4, hz4r⟩; rw [evalList_nil_inv hz4] at hz4r; injection hz4r with hv4'; subst hv4'
  have hv4r' := eval_nil_inv hv4r; subst hv4r'
  injection hr4 with e4'; subst e4'; injection hr3 with e3'; subst e3'
  injection hr2 with e2'; subst e2'; injection hr1 with e1'; subst e1'
  rcases eval_rd_enum_den hp lineNo v (["type", "ctor", "lift", "ind"].map encodeStr)
    [Val.con "QType" [], Val.con "QCtor" [], Val.con "QLift" [], Val.con "QInd" []] w hebody with
    ⟨k, cs, rfl, hget, hval⟩
  match k with
  | 0 => simp at hget hval; subst hget; subst hval; exact Or.inl ⟨rfl, rfl⟩
  | 1 => simp at hget hval; subst hget; subst hval; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | 2 => simp at hget hval; subst hget; subst hval; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | 3 => simp at hget hval; subst hget; subst hval; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | n + 4 => simp at hget

private theorem eval_adjoin_den {p : Prog}
    (hl_m : lookupProg p "member?" = some fn_member_p)
    (x : Val) (xs : List Val) (w : Val)
    (h : Eval p [("x", x), ("xs", encodeList xs)] fn_adjoin.body (Result.val w)) :
    (x ∈ xs ∧ w = encodeList xs) ∨ (x ∉ xs ∧ w = encodeList (x :: xs)) := by
  rcases eval_matchE_inv h with ⟨vm, hvm, hm⟩
  rcases eval_global_inv hvm with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
  rw [hl_m] at hmlook; injection hmlook with hmd; subst hmd
  rcases evalList_2_inv hmvs with ⟨mx, mxs, rfl, hmx, hmxs⟩
  cases eval_var_eq hmx rfl; cases eval_var_eq hmxs rfl
  rcases eval_member_inv hl_m x xs vm hmbody with ⟨bm, rfl, hmt, hmf⟩
  cases bm with
  | true =>
    have hb := matchClause_con_hit rfl hm
    cases eval_var_eq hb rfl
    exact Or.inl ⟨hmt rfl, rfl⟩
  | false =>
    have hb := matchClause_con_hit rfl (matchClause_con_miss (by decide) hm)
    rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
    injection hceq with hw; subst hw
    exact Or.inr ⟨hmf rfl, rfl⟩

private theorem eval_rd_dedup_onto_den {p : Prog}
    (hl_do : lookupProg p "rd-dedup-onto" = some fn_rd_dedup_onto)
    (hl_adj : lookupProg p "adjoin" = some fn_adjoin)
    (hl_m : lookupProg p "member?" = some fn_member_p) :
    ∀ (xs seen : List Val) (w : Val),
    Eval p [("xs", encodeList xs), ("seen", encodeList seen)] fn_rd_dedup_onto.body (Result.val w) →
    ∃ ys : List Val, w = encodeList ys ∧ DedupOnto xs seen ys
  | [], seen, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩; cases eval_var_eq hvx rfl
    have hb := matchClause_con_hit rfl hm; cases eval_var_eq hb rfl
    exact ⟨seen, rfl, DedupOnto.nil seen⟩
  | x :: rest, seen, w, h => by
    rcases eval_matchE_inv h with ⟨vx, hvx, hm⟩; cases eval_var_eq hvx rfl
    have hb := matchClause_con_hit (vargs := [x, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hl_do] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨gr, gseen, rfl, hgr, hgseen⟩
    cases eval_var_eq hgr rfl
    rcases eval_global_inv hgseen with ⟨avs, ad, havs, halook, _, habody⟩
    rw [hl_adj] at halook; injection halook with had; subst had
    rcases evalList_2_inv havs with ⟨ax, as, rfl, hax, has⟩
    cases eval_var_eq hax rfl; cases eval_var_eq has rfl
    rcases eval_adjoin_den hl_m x seen gseen habody with ⟨hmem, rfl⟩ | ⟨hnmem, rfl⟩
    · rcases eval_rd_dedup_onto_den hl_do hl_adj hl_m rest seen w hgbody with ⟨ys, rfl, hd⟩
      exact ⟨ys, rfl, DedupOnto.skip x rest seen ys hmem hd⟩
    · rcases eval_rd_dedup_onto_den hl_do hl_adj hl_m rest (x :: seen) w hgbody with ⟨ys, rfl, hd⟩
      exact ⟨ys, rfl, DedupOnto.keep x rest seen ys hnmem hd⟩

private theorem eval_rd_dedup_den {p : Prog} (hp : ReadProg p)
    (xs : List Val) (w : Val)
    (h : Eval p [("xs", encodeList xs)] fn_rd_dedup.body (Result.val w)) :
    ∃ ys : List Val, w = encodeList ys ∧ Dedup xs ys := by
  rcases eval_global_inv h with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_reverse] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_1_inv hrvs with ⟨vdo, rfl, hvdo⟩
  rcases eval_global_inv hvdo with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_rd_dedup_onto] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_2_inv hdvs with ⟨dx, dnil, rfl, hdx, hdnil⟩
  cases eval_var_eq hdx rfl
  have hdnil' := eval_nil_inv hdnil; subst hdnil'
  rcases eval_rd_dedup_onto_den hp.l_rd_dedup_onto hp.l_adjoin hp.l_member_p xs [] vdo hdbody with ⟨ys, rfl, hd⟩
  have hrev := eval_reverse_inv hp.l_reverse_onto ys w hrbody
  exact ⟨ys.reverse, hrev, ⟨ys, hd, rfl⟩⟩

-- Compact field-accessor + decoder combinators for `rd-get f "k"`

private theorem eval_field_name_ref_den {p : Prog} (hp : ReadProg p)
    {env : Env} {lineNo st w : Val} {dst : DeclReadState} {kvs : List (Val × Val)} (k : String)
    (hn : lookupEnv env "n" = some lineNo)
    (hs : lookupEnv env "st" = some st)
    (hf : lookupEnv env "f" = some (encodeFields kvs))
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p env (Expr.global "rd-name-ref" [Expr.var "n", Expr.var "st",
      Expr.global "rd-get" [Expr.var "f", exprStr k]]) (Result.val w)) :
    ∃ v, FieldVal kvs k v ∧ DenotesRef dst.names v w := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_rd_name_ref] at hlook; injection hlook with hd; subst hd
  rcases evalList_3_inv hvs with ⟨v1, v2, v3, rfl, h1, h2, h3⟩
  cases eval_var_eq h1 hn; cases eval_var_eq h2 hs
  exact ⟨v3, eval_rd_get_str_inv hp hf h3, eval_rd_name_ref_den hp hst href hbody⟩

private theorem eval_field_expr_ref_den {p : Prog} (hp : ReadProg p)
    {env : Env} {lineNo st w : Val} {dst : DeclReadState} {kvs : List (Val × Val)} (k : String)
    (hn : lookupEnv env "n" = some lineNo)
    (hs : lookupEnv env "st" = some st)
    (hf : lookupEnv env "f" = some (encodeFields kvs))
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p env (Expr.global "rd-expr-ref" [Expr.var "n", Expr.var "st",
      Expr.global "rd-get" [Expr.var "f", exprStr k]]) (Result.val w)) :
    ∃ v, FieldVal kvs k v ∧ DenotesRef dst.exprs v w := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_rd_expr_ref] at hlook; injection hlook with hd; subst hd
  rcases evalList_3_inv hvs with ⟨v1, v2, v3, rfl, h1, h2, h3⟩
  cases eval_var_eq h1 hn; cases eval_var_eq h2 hs
  exact ⟨v3, eval_rd_get_str_inv hp hf h3, eval_rd_expr_ref_den hp hst href hbody⟩

private theorem eval_field_names_den {p : Prog} (hp : ReadProg p)
    {env : Env} {lineNo st w : Val} {dst : DeclReadState} {kvs : List (Val × Val)} (k : String)
    (hn : lookupEnv env "n" = some lineNo)
    (hs : lookupEnv env "st" = some st)
    (hf : lookupEnv env "f" = some (encodeFields kvs))
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p env (Expr.global "rd-names" [Expr.var "n", Expr.var "st",
      Expr.global "rd-get" [Expr.var "f", exprStr k]]) (Result.val w)) :
    ∃ v xs, FieldVal kvs k v ∧ w = encodeList xs ∧ DenotesNames dst.names v xs := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_rd_names] at hlook; injection hlook with hd; subst hd
  rcases evalList_3_inv hvs with ⟨v1, v2, v3, rfl, h1, h2, h3⟩
  cases eval_var_eq h1 hn; cases eval_var_eq h2 hs
  rcases eval_rd_names_den hp hst href hbody with ⟨xs, rfl, hden⟩
  exact ⟨v3, xs, eval_rd_get_str_inv hp hf h3, rfl, hden⟩

private theorem eval_field_nat_den {p : Prog} (hp : ReadProg p)
    {env : Env} {lineNo w : Val} {kvs : List (Val × Val)} (k : String)
    (hn : lookupEnv env "n" = some lineNo)
    (hf : lookupEnv env "f" = some (encodeFields kvs))
    (h : Eval p env (Expr.global "rd-nat" [Expr.var "n",
      Expr.global "rd-get" [Expr.var "f", exprStr k]]) (Result.val w)) :
    ∃ v, ∃ i : Nat, FieldVal kvs k v ∧ DenotesNat v i ∧ w = Val.int i := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_rd_nat] at hlook; injection hlook with hd; subst hd
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases eval_var_eq h1 hn
  rcases eval_rd_nat_den hp hbody with ⟨i, hnat, hw⟩
  exact ⟨v2, i, eval_rd_get_str_inv hp hf h2, hnat, hw⟩

private theorem eval_field_bool_den {p : Prog} (hp : ReadProg p)
    {env : Env} {lineNo w : Val} {kvs : List (Val × Val)} (k : String)
    (hn : lookupEnv env "n" = some lineNo)
    (hf : lookupEnv env "f" = some (encodeFields kvs))
    (h : Eval p env (Expr.global "rd-bool" [Expr.var "n",
      Expr.global "rd-get" [Expr.var "f", exprStr k]]) (Result.val w)) :
    ∃ v, FieldVal kvs k v ∧ DenotesBool v w := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_rd_bool] at hlook; injection hlook with hd; subst hd
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases eval_var_eq h1 hn
  exact ⟨v2, eval_rd_get_str_inv hp hf h2, eval_rd_bool_den hp hbody⟩

private theorem eval_field_string_den {p : Prog} (hp : ReadProg p)
    {env : Env} {lineNo w : Val} {kvs : List (Val × Val)} (k : String)
    (hn : lookupEnv env "n" = some lineNo)
    (hf : lookupEnv env "f" = some (encodeFields kvs))
    (h : Eval p env (Expr.global "rd-string" [Expr.var "n",
      Expr.global "rd-get" [Expr.var "f", exprStr k]]) (Result.val w)) :
    ∃ v, FieldVal kvs k v ∧ DenotesString v w := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [hp.l_rd_string] at hlook; injection hlook with hd; subst hd
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, h1, h2⟩
  cases eval_var_eq h1 hn
  exact ⟨v2, eval_rd_get_str_inv hp hf h2, eval_rd_string_den hp hbody⟩

private theorem eval_rd_name_record_den {p : Prog} (hp : ReadProg p)
    {lineNo st idx kind payload st' : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("index", idx), ("kind", kind), ("payload", payload)]
      fn_rd_name_record.body (Result.val st')) :
    ∃ i : Nat, ∃ x : Val,
      idx = Val.con "JInt" [Val.int i] ∧
      dst.names i = none ∧
      ((kind = encodeStr "str" ∧ ∃ kvs vpre vstr pre s,
        JsonObjExact payload ["pre", "str"] kvs ∧
        FieldVal kvs "pre" vpre ∧ DenotesRef dst.names vpre pre ∧
        FieldVal kvs "str" vstr ∧ DenotesString vstr s ∧
        x = Val.con "Str" [pre, s]) ∨
       (kind = encodeStr "num" ∧ ∃ kvs vpre vi pre, ∃ num : Nat,
        JsonObjExact payload ["pre", "i"] kvs ∧
        FieldVal kvs "pre" vpre ∧ DenotesRef dst.names vpre pre ∧
        FieldVal kvs "i" vi ∧ DenotesNat vi num ∧
        x = Val.con "Num" [pre, Val.int num])) ∧
      StateRefines hp st' { dst with names := tableUpdate dst.names i x } := by
  rcases eval_letE_inv h with ⟨vx, hvx, hbody⟩
  have hwf_and_den : WFName vx ∧
      ((kind = encodeStr "str" ∧ ∃ kvs vpre vstr pre s,
        JsonObjExact payload ["pre", "str"] kvs ∧
        FieldVal kvs "pre" vpre ∧ DenotesRef dst.names vpre pre ∧
        FieldVal kvs "str" vstr ∧ DenotesString vstr s ∧
        vx = Val.con "Str" [pre, s]) ∨
       (kind = encodeStr "num" ∧ ∃ kvs vpre vi pre, ∃ num : Nat,
        JsonObjExact payload ["pre", "i"] kvs ∧
        FieldVal kvs "pre" vpre ∧ DenotesRef dst.names vpre pre ∧
        FieldVal kvs "i" vi ∧ DenotesNat vi num ∧
        vx = Val.con "Num" [pre, Val.int num])) := by
    rcases eval_matchE_inv hvx with ⟨v1, hv1, hm1⟩
    cases hm1 with
    | conHit _ _ _ _ _ _ targs _ hteq htlen hb1 =>
      rw [vargs_nil_of_len0 htlen] at hteq; subst hteq
      have hkind := eval_equal_var_str_true_inv "str" rfl hv1
      rcases eval_letE_inv hb1 with ⟨vf, hvf, hstr⟩
      rcases eval_rd_object_str_inv hp (keys := ["pre", "str"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
      rcases eval_con_inv hstr with ⟨svs, hsvs, hseq⟩
      rcases evalList_2_inv hsvs with ⟨spre, sstr, rfl, hpre, hstr'⟩
      rcases eval_field_name_ref_den hp "pre" rfl rfl rfl hst href hpre with ⟨vpre, hfpre, hdpre⟩
      rcases eval_field_string_den hp "str" rfl rfl hstr' with ⟨vstr, hfstr, hdstr⟩
      -- Also extract WFName spre from hpre
      have hpre_wf : WFName spre := by
        rcases eval_global_inv hpre with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
        rw [hp.l_rd_name_ref] at hnlook; injection hnlook with hnd; subst hnd
        rcases evalList_3_inv hnvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
        exact eval_rd_name_ref_inv hp lineNo st gv spre hst hnbody
      injection hseq with hvx_eq; subst hvx_eq
      exact ⟨WFName.str spre sstr hpre_wf, Or.inl ⟨hkind, kvs, vpre, vstr, spre, sstr, hobj, hfpre, hdpre, hfstr, hdstr, rfl⟩⟩
    | conMiss _ _ _ _ _ _ _ _ hm1' =>
      cases hm1' with
      | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
      | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
        rcases eval_matchE_inv hb1f with ⟨v2, hv2, hm2⟩
        cases hm2 with
        | conHit _ _ _ _ _ _ targs _ hteq htlen hb2 =>
          rw [vargs_nil_of_len0 htlen] at hteq; subst hteq
          have hkind := eval_equal_var_str_true_inv "num" rfl hv2
          rcases eval_letE_inv hb2 with ⟨vf, hvf, hnum⟩
          rcases eval_rd_object_str_inv hp (keys := ["pre", "i"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
          rcases eval_con_inv hnum with ⟨nvs, hnvs, hneq⟩
          rcases evalList_2_inv hnvs with ⟨npre, ni, rfl, hpre, hni⟩
          rcases eval_field_name_ref_den hp "pre" rfl rfl rfl hst href hpre with ⟨vpre, hfpre, hdpre⟩
          rcases eval_field_nat_den hp "i" rfl rfl hni with ⟨vi, num, hfi, hdi, rfl⟩
          have hpre_wf : WFName npre := by
            rcases eval_global_inv hpre with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
            rw [hp.l_rd_name_ref] at hplook; injection hplook with hpd; subst hpd
            rcases evalList_3_inv hpvs with ⟨gn, gst, gv, rfl, hgn, hgst, _⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
            exact eval_rd_name_ref_inv hp lineNo st gv npre hst hpbody
          injection hneq with hvx_eq; subst hvx_eq
          exact ⟨WFName.num npre num hpre_wf (Int.natCast_nonneg num),
            Or.inr ⟨hkind, kvs, vpre, vi, npre, num, hobj, hfpre, hdpre, hfi, hdi, rfl⟩⟩
        | conMiss _ _ _ _ _ _ _ _ hm2' =>
          cases hm2' with
          | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
          | conHit _ _ _ _ _ _ _ _ _ _ hb2f =>
            exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hb2f)
  rcases hwf_and_den with ⟨hwf_x, hden_x⟩
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, _, hns, hls, hes, _, _, _⟩
  rcases href with ⟨fmt', ns', ls', es', items', heq, hns_r, hls_r, hes_r, hit_r⟩
  injection heq with _ ha; injection ha with h0 hr0; injection hr0 with h1 hr1; injection hr1 with h2 hr2; injection hr2 with h3 hr3
  injection hr3 with h4 _; subst h0; subst h1; subst h2; subst h3; have h4' := encodeList_injective h4; subst h4'
  rcases eval_matchE_inv hbody with ⟨vst, hvst, hmst⟩; cases eval_var_eq hvst rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hmst
  rcases eval_con_inv hb with ⟨svs, hsvs, hseq⟩
  rcases evalList_5_inv hsvs with ⟨fmt'', ns'', ls'', es'', items'', rfl, hfmt', hns', hls', hes', hitems'⟩
  cases eval_var_eq hfmt' rfl; cases eval_var_eq hls' rfl; cases eval_var_eq hes' rfl; cases eval_var_eq hitems' rfl
  rcases eval_global_inv hns' with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_rd_define] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_4_inv hdvs with ⟨dn, dt, didx, dx, rfl, hdn, hdt, hdidx, hdx⟩
  cases eval_var_eq hdn rfl; cases eval_var_eq hdt rfl; cases eval_var_eq hdidx rfl; cases eval_var_eq hdx rfl
  rcases eval_rd_define_inv hp lineNo ns idx vx ns'' hns hwf_x hdbody with ⟨i, rfl, hi_ge, hfresh, _, hmap_i, hother⟩
  injection hseq with hst'_eq
  have hi_eq : (i.toNat : Int) = i := Int.toNat_of_nonneg hi_ge
  refine ⟨i.toNat, vx, by rw [hi_eq], ?_, hden_x, fmt, ns'', ls, es, items, hst'_eq, ?_, hls_r, hes_r, hit_r⟩
  · rw [← hns_r i.toNat, hi_eq]; exact hfresh
  · intro j
    by_cases hji : j = i.toNat
    · subst hji; simp only [tableUpdate, ite_true, hi_eq]; exact hmap_i
    · have hji' : (j : Int) ≠ i := fun h => hji (by omega)
      simp only [tableUpdate, hji, ite_false]; rw [hother j hji', hns_r j]

private theorem eval_rd_level_pair_den {p : Prog} (hp : ReadProg p)
    {lineNo st v w : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_level_pair.body (Result.val w)) :
    ∃ va vb a b : Val, DenotesArray v [va, vb] ∧ w = Val.con "MkPair" [a, b] ∧
      DenotesRef dst.levels va a ∧ DenotesRef dst.levels vb b := by
  rcases eval_matchE_inv h with ⟨varr, hvarr, hm1⟩
  rcases eval_global_inv hvarr with ⟨avs, ad, havs, halook, _, habody⟩
  rw [hp.l_rd_array] at halook; injection halook with had; subst had
  rcases evalList_2_inv havs with ⟨an, av, rfl, han, hav⟩
  cases eval_var_eq han rfl; cases eval_var_eq hav rfl
  have harr := eval_rd_array_val_inv hp habody
  cases hm1 with
  | conMiss _ _ _ _ _ _ _ _ hm1_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm1_def))
  | conHit _ _ _ _ _ _ args1 _ heq1 hlen1 hb1 =>
    rcases vargs_2_of_len2 hlen1 with ⟨va, vrest, rfl⟩; subst heq1
    rcases eval_matchE_inv hb1 with ⟨vr, hvr, hm2⟩; cases eval_var_eq hvr rfl
    cases hm2 with
    | conMiss _ _ _ _ _ _ _ _ hm2_def =>
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm2_def))
    | conHit _ _ _ _ _ _ args2 _ heq2 hlen2 hb2 =>
      rcases vargs_2_of_len2 hlen2 with ⟨vb, vmore, rfl⟩; subst heq2
      rcases eval_matchE_inv hb2 with ⟨vm, hvm, hm3⟩; cases eval_var_eq hvm rfl
      cases hm3 with
      | conMiss _ _ _ _ _ _ _ _ hm3_def =>
        exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm3_def))
      | conHit _ _ _ _ _ _ args3 _ heq3 hlen3 hb3 =>
        rw [vargs_nil_of_len0 hlen3] at heq3; subst heq3
        rcases eval_con_inv hb3 with ⟨pvs, hpvs, hpeq⟩
        rcases evalList_2_inv hpvs with ⟨la, lb, rfl, hla, hlb⟩
        rcases eval_global_inv hla with ⟨a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
        rw [hp.l_rd_level_ref] at ha1look; injection ha1look with ha1d'; subst ha1d'
        rcases evalList_3_inv ha1vs with ⟨gn1, gst1, ga1, rfl, hgn1, hgst1, hga1⟩
        cases eval_var_eq hgn1 rfl; cases eval_var_eq hgst1 rfl; cases eval_var_eq hga1 rfl
        rcases eval_global_inv hlb with ⟨b1vs, b1d, hb1vs, hb1look, _, hb1body⟩
        rw [hp.l_rd_level_ref] at hb1look; injection hb1look with hb1d'; subst hb1d'
        rcases evalList_3_inv hb1vs with ⟨gn2, gst2, gb1, rfl, hgn2, hgst2, hgb1⟩
        cases eval_var_eq hgn2 rfl; cases eval_var_eq hgst2 rfl; cases eval_var_eq hgb1 rfl
        injection hpeq with hw
        exact ⟨va, vb, la, lb, harr, hw, eval_rd_level_ref_den hp hst href ha1body,
          eval_rd_level_ref_den hp hst href hb1body⟩

private theorem eval_rd_level_record_den {p : Prog} (hp : ReadProg p)
    {lineNo st idx kind payload st' : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("index", idx), ("kind", kind), ("payload", payload)]
      fn_rd_level_record.body (Result.val st')) :
    ∃ i : Nat, ∃ x : Val,
      idx = Val.con "JInt" [Val.int i] ∧
      dst.levels i = none ∧
      ((kind = encodeStr "succ" ∧ ∃ a, DenotesRef dst.levels payload a ∧ x = Val.con "Succ" [a]) ∨
       (kind = encodeStr "max" ∧ ∃ va vb a b, DenotesArray payload [va, vb] ∧
          DenotesRef dst.levels va a ∧ DenotesRef dst.levels vb b ∧ x = Val.con "Max" [a, b]) ∨
       (kind = encodeStr "imax" ∧ ∃ va vb a b, DenotesArray payload [va, vb] ∧
          DenotesRef dst.levels va a ∧ DenotesRef dst.levels vb b ∧ x = Val.con "IMax" [a, b]) ∨
       (kind = encodeStr "param" ∧ ∃ n, DenotesRef dst.names payload n ∧ x = Val.con "Param" [n])) ∧
      StateRefines hp st' { dst with levels := tableUpdate dst.levels i x } := by
  rcases eval_letE_inv h with ⟨vx, hvx, hbody⟩
  have hwf_and_den : WFLevel vx ∧
      ((kind = encodeStr "succ" ∧ ∃ a, DenotesRef dst.levels payload a ∧ vx = Val.con "Succ" [a]) ∨
       (kind = encodeStr "max" ∧ ∃ va vb a b, DenotesArray payload [va, vb] ∧
          DenotesRef dst.levels va a ∧ DenotesRef dst.levels vb b ∧ vx = Val.con "Max" [a, b]) ∨
       (kind = encodeStr "imax" ∧ ∃ va vb a b, DenotesArray payload [va, vb] ∧
          DenotesRef dst.levels va a ∧ DenotesRef dst.levels vb b ∧ vx = Val.con "IMax" [a, b]) ∨
       (kind = encodeStr "param" ∧ ∃ n, DenotesRef dst.names payload n ∧ vx = Val.con "Param" [n])) := by
    rcases eval_matchE_inv hvx with ⟨v1, hv1, hm1⟩
    cases hm1 with
    | conHit _ _ _ _ _ _ targs _ hteq htlen hb1 =>
      rw [vargs_nil_of_len0 htlen] at hteq; subst hteq
      have hkind := eval_equal_var_str_true_inv "succ" rfl hv1
      rcases eval_con_inv hb1 with ⟨svs, hsvs, hseq⟩
      rcases evalList_1_inv hsvs with ⟨vl, rfl, hvl⟩
      rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [hp.l_rd_level_ref] at hllook; injection hllook with hld; subst hld
      rcases evalList_3_inv hlvs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
      cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
      injection hseq with hvx_eq; subst hvx_eq
      exact ⟨WFLevel.succ vl (eval_rd_level_ref_inv hp lineNo st payload vl hst hlbody),
        Or.inl ⟨hkind, vl, eval_rd_level_ref_den hp hst href hlbody, rfl⟩⟩
    | conMiss _ _ _ _ _ _ _ _ hm1' =>
      cases hm1' with
      | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
      | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
        rcases eval_matchE_inv hb1f with ⟨v2, hv2, hm2⟩
        cases hm2 with
        | conHit _ _ _ _ _ _ targs _ hteq htlen hb2 =>
          rw [vargs_nil_of_len0 htlen] at hteq; subst hteq
          have hkind := eval_equal_var_str_true_inv "max" rfl hv2
          rcases eval_matchE_inv hb2 with ⟨vp, hvp, hmp⟩
          rcases eval_global_inv hvp with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
          rw [hp.l_rd_level_pair] at hplook; injection hplook with hpd; subst hpd
          rcases evalList_3_inv hpvs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
          cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
          rcases eval_rd_level_pair_inv hp lineNo st payload vp hst hpbody with ⟨a, b, rfl, ha, hb⟩
          rcases eval_rd_level_pair_den hp hst href hpbody with ⟨va, vb, a', b', harr, hpeq, hda, hdb⟩
          injection hpeq with _ hpa; injection hpa with ha' hpb; injection hpb with hb' _; subst ha'; subst hb'
          have hbm := matchClause_con_hit (vargs := [a, b]) rfl hmp
          rcases eval_con_inv hbm with ⟨mvs, hmvs, hmeq⟩
          rcases evalList_2_inv hmvs with ⟨ma, mb, rfl, hma, hmb⟩
          cases eval_var_eq hma rfl; cases eval_var_eq hmb rfl
          injection hmeq with hvx_eq; subst hvx_eq
          exact ⟨WFLevel.max a b ha hb, Or.inr (Or.inl ⟨hkind, va, vb, a, b, harr, hda, hdb, rfl⟩)⟩
        | conMiss _ _ _ _ _ _ _ _ hm2' =>
          cases hm2' with
          | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
          | conHit _ _ _ _ _ _ _ _ _ _ hb2f =>
            rcases eval_matchE_inv hb2f with ⟨v3, hv3, hm3⟩
            cases hm3 with
            | conHit _ _ _ _ _ _ targs _ hteq htlen hb3 =>
              rw [vargs_nil_of_len0 htlen] at hteq; subst hteq
              have hkind := eval_equal_var_str_true_inv "imax" rfl hv3
              rcases eval_matchE_inv hb3 with ⟨vp, hvp, hmp⟩
              rcases eval_global_inv hvp with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
              rw [hp.l_rd_level_pair] at hplook; injection hplook with hpd; subst hpd
              rcases evalList_3_inv hpvs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
              cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
              rcases eval_rd_level_pair_inv hp lineNo st payload vp hst hpbody with ⟨a, b, rfl, ha, hb⟩
              rcases eval_rd_level_pair_den hp hst href hpbody with ⟨va, vb, a', b', harr, hpeq, hda, hdb⟩
              injection hpeq with _ hpa; injection hpa with ha' hpb; injection hpb with hb' _; subst ha'; subst hb'
              have hbm := matchClause_con_hit (vargs := [a, b]) rfl hmp
              rcases eval_con_inv hbm with ⟨mvs, hmvs, hmeq⟩
              rcases evalList_2_inv hmvs with ⟨ma, mb, rfl, hma, hmb⟩
              cases eval_var_eq hma rfl; cases eval_var_eq hmb rfl
              injection hmeq with hvx_eq; subst hvx_eq
              exact ⟨WFLevel.imax a b ha hb, Or.inr (Or.inr (Or.inl ⟨hkind, va, vb, a, b, harr, hda, hdb, rfl⟩))⟩
            | conMiss _ _ _ _ _ _ _ _ hm3' =>
              cases hm3' with
              | conMiss _ _ _ _ _ _ _ _ hm3'' => exact absurd hm3'' matchClause_nil_false
              | conHit _ _ _ _ _ _ _ _ _ _ hb3f =>
                rcases eval_matchE_inv hb3f with ⟨v4, hv4, hm4⟩
                cases hm4 with
                | conHit _ _ _ _ _ _ targs _ hteq htlen hb4 =>
                  rw [vargs_nil_of_len0 htlen] at hteq; subst hteq
                  have hkind := eval_equal_var_str_true_inv "param" rfl hv4
                  rcases eval_con_inv hb4 with ⟨pvs, hpvs, hpeq⟩
                  rcases evalList_1_inv hpvs with ⟨vn, rfl, hvn⟩
                  rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
                  rw [hp.l_rd_name_ref] at hnlook; injection hnlook with hnd; subst hnd
                  rcases evalList_3_inv hnvs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
                  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
                  injection hpeq with hvx_eq; subst hvx_eq
                  exact ⟨WFLevel.param vn (eval_rd_name_ref_inv hp lineNo st payload vn hst hnbody),
                    Or.inr (Or.inr (Or.inr ⟨hkind, vn, eval_rd_name_ref_den hp hst href hnbody, rfl⟩))⟩
                | conMiss _ _ _ _ _ _ _ _ hm4' =>
                  cases hm4' with
                  | conMiss _ _ _ _ _ _ _ _ hm4'' => exact absurd hm4'' matchClause_nil_false
                  | conHit _ _ _ _ _ _ _ _ _ _ hb4f =>
                    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hb4f)
  rcases hwf_and_den with ⟨hwf_x, hden_x⟩
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, _, hns, hls, hes, _, _, _⟩
  rcases href with ⟨fmt', ns', ls', es', items', heq, hns_r, hls_r, hes_r, hit_r⟩
  injection heq with _ ha; injection ha with h0 hr0; injection hr0 with h1 hr1; injection hr1 with h2 hr2; injection hr2 with h3 hr3
  injection hr3 with h4 _; subst h0; subst h1; subst h2; subst h3; have h4' := encodeList_injective h4; subst h4'
  rcases eval_matchE_inv hbody with ⟨vst, hvst, hmst⟩; cases eval_var_eq hvst rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hmst
  rcases eval_con_inv hb with ⟨svs, hsvs, hseq⟩
  rcases evalList_5_inv hsvs with ⟨fmt'', ns'', ls'', es'', items'', rfl, hfmt', hns', hls', hes', hitems'⟩
  cases eval_var_eq hfmt' rfl; cases eval_var_eq hns' rfl; cases eval_var_eq hes' rfl; cases eval_var_eq hitems' rfl
  rcases eval_global_inv hls' with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_rd_define] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_4_inv hdvs with ⟨dn, dt, didx, dx, rfl, hdn, hdt, hdidx, hdx⟩
  cases eval_var_eq hdn rfl; cases eval_var_eq hdt rfl; cases eval_var_eq hdidx rfl; cases eval_var_eq hdx rfl
  rcases eval_rd_define_inv hp lineNo ls idx vx ls'' hls hwf_x hdbody with ⟨i, rfl, hi_ge, hfresh, _, hmap_i, hother⟩
  injection hseq with hst'_eq
  have hi_eq : (i.toNat : Int) = i := Int.toNat_of_nonneg hi_ge
  refine ⟨i.toNat, vx, by rw [hi_eq], ?_, hden_x, fmt, ns, ls'', es, items, hst'_eq, hns_r, ?_, hes_r, hit_r⟩
  · rw [← hls_r i.toNat, hi_eq]; exact hfresh
  · intro j
    by_cases hji : j = i.toNat
    · subst hji; simp only [tableUpdate, ite_true, hi_eq]; exact hmap_i
    · have hji' : (j : Int) ≠ i := fun h => hji (by omega)
      simp only [tableUpdate, hji, ite_false]; rw [hother j hji', hls_r j]

private theorem eval_rd_binder_den {p : Prog} (hp : ReadProg p)
    {lineNo st v w : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_binder.body (Result.val w)) :
    ∃ kvs vname vty vbody vbi name ty body,
      JsonObjExact v ["name", "type", "body", "binderInfo"] kvs ∧
      FieldVal kvs "name" vname ∧ DenotesRef dst.names vname name ∧
      FieldVal kvs "binderInfo" vbi ∧ DenotesBinderInfo vbi ∧
      FieldVal kvs "type" vty ∧ DenotesRef dst.exprs vty ty ∧
      FieldVal kvs "body" vbody ∧ DenotesRef dst.exprs vbody body ∧
      w = Val.con "MkPair" [ty, body] := by
  rcases eval_letE_inv h with ⟨vf, hvf, h2⟩
  rcases eval_rd_object_str_inv hp (keys := ["name", "type", "body", "binderInfo"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
  rcases eval_letE_inv h2 with ⟨vnm, hvnm, h3⟩
  rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href hvnm with ⟨vname, hfn, hdn⟩
  rcases eval_letE_inv h3 with ⟨vinfo, hvinfo, h4⟩
  rcases eval_global_inv hvinfo with ⟨bvs, bd, hbvs, hblook, _, hbbody⟩
  rw [hp.l_rd_binder_info] at hblook; injection hblook with hbd; subst hbd
  rcases evalList_2_inv hbvs with ⟨bn, bv, rfl, hbn, hbv⟩
  cases eval_var_eq hbn rfl
  have hfbi := eval_rd_get_str_inv hp (k := "binderInfo") rfl hbv
  have hdbi := eval_rd_binder_info_den hp hbbody
  rcases eval_con_inv h4 with ⟨pvs, hpvs, hpeq⟩
  rcases evalList_2_inv hpvs with ⟨vd, vb, rfl, hvd, hvb⟩
  rcases eval_field_expr_ref_den hp "type" rfl rfl rfl hst href hvd with ⟨vty, hfty, hdty⟩
  rcases eval_field_expr_ref_den hp "body" rfl rfl rfl hst href hvb with ⟨vbody, hfb, hdb⟩
  injection hpeq with hw
  exact ⟨kvs, vname, vty, vbody, bv, vnm, vd, vb, hobj, hfn, hdn, hfbi, hdbi, hfty, hdty, hfb, hdb, hw⟩

private theorem eval_rd_expr_den {p : Prog} (hp : ReadProg p)
    {lineNo st kind v w : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("kind", kind), ("v", v)] fn_rd_expr.body (Result.val w)) :
    ∃ kstr : String, kind = encodeStr kstr ∧ DenotesExprPayload dst.names dst.levels dst.exprs kstr v w := by
  -- 1. const
  rcases eval_matchE_inv h with ⟨_, hv1, hm1⟩
  cases hm1 with
  | conHit _ _ _ _ _ _ ta _ hte htl hb =>
    rw [vargs_nil_of_len0 htl] at hte; subst hte
    have hk := eval_equal_var_str_true_inv "const" rfl hv1
    rcases eval_letE_inv hb with ⟨vf, hvf, hcon⟩
    rcases eval_rd_object_str_inv hp (keys := ["name", "us"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
    rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨cn, cl, rfl, hcn, hcl⟩
    rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href hcn with ⟨vname, hfn, hdn⟩
    rcases eval_global_inv hcl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_rd_level_refs] at hllook; injection hllook with hld; subst hld
    rcases evalList_3_inv hlvs with ⟨gn2, gst2, gv2, rfl, hgn2, hgst2, hgv2⟩
    cases eval_var_eq hgn2 rfl; cases eval_var_eq hgst2 rfl
    rcases eval_global_inv hgv2 with ⟨avs, ad, havs, halook, _, habody⟩
    rw [hp.l_rd_array] at halook; injection halook with had; subst had
    rcases evalList_2_inv havs with ⟨an, av, rfl, han, hav⟩
    cases eval_var_eq han rfl
    have hfus := eval_rd_get_str_inv hp (k := "us") rfl hav
    have harr := eval_rd_array_val_inv hp habody
    rcases eval_rd_level_refs_den hp hst href gv2 cl hlbody with ⟨vls, ls, rfl, rfl, hdls⟩
    injection hceq with hw
    exact ⟨"const", hk, Or.inl ⟨rfl, kvs, vname, av, cn, ls, hobj, hfn, hdn, hfus, ⟨vls, harr, hdls⟩, hw⟩⟩
  | conMiss _ _ _ _ _ _ _ _ hm1' =>
    cases hm1' with
    | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
    | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
      -- 2. app
      rcases eval_matchE_inv hb1f with ⟨_, hv2, hm2⟩
      cases hm2 with
      | conHit _ _ _ _ _ _ ta _ hte htl hb =>
        rw [vargs_nil_of_len0 htl] at hte; subst hte
        have hk := eval_equal_var_str_true_inv "app" rfl hv2
        rcases eval_letE_inv hb with ⟨vf, hvf, hcon⟩
        rcases eval_rd_object_str_inv hp (keys := ["fn", "arg"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
        rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨cf, ca, rfl, hcf, hca⟩
        rcases eval_field_expr_ref_den hp "fn" rfl rfl rfl hst href hcf with ⟨vfn, hffn, hdfn⟩
        rcases eval_field_expr_ref_den hp "arg" rfl rfl rfl hst href hca with ⟨varg, hfarg, hdarg⟩
        injection hceq with hw
        exact ⟨"app", hk, Or.inr (Or.inl ⟨rfl, kvs, vfn, varg, cf, ca, hobj, hffn, hdfn, hfarg, hdarg, hw⟩)⟩
      | conMiss _ _ _ _ _ _ _ _ hm2' =>
        cases hm2' with
        | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
        | conHit _ _ _ _ _ _ _ _ _ _ hb2f =>
          -- 3. bvar
          rcases eval_matchE_inv hb2f with ⟨_, hv3, hm3⟩
          cases hm3 with
          | conHit _ _ _ _ _ _ ta _ hte htl hb =>
            rw [vargs_nil_of_len0 htl] at hte; subst hte
            have hk := eval_equal_var_str_true_inv "bvar" rfl hv3
            rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
            rcases evalList_1_inv hcvs with ⟨vi, rfl, hvi⟩
            rcases eval_global_inv hvi with ⟨ivs, id, hivs, hilook, _, hibody⟩
            rw [hp.l_rd_nat] at hilook; injection hilook with hid; subst hid
            rcases evalList_2_inv hivs with ⟨gn, gv, rfl, hgn, hgv⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgv rfl
            rcases eval_rd_nat_den hp hibody with ⟨i, hnat, rfl⟩
            injection hceq with hw
            exact ⟨"bvar", hk, Or.inr (Or.inr (Or.inl ⟨rfl, i, hnat, hw⟩))⟩
          | conMiss _ _ _ _ _ _ _ _ hm3' =>
            cases hm3' with
            | conMiss _ _ _ _ _ _ _ _ hm3'' => exact absurd hm3'' matchClause_nil_false
            | conHit _ _ _ _ _ _ _ _ _ _ hb3f =>
              -- 4. sort
              rcases eval_matchE_inv hb3f with ⟨_, hv4, hm4⟩
              cases hm4 with
              | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                rw [vargs_nil_of_len0 htl] at hte; subst hte
                have hk := eval_equal_var_str_true_inv "sort" rfl hv4
                rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
                rcases evalList_1_inv hcvs with ⟨vl, rfl, hvl⟩
                rcases eval_global_inv hvl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
                rw [hp.l_rd_level_ref] at hllook; injection hllook with hld; subst hld
                rcases evalList_3_inv hlvs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
                cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
                injection hceq with hw
                exact ⟨"sort", hk, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, vl, eval_rd_level_ref_den hp hst href hlbody, hw⟩)))⟩
              | conMiss _ _ _ _ _ _ _ _ hm4' =>
                cases hm4' with
                | conMiss _ _ _ _ _ _ _ _ hm4'' => exact absurd hm4'' matchClause_nil_false
                | conHit _ _ _ _ _ _ _ _ _ _ hb4f =>
                  -- 5. lam
                  rcases eval_matchE_inv hb4f with ⟨_, hv5, hm5⟩
                  cases hm5 with
                  | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                    rw [vargs_nil_of_len0 htl] at hte; subst hte
                    have hk := eval_equal_var_str_true_inv "lam" rfl hv5
                    rcases eval_matchE_inv hb with ⟨vp, hvp, hmp⟩
                    rcases eval_global_inv hvp with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
                    rw [hp.l_rd_binder] at hplook; injection hplook with hpd; subst hpd
                    rcases evalList_3_inv hpvs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
                    cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
                    rcases eval_rd_binder_den hp hst href hpbody with
                      ⟨kvs, vname, vty, vbody, vbi, name, ty, body, hobj, hfn, hdn, hfbi, hdbi, hfty, hdty, hfb, hdb, rfl⟩
                    have hbm := matchClause_con_hit (vargs := [ty, body]) rfl hmp
                    rcases eval_con_inv hbm with ⟨mvs, hmvs, hmeq⟩
                    rcases evalList_2_inv hmvs with ⟨md, mb, rfl, hmd, hmb⟩
                    cases eval_var_eq hmd rfl; cases eval_var_eq hmb rfl
                    injection hmeq with hw
                    exact ⟨"lam", hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨rfl, kvs, vname, vty, vbody, vbi, name, ty, body, hobj, hfn, hdn, hfbi, hdbi, hfty, hdty, hfb, hdb, hw⟩))))⟩
                  | conMiss _ _ _ _ _ _ _ _ hm5' =>
                    cases hm5' with
                    | conMiss _ _ _ _ _ _ _ _ hm5'' => exact absurd hm5'' matchClause_nil_false
                    | conHit _ _ _ _ _ _ _ _ _ _ hb5f =>
                      -- 6. forallE
                      rcases eval_matchE_inv hb5f with ⟨_, hv6, hm6⟩
                      cases hm6 with
                      | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                        rw [vargs_nil_of_len0 htl] at hte; subst hte
                        have hk := eval_equal_var_str_true_inv "forallE" rfl hv6
                        rcases eval_matchE_inv hb with ⟨vp, hvp, hmp⟩
                        rcases eval_global_inv hvp with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
                        rw [hp.l_rd_binder] at hplook; injection hplook with hpd; subst hpd
                        rcases evalList_3_inv hpvs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
                        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
                        rcases eval_rd_binder_den hp hst href hpbody with
                          ⟨kvs, vname, vty, vbody, vbi, name, ty, body, hobj, hfn, hdn, hfbi, hdbi, hfty, hdty, hfb, hdb, rfl⟩
                        have hbm := matchClause_con_hit (vargs := [ty, body]) rfl hmp
                        rcases eval_con_inv hbm with ⟨mvs, hmvs, hmeq⟩
                        rcases evalList_2_inv hmvs with ⟨md, mb, rfl, hmd, hmb⟩
                        cases eval_var_eq hmd rfl; cases eval_var_eq hmb rfl
                        injection hmeq with hw
                        exact ⟨"forallE", hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                          ⟨rfl, kvs, vname, vty, vbody, vbi, name, ty, body, hobj, hfn, hdn, hfbi, hdbi, hfty, hdty, hfb, hdb, hw⟩)))))⟩
                      | conMiss _ _ _ _ _ _ _ _ hm6' =>
                        cases hm6' with
                        | conMiss _ _ _ _ _ _ _ _ hm6'' => exact absurd hm6'' matchClause_nil_false
                        | conHit _ _ _ _ _ _ _ _ _ _ hb6f =>
                          -- 7. letE
                          rcases eval_matchE_inv hb6f with ⟨_, hv7, hm7⟩
                          cases hm7 with
                          | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                            rw [vargs_nil_of_len0 htl] at hte; subst hte
                            have hk := eval_equal_var_str_true_inv "letE" rfl hv7
                            rcases eval_letE_inv hb with ⟨vf, hvf, hl2⟩
                            rcases eval_rd_object_str_inv hp (keys := ["name", "type", "value", "body", "nondep"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
                            rcases eval_letE_inv hl2 with ⟨vnm, hvnm, hl3⟩
                            rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href hvnm with ⟨vname, hfn, hdn⟩
                            rcases eval_letE_inv hl3 with ⟨vnd_val, hvnd, hcon⟩
                            rcases eval_field_bool_den hp "nondep" rfl rfl hvnd with ⟨vnd, hfnd, hdnd⟩
                            rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
                            rcases evalList_3_inv hcvs with ⟨ct, cv, cb, rfl, hct, hcv, hcb⟩
                            rcases eval_field_expr_ref_den hp "type" rfl rfl rfl hst href hct with ⟨vty, hfty, hdty⟩
                            rcases eval_field_expr_ref_den hp "value" rfl rfl rfl hst href hcv with ⟨vval, hfval, hdval⟩
                            rcases eval_field_expr_ref_den hp "body" rfl rfl rfl hst href hcb with ⟨vbody, hfb, hdb⟩
                            injection hceq with hw
                            exact ⟨"letE", hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                              ⟨rfl, kvs, vname, vty, vval, vbody, vnd, vnm, ct, cv, cb, vnd_val,
                                hobj, hfn, hdn, hfnd, hdnd, hfty, hdty, hfval, hdval, hfb, hdb, hw⟩))))))⟩
                          | conMiss _ _ _ _ _ _ _ _ hm7' =>
                            cases hm7' with
                            | conMiss _ _ _ _ _ _ _ _ hm7'' => exact absurd hm7'' matchClause_nil_false
                            | conHit _ _ _ _ _ _ _ _ _ _ hb7f =>
                              -- 8. proj
                              rcases eval_matchE_inv hb7f with ⟨_, hv8, hm8⟩
                              cases hm8 with
                              | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                                rw [vargs_nil_of_len0 htl] at hte; subst hte
                                have hk := eval_equal_var_str_true_inv "proj" rfl hv8
                                rcases eval_letE_inv hb with ⟨vf, hvf, hcon⟩
                                rcases eval_rd_object_str_inv hp (keys := ["typeName", "idx", "struct"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
                                rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
                                rcases evalList_3_inv hcvs with ⟨ctn, cidx, cst, rfl, hctn, hcidx, hcst⟩
                                rcases eval_field_name_ref_den hp "typeName" rfl rfl rfl hst href hctn with ⟨vtn, hftn, hdtn⟩
                                rcases eval_field_nat_den hp "idx" rfl rfl hcidx with ⟨vidx, i, hfidx, hdidx, rfl⟩
                                rcases eval_field_expr_ref_den hp "struct" rfl rfl rfl hst href hcst with ⟨vst, hfst, hdst⟩
                                injection hceq with hw
                                exact ⟨"proj", hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                                  ⟨rfl, kvs, vtn, vidx, vst, ctn, cst, i, hobj, hftn, hdtn, hfidx, hdidx, hfst, hdst, hw⟩)))))))⟩
                              | conMiss _ _ _ _ _ _ _ _ hm8' =>
                                cases hm8' with
                                | conMiss _ _ _ _ _ _ _ _ hm8'' => exact absurd hm8'' matchClause_nil_false
                                | conHit _ _ _ _ _ _ _ _ _ _ hb8f =>
                                  -- 9. natVal
                                  rcases eval_matchE_inv hb8f with ⟨_, hv9, hm9⟩
                                  cases hm9 with
                                  | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                                    rw [vargs_nil_of_len0 htl] at hte; subst hte
                                    have hk := eval_equal_var_str_true_inv "natVal" rfl hv9
                                    rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
                                    rcases evalList_1_inv hcvs with ⟨vn, rfl, hvn⟩
                                    rcases eval_global_inv hvn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
                                    rw [hp.l_rd_nat_string] at hnlook; injection hnlook with hnd; subst hnd
                                    rcases evalList_2_inv hnvs with ⟨gn, gv, rfl, hgn, hgv⟩
                                    cases eval_var_eq hgn rfl; cases eval_var_eq hgv rfl
                                    rcases eval_rd_nat_string_den hp hnbody with ⟨num, hdnum, rfl⟩
                                    injection hceq with hw
                                    exact ⟨"natVal", hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                                      ⟨rfl, num, hdnum, hw⟩))))))))⟩
                                  | conMiss _ _ _ _ _ _ _ _ hm9' =>
                                    cases hm9' with
                                    | conMiss _ _ _ _ _ _ _ _ hm9'' => exact absurd hm9'' matchClause_nil_false
                                    | conHit _ _ _ _ _ _ _ _ _ _ hb9f =>
                                      -- 10. strVal
                                      rcases eval_matchE_inv hb9f with ⟨_, hv10, hm10⟩
                                      cases hm10 with
                                      | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                                        rw [vargs_nil_of_len0 htl] at hte; subst hte
                                        have hk := eval_equal_var_str_true_inv "strVal" rfl hv10
                                        rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
                                        rcases evalList_1_inv hcvs with ⟨vs, rfl, hvs⟩
                                        rcases eval_global_inv hvs with ⟨svs, sd, hsvs, hslook, _, hsbody⟩
                                        rw [hp.l_rd_string] at hslook; injection hslook with hsd; subst hsd
                                        rcases evalList_2_inv hsvs with ⟨gn, gv, rfl, hgn, hgv⟩
                                        cases eval_var_eq hgn rfl; cases eval_var_eq hgv rfl
                                        have hdstr := eval_rd_string_den hp hsbody
                                        injection hceq with hw
                                        exact ⟨"strVal", hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                                          ⟨rfl, vs, hdstr, hw⟩)))))))))⟩
                                      | conMiss _ _ _ _ _ _ _ _ hm10' =>
                                        cases hm10' with
                                        | conMiss _ _ _ _ _ _ _ _ hm10'' => exact absurd hm10'' matchClause_nil_false
                                        | conHit _ _ _ _ _ _ _ _ _ _ hb10f =>
                                          -- 11. byteArrayVal (format 3.2.0)
                                          rcases eval_matchE_inv hb10f with ⟨_, hv11, hm11⟩
                                          cases hm11 with
                                          | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                                            rw [vargs_nil_of_len0 htl] at hte; subst hte
                                            rcases eval_and_true_inv hv11 with ⟨hkeq, _⟩
                                            have hk := eval_equal_var_str_true_inv "byteArrayVal" rfl hkeq
                                            rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
                                            rcases evalList_1_inv hcvs with ⟨vbs, rfl, hvbs⟩
                                            rcases eval_global_inv hvbs with ⟨bvs, bd, hbvs, hblook, _, _⟩
                                            rw [hp.l_rd_hex_bytes] at hblook; injection hblook with hbd; subst hbd
                                            rcases evalList_2_inv hbvs with ⟨_, vs, rfl, _, hvs⟩
                                            rcases eval_global_inv hvs with ⟨svs, sd, hsvs, hslook, _, hsbody⟩
                                            rw [hp.l_rd_string] at hslook; injection hslook with hsd; subst hsd
                                            rcases evalList_2_inv hsvs with ⟨gn, gv, rfl, hgn, hgv⟩
                                            cases eval_var_eq hgn rfl; cases eval_var_eq hgv rfl
                                            have hdstr := eval_rd_string_den hp hsbody
                                            injection hceq with hw
                                            exact ⟨"byteArrayVal", hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                                              ⟨rfl, vs, vbs, hdstr, hw⟩))))))))))⟩
                                          | conMiss _ _ _ _ _ _ _ _ hm11' =>
                                            cases hm11' with
                                            | conMiss _ _ _ _ _ _ _ _ hm11'' => exact absurd hm11'' matchClause_nil_false
                                            | conHit _ _ _ _ _ _ _ _ _ _ hb11f =>
                                              -- 12. mdata
                                              rcases eval_matchE_inv hb11f with ⟨_, hv12, hm12⟩
                                              cases hm12 with
                                              | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                                                rw [vargs_nil_of_len0 htl] at hte; subst hte
                                                have hk := eval_equal_var_str_true_inv "mdata" rfl hv12
                                                rcases eval_letE_inv hb with ⟨vf, hvf, hmd⟩
                                                rcases eval_rd_object_str_inv hp (keys := ["expr", "data"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
                                                rcases eval_matchE_inv hmd with ⟨vdata, hvdata, hmdata⟩
                                                have hfd := eval_rd_get_str_inv hp (k := "data") rfl hvdata
                                                cases hmdata with
                                                | conMiss _ _ _ _ _ _ _ _ hm_def =>
                                                  exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
                                                | conHit _ _ _ _ _ _ dargs _ hdeq hdlen hbd =>
                                                  rcases vargs_1_of_len1 hdlen with ⟨dfields, rfl⟩; subst hdeq
                                                  rcases eval_field_expr_ref_den hp "expr" rfl rfl rfl hst href hbd with ⟨vexpr, hfe, hde⟩
                                                  exact ⟨"mdata", hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                                                    ⟨rfl, kvs, vexpr, Val.con "JObj" [dfields], dfields, hobj, hfd, rfl, hfe, hde⟩))))))))))⟩
                                              | conMiss _ _ _ _ _ _ _ _ hm12' =>
                                                cases hm12' with
                                                | conMiss _ _ _ _ _ _ _ _ hm12'' => exact absurd hm12'' matchClause_nil_false
                                                | conHit _ _ _ _ _ _ _ _ _ _ hb12f =>
                                                  exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hb12f)

private theorem eval_rd_expr_record_den {p : Prog} (hp : ReadProg p)
    {lineNo st idx kind payload st' : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("index", idx), ("kind", kind), ("payload", payload)]
      fn_rd_expr_record.body (Result.val st')) :
    ∃ i : Nat, ∃ kstr : String, ∃ x : Val,
      idx = Val.con "JInt" [Val.int i] ∧
      kind = encodeStr kstr ∧
      dst.exprs i = none ∧
      DenotesExprPayload dst.names dst.levels dst.exprs kstr payload x ∧
      StateRefines hp st' { dst with exprs := tableUpdate dst.exprs i x } := by
  rcases eval_letE_inv h with ⟨vx, hvx, hbody⟩
  rcases eval_global_inv hvx with ⟨evs, ed, hevs, helook, _, hebody⟩
  rw [hp.l_rd_expr] at helook; injection helook with hed; subst hed
  rcases evalList_4_inv hevs with ⟨e1, e2, e3, e4, rfl, he1, he2, he3, he4⟩
  cases eval_var_eq he1 rfl; cases eval_var_eq he2 rfl
  cases eval_var_eq he3 rfl; cases eval_var_eq he4 rfl
  have hwf_x := eval_rd_expr_inv hp lineNo st kind payload vx hst hebody
  rcases eval_rd_expr_den hp hst href hebody with ⟨kstr, hkind, hden_x⟩
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, _, hns, hls, hes, _, _, _⟩
  rcases href with ⟨fmt', ns', ls', es', items', heq, hns_r, hls_r, hes_r, hit_r⟩
  injection heq with _ ha; injection ha with h0 hr0; injection hr0 with h1 hr1; injection hr1 with h2 hr2; injection hr2 with h3 hr3
  injection hr3 with h4 _; subst h0; subst h1; subst h2; subst h3; have h4' := encodeList_injective h4; subst h4'
  rcases eval_matchE_inv hbody with ⟨vst, hvst, hmst⟩; cases eval_var_eq hvst rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hmst
  rcases eval_con_inv hb with ⟨svs, hsvs, hseq⟩
  rcases evalList_5_inv hsvs with ⟨fmt'', ns'', ls'', es'', items'', rfl, hfmt', hns', hls', hes', hitems'⟩
  cases eval_var_eq hfmt' rfl; cases eval_var_eq hns' rfl; cases eval_var_eq hls' rfl; cases eval_var_eq hitems' rfl
  rcases eval_global_inv hes' with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_rd_define] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_4_inv hdvs with ⟨dn, dt, didx, dx, rfl, hdn, hdt, hdidx, hdx⟩
  cases eval_var_eq hdn rfl; cases eval_var_eq hdt rfl; cases eval_var_eq hdidx rfl; cases eval_var_eq hdx rfl
  rcases eval_rd_define_inv hp lineNo es idx vx es'' hes hwf_x hdbody with ⟨i, rfl, hi_ge, hfresh, _, hmap_i, hother⟩
  injection hseq with hst'_eq
  have hi_eq : (i.toNat : Int) = i := Int.toNat_of_nonneg hi_ge
  refine ⟨i.toNat, kstr, vx, by rw [hi_eq], hkind, ?_, hden_x, fmt, ns, ls, es'', items, hst'_eq, hns_r, hls_r, ?_, hit_r⟩
  · rw [← hes_r i.toNat, hi_eq]; exact hfresh
  · intro j
    by_cases hji : j = i.toNat
    · subst hji; simp only [tableUpdate, ite_true, hi_eq]; exact hmap_i
    · have hji' : (j : Int) ≠ i := fun h => hji (by omega)
      simp only [tableUpdate, hji, ite_false]; rw [hother j hji', hes_r j]

-- Inductive record denotational refinement (M-5, M-6)

private theorem eval_rd_rules_den {p : Prog} (hp : ReadProg p)
    {lineNo st : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_rules.body (Result.val w) →
    ∃ vxs rs : List Val, vs = encodeList vxs ∧ w = encodeList rs ∧
      Forall₂ (DenotesRuleRecord dst.names dst.exprs) vxs rs := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_rules.body (Result.val w) →
      ∃ vxs rs : List Val, vs = encodeList vxs ∧ w = encodeList rs ∧
        Forall₂ (DenotesRuleRecord dst.names dst.exprs) vxs rs from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩; cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], [], rfl, hw, Forall₂.nil⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_letE_inv hb with ⟨vf, hvf, hcon⟩
        rcases eval_rd_object_str_inv hp (keys := ["ctor", "nfields", "rhs"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
        rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        rcases eval_con_inv hc1 with ⟨rvs, hrvs, hreq⟩
        rcases evalList_3_inv hrvs with ⟨rc, rnf, rrhs, rfl, hrc, hrnf, hrrhs⟩
        rcases eval_field_name_ref_den hp "ctor" rfl rfl rfl hst href hrc with ⟨vc, hfc, hdc⟩
        rcases eval_field_nat_den hp "nfields" rfl rfl hrnf with ⟨vnf, nf, hfnf, hdnf, rfl⟩
        rcases eval_field_expr_ref_den hp "rhs" rfl rfl rfl hst href hrrhs with ⟨vrhs, hfrhs, hdrhs⟩
        injection hreq with hc1_eq; subst hc1_eq
        rcases eval_global_inv hc2 with ⟨r2vs, r2d, hr2vs, hr2look, _, hr2body⟩
        rw [hp.l_rd_rules] at hr2look; injection hr2look with hr2d'; subst hr2d'
        rcases evalList_3_inv hr2vs with ⟨gn4, gst4, gr4, rfl, hgn4, hgst4, hgr4⟩
        cases eval_var_eq hgn4 rfl; cases eval_var_eq hgst4 rfl; cases eval_var_eq hgr4 rfl
        have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
        rcases ih (sizeOf vrest) hlt vrest rfl c2 hr2body with ⟨vxs, rs, rfl, rfl, hrs⟩
        injection hceq with hw
        exact ⟨vv :: vxs, _ :: rs, rfl, hw,
          Forall₂.cons ⟨kvs, vc, vnf, vrhs, rc, rrhs, nf, hobj, hfc, hdc, hfnf, hdnf, hfrhs, hdrhs, rfl⟩ hrs⟩
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_type_records_den {p : Prog} (hp : ReadProg p)
    {lineNo st : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_type_records.body (Result.val w) →
    ∃ (vxs : List Val) (tps : List (Val × Val)),
      vs = encodeList vxs ∧
      w = encodeList (tps.map fun (c, u) => Val.con "MkPair" [c, u]) ∧
      Forall₂ (fun v pr => DenotesTypeRecord dst.names dst.exprs v pr.1 pr.2) vxs tps ∧
      (∀ pr ∈ tps, WFTypeClaim pr.1 ∧ IsBoolVal pr.2) := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_type_records.body (Result.val w) →
      ∃ (vxs : List Val) (tps : List (Val × Val)),
        vs = encodeList vxs ∧
        w = encodeList (tps.map fun (c, u) => Val.con "MkPair" [c, u]) ∧
        Forall₂ (fun v pr => DenotesTypeRecord dst.names dst.exprs v pr.1 pr.2) vxs tps ∧
        (∀ pr ∈ tps, WFTypeClaim pr.1 ∧ IsBoolVal pr.2) from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩; cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], [], rfl, hw, Forall₂.nil, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_matchE_inv hb with ⟨_, _, hmfmt⟩
        cases hmfmt with
        | conHit _ _ _ _ _ _ _ _ _ _ hbf32 =>
          rcases eval_letE_inv hbf32 with ⟨vf, hvf, hcon⟩
          rcases eval_rd_object_str_inv hp (keys := ["name", "levelParams", "type", "numParams", "numIndices",
            "all", "ctors", "numNested", "isRec", "isImpredicative", "isK",
            "hasProjections", "hasEta", "hasLargeElim", "isUnsafe"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
          rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
          rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
          rcases eval_con_inv hc1 with ⟨pvs, hpvs, hpeq⟩
          rcases evalList_2_inv hpvs with ⟨vtc, vuns, rfl, hvtc, hvuns⟩
          rcases eval_con_inv hvtc with ⟨tvs, htvs, hteq⟩
          rcases evalList_10_inv htvs with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, rfl,
            ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10⟩
          rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href ht1 with ⟨vname, hfn, hdn⟩
          rcases eval_field_names_den hp "levelParams" rfl rfl rfl hst href ht2 with ⟨vus, us, hfus, rfl, hdus⟩
          rcases eval_field_expr_ref_den hp "type" rfl rfl rfl hst href ht3 with ⟨vty, hfty, hdty⟩
          rcases eval_field_nat_den hp "numParams" rfl rfl ht4 with ⟨vnp, np, hfnp, hdnp, rfl⟩
          rcases eval_field_nat_den hp "numIndices" rfl rfl ht5 with ⟨vni, ni, hfni, hdni, rfl⟩
          rcases eval_field_names_den hp "all" rfl rfl rfl hst href ht6 with ⟨vall, all, hfall, rfl, hdall⟩
          rcases eval_field_names_den hp "ctors" rfl rfl rfl hst href ht7 with ⟨vctors, ctors, hfctors, rfl, hdctors⟩
          rcases eval_field_nat_den hp "numNested" rfl rfl ht8 with ⟨vnn, nn, hfnn, hdnn, rfl⟩
          rcases eval_field_bool_den hp "isRec" rfl rfl ht9 with ⟨vrec, hfrec, hdrec⟩
          rcases eval_con_inv ht10 with ⟨fvs, hfvs, hfeq⟩
          rcases evalList_5_inv hfvs with ⟨f1, f2, f3, f4, f5, rfl, hf1, hf2, hf3, hf4, hf5⟩
          rcases eval_field_bool_den hp "isImpredicative" rfl rfl hf1 with ⟨vimp, hfimp, hdimp⟩
          rcases eval_field_bool_den hp "isK" rfl rfl hf2 with ⟨vk, hfk, hdk⟩
          rcases eval_field_bool_den hp "hasProjections" rfl rfl hf3 with ⟨vproj, hfproj, hdproj⟩
          rcases eval_field_bool_den hp "hasEta" rfl rfl hf4 with ⟨veta, hfeta, hdeta⟩
          rcases eval_field_bool_den hp "hasLargeElim" rfl rfl hf5 with ⟨vlarge, hflarge, hdlarge⟩
          injection hfeq with ht10_eq; subst ht10_eq
          rcases eval_field_bool_den hp "isUnsafe" rfl rfl hvuns with ⟨vuns_j, hfuns, hduns⟩
          injection hteq with hvtc_eq; subst hvtc_eq
          injection hpeq with hc1_eq; subst hc1_eq
          rcases eval_global_inv hc2 with ⟨_, _, hrvs, hrl, _, hrb⟩
          rw [hp.l_rd_type_records] at hrl; injection hrl with hrd; subst hrd
          rcases evalList_3_inv hrvs with ⟨gn, gst, gr, rfl, hgn, hgst, hgr⟩
          cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgr rfl
          have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
          rcases ih (sizeOf vrest) hlt vrest rfl c2 hrb with ⟨vxs, tps, rfl, rfl, htps_den, htps_wf⟩
          injection hceq with hw
          have hwf_all := eval_rd_type_records_inv hp lineNo st hst _ w h
          rcases hwf_all with ⟨ts_wf, hw_wf, hts_wf⟩
          rw [hw] at hw_wf
          let tc := Val.con "TypeClaim" [t1, encodeList us, t3, Val.int np, Val.int ni,
            encodeList all, encodeList ctors, Val.int nn, t9, Val.con "IndFlags" [f1, f2, f3, f4, f5]]
          have hts_eq : ((tc, vuns) :: tps).map (fun (c, u) => Val.con "MkPair" [c, u]) = ts_wf :=
            encodeList_injective hw_wf
          have hhead_wf : WFTypeClaim tc ∧ IsBoolVal vuns := by
            have hmem := hts_wf (Val.con "MkPair" [tc, vuns]) (by rw [← hts_eq]; exact List.mem_cons_self ..)
            rcases hmem with ⟨c', u', hpeq', hc', hu'⟩
            injection hpeq' with _ ha; injection ha with h1 hr; injection hr with h2 _
            subst h1; subst h2; exact ⟨hc', hu'⟩
          refine ⟨vv :: vxs, (tc, vuns) :: tps, rfl, hw,
            Forall₂.cons (Or.inr ⟨kvs, vname, vus, vty, vnp, vni, vall, vctors, vnn, vrec,
              vimp, vk, vproj, veta, vlarge, vuns_j,
              t1, t3, t9, f1, f2, f3, f4, f5, us, all, ctors, np, ni, nn,
              hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfnp, hdnp, hfni, hdni, hfall, hdall,
              hfctors, hdctors, hfnn, hdnn, hfrec, hdrec, hfimp, hdimp, hfk, hdk,
              hfproj, hdproj, hfeta, hdeta, hflarge, hdlarge, hfuns, hduns, rfl⟩) htps_den,
            fun pr hpr => ?_⟩
          rcases List.mem_cons.mp hpr with rfl | hmem
          · exact hhead_wf
          · exact htps_wf pr hmem
        | conMiss _ _ _ _ _ _ _ _ hmfmt2 =>
          cases hmfmt2 with
          | conMiss _ _ _ _ _ _ _ _ hmfmt3 => exact absurd hmfmt3 matchClause_nil_false
          | conHit _ _ _ _ _ _ _ _ _ _ hbf31 =>
            rcases eval_letE_inv hbf31 with ⟨vf, hvf, hcon⟩
            rcases eval_rd_object_str_inv hp (keys := ["name", "levelParams", "type", "numParams", "numIndices",
              "all", "ctors", "numNested", "isRec", "isReflexive", "isUnsafe"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
            rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
            rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
            rcases eval_con_inv hc1 with ⟨pvs, hpvs, hpeq⟩
            rcases evalList_2_inv hpvs with ⟨vtc, vuns, rfl, hvtc, hvuns⟩
            rcases eval_con_inv hvtc with ⟨tvs, htvs, hteq⟩
            rcases evalList_10_inv htvs with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, rfl,
              ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10⟩
            rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href ht1 with ⟨vname, hfn, hdn⟩
            rcases eval_field_names_den hp "levelParams" rfl rfl rfl hst href ht2 with ⟨vus, us, hfus, rfl, hdus⟩
            rcases eval_field_expr_ref_den hp "type" rfl rfl rfl hst href ht3 with ⟨vty, hfty, hdty⟩
            rcases eval_field_nat_den hp "numParams" rfl rfl ht4 with ⟨vnp, np, hfnp, hdnp, rfl⟩
            rcases eval_field_nat_den hp "numIndices" rfl rfl ht5 with ⟨vni, ni, hfni, hdni, rfl⟩
            rcases eval_field_names_den hp "all" rfl rfl rfl hst href ht6 with ⟨vall, all, hfall, rfl, hdall⟩
            rcases eval_field_names_den hp "ctors" rfl rfl rfl hst href ht7 with ⟨vctors, ctors, hfctors, rfl, hdctors⟩
            rcases eval_field_nat_den hp "numNested" rfl rfl ht8 with ⟨vnn, nn, hfnn, hdnn, rfl⟩
            rcases eval_field_bool_den hp "isRec" rfl rfl ht9 with ⟨vrec, hfrec, hdrec⟩
            rcases eval_field_bool_den hp "isReflexive" rfl rfl ht10 with ⟨vrefl, hfrefl, hdrefl⟩
            rcases eval_field_bool_den hp "isUnsafe" rfl rfl hvuns with ⟨vuns_j, hfuns, hduns⟩
            injection hteq with hvtc_eq; subst hvtc_eq
            injection hpeq with hc1_eq; subst hc1_eq
            rcases eval_global_inv hc2 with ⟨_, _, hrvs, hrl, _, hrb⟩
            rw [hp.l_rd_type_records] at hrl; injection hrl with hrd; subst hrd
            rcases evalList_3_inv hrvs with ⟨gn, gst, gr, rfl, hgn, hgst, hgr⟩
            cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgr rfl
            have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
            rcases ih (sizeOf vrest) hlt vrest rfl c2 hrb with ⟨vxs, tps, rfl, rfl, htps_den, htps_wf⟩
            injection hceq with hw
            have hwf_all := eval_rd_type_records_inv hp lineNo st hst _ w h
            rcases hwf_all with ⟨ts_wf, hw_wf, hts_wf⟩
            rw [hw] at hw_wf
            let tc := Val.con "TypeClaim" [t1, encodeList us, t3, Val.int np, Val.int ni,
              encodeList all, encodeList ctors, Val.int nn, t9, t10]
            have hts_eq : ((tc, vuns) :: tps).map (fun (c, u) => Val.con "MkPair" [c, u]) = ts_wf :=
              encodeList_injective hw_wf
            have hhead_wf : WFTypeClaim tc ∧ IsBoolVal vuns := by
              have hmem := hts_wf (Val.con "MkPair" [tc, vuns]) (by rw [← hts_eq]; exact List.mem_cons_self ..)
              rcases hmem with ⟨c', u', hpeq', hc', hu'⟩
              injection hpeq' with _ ha; injection ha with h1 hr; injection hr with h2 _
              subst h1; subst h2; exact ⟨hc', hu'⟩
            refine ⟨vv :: vxs, (tc, vuns) :: tps, rfl, hw,
              Forall₂.cons (Or.inl ⟨kvs, vname, vus, vty, vnp, vni, vall, vctors, vnn, vrec, vrefl, vuns_j,
                t1, t3, t9, t10, us, all, ctors, np, ni, nn,
                hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfnp, hdnp, hfni, hdni, hfall, hdall,
                hfctors, hdctors, hfnn, hdnn, hfrec, hdrec, hfrefl, hdrefl, hfuns, hduns, rfl⟩) htps_den,
              fun pr hpr => ?_⟩
            rcases List.mem_cons.mp hpr with rfl | hmem
            · exact hhead_wf
            · exact htps_wf pr hmem
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_ctor_records_den {p : Prog} (hp : ReadProg p)
    {lineNo st : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_ctor_records.body (Result.val w) →
    ∃ (vxs : List Val) (cps : List (Val × Val)),
      vs = encodeList vxs ∧
      w = encodeList (cps.map fun (c, u) => Val.con "MkPair" [c, u]) ∧
      Forall₂ (fun v pr => DenotesCtorRecord dst.names dst.exprs v pr.1 pr.2) vxs cps ∧
      (∀ pr ∈ cps, WFCtorClaim pr.1 ∧ IsBoolVal pr.2) := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_ctor_records.body (Result.val w) →
      ∃ (vxs : List Val) (cps : List (Val × Val)),
        vs = encodeList vxs ∧
        w = encodeList (cps.map fun (c, u) => Val.con "MkPair" [c, u]) ∧
        Forall₂ (fun v pr => DenotesCtorRecord dst.names dst.exprs v pr.1 pr.2) vxs cps ∧
        (∀ pr ∈ cps, WFCtorClaim pr.1 ∧ IsBoolVal pr.2) from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩; cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], [], rfl, hw, Forall₂.nil, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_letE_inv hb with ⟨vf, hvf, hcon⟩
        rcases eval_rd_object_str_inv hp (keys := ["name", "levelParams", "type", "induct", "cidx",
          "numParams", "numFields", "isUnsafe"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
        rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        rcases eval_con_inv hc1 with ⟨pvs, hpvs, hpeq⟩
        rcases evalList_2_inv hpvs with ⟨vcc, vuns, rfl, hvcc, hvuns⟩
        rcases eval_con_inv hvcc with ⟨tvs, htvs, hteq⟩
        rcases evalList_7_inv htvs with ⟨t1, t2, t3, t4, t5, t6, t7, rfl,
          ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩
        rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href ht1 with ⟨vname, hfn, hdn⟩
        rcases eval_field_names_den hp "levelParams" rfl rfl rfl hst href ht2 with ⟨vus, us, hfus, rfl, hdus⟩
        rcases eval_field_expr_ref_den hp "type" rfl rfl rfl hst href ht3 with ⟨vty, hfty, hdty⟩
        rcases eval_field_name_ref_den hp "induct" rfl rfl rfl hst href ht4 with ⟨vind, hfind, hdind⟩
        rcases eval_field_nat_den hp "cidx" rfl rfl ht5 with ⟨vcidx, cidx, hfcidx, hdcidx, rfl⟩
        rcases eval_field_nat_den hp "numParams" rfl rfl ht6 with ⟨vnp, np, hfnp, hdnp, rfl⟩
        rcases eval_field_nat_den hp "numFields" rfl rfl ht7 with ⟨vnf, nf, hfnf, hdnf, rfl⟩
        rcases eval_field_bool_den hp "isUnsafe" rfl rfl hvuns with ⟨vuns_j, hfuns, hduns⟩
        injection hteq with hvcc_eq; subst hvcc_eq
        injection hpeq with hc1_eq; subst hc1_eq
        rcases eval_global_inv hc2 with ⟨_, _, hrvs, hrl, _, hrb⟩
        rw [hp.l_rd_ctor_records] at hrl; injection hrl with hrd; subst hrd
        rcases evalList_3_inv hrvs with ⟨gn, gst, gr, rfl, hgn, hgst, hgr⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgr rfl
        have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
        rcases ih (sizeOf vrest) hlt vrest rfl c2 hrb with ⟨vxs, cps, rfl, rfl, hcps_den, hcps_wf⟩
        injection hceq with hw
        have hwf_all := eval_rd_ctor_records_inv hp lineNo st hst _ w h
        rcases hwf_all with ⟨cs_wf, hw_wf, hcs_wf⟩
        rw [hw] at hw_wf
        let cc := Val.con "CtorClaim" [t1, encodeList us, t3, t4, Val.int cidx, Val.int np, Val.int nf]
        have hcs_eq : ((cc, vuns) :: cps).map (fun (c, u) => Val.con "MkPair" [c, u]) = cs_wf :=
          encodeList_injective hw_wf
        have hhead_wf : WFCtorClaim cc ∧ IsBoolVal vuns := by
          have hmem := hcs_wf (Val.con "MkPair" [cc, vuns]) (by rw [← hcs_eq]; exact List.mem_cons_self ..)
          rcases hmem with ⟨c', u', hpeq', hc', hu'⟩
          injection hpeq' with _ ha; injection ha with h1 hr; injection hr with h2 _
          subst h1; subst h2; exact ⟨hc', hu'⟩
        refine ⟨vv :: vxs, (cc, vuns) :: cps, rfl, hw,
          Forall₂.cons ⟨kvs, vname, vus, vty, vind, vcidx, vnp, vnf, vuns_j,
            t1, t3, t4, us, cidx, np, nf,
            hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfind, hdind, hfcidx, hdcidx,
            hfnp, hdnp, hfnf, hdnf, hfuns, hduns, rfl⟩ hcps_den,
          fun pr hpr => ?_⟩
        rcases List.mem_cons.mp hpr with rfl | hmem
        · exact hhead_wf
        · exact hcps_wf pr hmem
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_rec_records_den {p : Prog} (hp : ReadProg p)
    {lineNo st : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst) :
    ∀ (vs w : Val), Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_rec_records.body (Result.val w) →
    ∃ (vxs : List Val) (rps : List (Val × Val)),
      vs = encodeList vxs ∧
      w = encodeList (rps.map fun (c, u) => Val.con "MkPair" [c, u]) ∧
      Forall₂ (fun v pr => DenotesRecRecord dst.names dst.exprs v pr.1 pr.2) vxs rps ∧
      (∀ pr ∈ rps, WFRecClaim pr.1 ∧ IsBoolVal pr.2) := by
  suffices ∀ m vs, sizeOf vs = m → ∀ w,
      Eval p [("n", lineNo), ("st", st), ("vs", vs)] fn_rd_rec_records.body (Result.val w) →
      ∃ (vxs : List Val) (rps : List (Val × Val)),
        vs = encodeList vxs ∧
        w = encodeList (rps.map fun (c, u) => Val.con "MkPair" [c, u]) ∧
        Forall₂ (fun v pr => DenotesRecRecord dst.names dst.exprs v pr.1 pr.2) vxs rps ∧
        (∀ pr ∈ rps, WFRecClaim pr.1 ∧ IsBoolVal pr.2) from
    fun vs w h => this (sizeOf vs) vs rfl w h
  refine nat_strong_ind fun m ih vs hm w h => by
    rcases eval_matchE_inv h with ⟨vvs, hvvs, hmatch⟩; cases eval_var_eq hvvs rfl
    cases hmatch with
    | conHit _ _ _ _ _ _ args _ heq hlen hb =>
      rw [vargs_nil_of_len0 hlen] at heq; subst heq
      rcases eval_con_inv hb with ⟨nvs, hnvs, hr⟩
      rw [evalList_nil_inv hnvs] at hr; injection hr with hw
      exact ⟨[], [], rfl, hw, Forall₂.nil, by simp⟩
    | conMiss _ _ _ _ _ _ _ _ hm2 =>
      cases hm2 with
      | conHit _ _ _ _ _ _ args _ heq hlen hb =>
        rcases vargs_2_of_len2 hlen with ⟨vv, vrest, rfl⟩; subst heq
        rcases eval_letE_inv hb with ⟨vf, hvf, hcon⟩
        rcases eval_rd_object_str_inv hp (keys := ["name", "levelParams", "type", "all", "numParams",
          "numIndices", "numMotives", "numMinors", "rules", "k", "isUnsafe"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
        rcases eval_con_inv hcon with ⟨cvs, hcvs, hceq⟩
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        rcases eval_con_inv hc1 with ⟨pvs, hpvs, hpeq⟩
        rcases evalList_2_inv hpvs with ⟨vrc, vuns, rfl, hvrc, hvuns⟩
        rcases eval_con_inv hvrc with ⟨tvs, htvs, hteq⟩
        rcases evalList_10_inv htvs with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, rfl,
          ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10⟩
        rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href ht1 with ⟨vname, hfn, hdn⟩
        rcases eval_field_names_den hp "levelParams" rfl rfl rfl hst href ht2 with ⟨vus, us, hfus, rfl, hdus⟩
        rcases eval_field_expr_ref_den hp "type" rfl rfl rfl hst href ht3 with ⟨vty, hfty, hdty⟩
        rcases eval_field_names_den hp "all" rfl rfl rfl hst href ht4 with ⟨vall, all, hfall, rfl, hdall⟩
        rcases eval_field_nat_den hp "numParams" rfl rfl ht5 with ⟨vnp, np, hfnp, hdnp, rfl⟩
        rcases eval_field_nat_den hp "numIndices" rfl rfl ht6 with ⟨vni, ni, hfni, hdni, rfl⟩
        rcases eval_field_nat_den hp "numMotives" rfl rfl ht7 with ⟨vnm, nm, hfnm, hdnm, rfl⟩
        rcases eval_field_nat_den hp "numMinors" rfl rfl ht8 with ⟨vnmin, nmin, hfnmin, hdnmin, rfl⟩
        -- rules: rd-rules n st (rd-array n (rd-get f "rules"))
        rcases eval_global_inv ht9 with ⟨_, _, h9vs, h9l, _, h9b⟩
        rw [hp.l_rd_rules] at h9l; injection h9l with h9d; subst h9d
        rcases evalList_3_inv h9vs with ⟨gn9, gst9, ga9, rfl, hgn9, hgst9, hga9⟩
        cases eval_var_eq hgn9 rfl; cases eval_var_eq hgst9 rfl
        rcases eval_global_inv hga9 with ⟨avs, ad, havs, halook, _, habody⟩
        rw [hp.l_rd_array] at halook; injection halook with had; subst had
        rcases evalList_2_inv havs with ⟨an, av, rfl, han, hav⟩
        cases eval_var_eq han rfl
        have hfrules := eval_rd_get_str_inv hp (k := "rules") rfl hav
        have harr_rules := eval_rd_array_val_inv hp habody
        rcases eval_rd_rules_den hp hst href ga9 t9 h9b with ⟨ruleVs, rules, rfl, rfl, hdrules⟩
        rcases eval_field_bool_den hp "k" rfl rfl ht10 with ⟨vk, hfk, hdk⟩
        rcases eval_field_bool_den hp "isUnsafe" rfl rfl hvuns with ⟨vuns_j, hfuns, hduns⟩
        injection hteq with hvrc_eq; subst hvrc_eq
        injection hpeq with hc1_eq; subst hc1_eq
        rcases eval_global_inv hc2 with ⟨_, _, hrvs, hrl, _, hrb⟩
        rw [hp.l_rd_rec_records] at hrl; injection hrl with hrd; subst hrd
        rcases evalList_3_inv hrvs with ⟨gn, gst, gr, rfl, hgn, hgst, hgr⟩
        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgr rfl
        have hlt : sizeOf vrest < m := hm ▸ sizeOf_cons_tail vv vrest
        rcases ih (sizeOf vrest) hlt vrest rfl c2 hrb with ⟨vxs, rps, rfl, rfl, hrps_den, hrps_wf⟩
        injection hceq with hw
        have hwf_all := eval_rd_rec_records_inv hp lineNo st hst _ w h
        rcases hwf_all with ⟨rs_wf, hw_wf, hrs_wf⟩
        rw [hw] at hw_wf
        let rc := Val.con "RecClaim" [t1, encodeList us, t3, encodeList all,
          Val.int np, Val.int ni, Val.int nm, Val.int nmin, encodeList rules, t10]
        have hrs_eq : ((rc, vuns) :: rps).map (fun (c, u) => Val.con "MkPair" [c, u]) = rs_wf :=
          encodeList_injective hw_wf
        have hhead_wf : WFRecClaim rc ∧ IsBoolVal vuns := by
          have hmem := hrs_wf (Val.con "MkPair" [rc, vuns]) (by rw [← hrs_eq]; exact List.mem_cons_self ..)
          rcases hmem with ⟨c', u', hpeq', hc', hu'⟩
          injection hpeq' with _ ha; injection ha with h1 hr; injection hr with h2 _
          subst h1; subst h2; exact ⟨hc', hu'⟩
        refine ⟨vv :: vxs, (rc, vuns) :: rps, rfl, hw,
          Forall₂.cons ⟨kvs, vname, vus, vty, vall, vnp, vni, vnm, vnmin, av, vk, vuns_j,
            t1, t3, t10, us, all, ruleVs, rules, np, ni, nm, nmin,
            hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfall, hdall, hfnp, hdnp, hfni, hdni,
            hfnm, hdnm, hfnmin, hdnmin, hfrules, harr_rules, hdrules, hfk, hdk, hfuns, hduns, rfl⟩ hrps_den,
          fun pr hpr => ?_⟩
        rcases List.mem_cons.mp hpr with rfl | hmem
        · exact hhead_wf
        · exact hrps_wf pr hmem
      | conMiss _ _ _ _ _ _ _ _ hm3 => exact absurd hm3 matchClause_nil_false

private theorem eval_rd_any_unsafe_den {p : Prog} (hp : ReadProg p) :
    ∀ (ps : List (Val × Val)) (w : Val), (∀ pr ∈ ps, IsBoolVal pr.2) →
    Eval p [("rs", encodeList (ps.map fun (c, u) => Val.con "MkPair" [c, u]))]
      fn_rd_any_unsafe_p.body (Result.val w) →
    w = boolVal (anyUnsafePairs ps)
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩; cases eval_var_eq hvr rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
  | (c, u) :: rest, w, hps, h => by
    have hu := hps (c, u) (List.mem_cons_self ..)
    have hrest : ∀ pr ∈ rest, IsBoolVal pr.2 := fun pr hpr => hps pr (List.mem_cons_of_mem _ hpr)
    rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩; cases eval_var_eq hvr rfl
    have hb := matchClause_con_hit (vargs := [Val.con "MkPair" [c, u], _]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vr1, hvr1, hmr⟩; cases eval_var_eq hvr1 rfl
    have hbr := matchClause_con_hit (vargs := [c, u]) rfl hmr
    rcases eval_matchE_inv hbr with ⟨vu, hvu, hmu⟩; cases eval_var_eq hvu rfl
    rcases hu with rfl | rfl
    · have hbt := matchClause_con_hit rfl hmu
      rcases eval_con_inv hbt with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
    · have hbf := matchClause_con_hit rfl (matchClause_con_miss (by decide) hmu)
      rcases eval_global_inv hbf with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_any_unsafe_p] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
      exact eval_rd_any_unsafe_den hp rest w hrest hgbody

private theorem eval_rd_claims_den {p : Prog} (hp : ReadProg p) :
    ∀ (ps : List (Val × Val)) (w : Val),
    Eval p [("rs", encodeList (ps.map fun (c, u) => Val.con "MkPair" [c, u]))]
      fn_rd_claims.body (Result.val w) →
    w = encodeList (ps.map Prod.fst)
  | [], w, h => by
    rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩; cases eval_var_eq hvr rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
  | (c, u) :: rest, w, h => by
    rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩; cases eval_var_eq hvr rfl
    have hb := matchClause_con_hit (vargs := [Val.con "MkPair" [c, u], _]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vr1, hvr1, hmr⟩; cases eval_var_eq hvr1 rfl
    have hbr := matchClause_con_hit (vargs := [c, u]) rfl hmr
    rcases eval_con_inv hbr with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_rd_claims] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
    rw [eval_rd_claims_den hp rest c2 hgbody] at hceq
    injection hceq

private theorem eval_rd_type_names_lists_den {p : Prog} (hp : ReadProg p) :
    ∀ (ps : List (Val × Val)) (w : Val), (∀ pr ∈ ps, WFTypeClaim pr.1) →
    Eval p [("types", encodeList (ps.map fun (c, u) => Val.con "MkPair" [c, u]))]
      fn_rd_type_names_lists.body (Result.val w) →
    w = encodeList (pendingTypeNames (ps.map Prod.fst))
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
  | (c, u) :: rest, w, hps, h => by
    rcases hps (c, u) (List.mem_cons_self ..) with
      ⟨name, ty, isRec, isRefl, us, all, ctors, np, ni, nn, rfl, _, _, _, _, _, _, _, _, _, _⟩
    have hrest : ∀ pr ∈ rest, WFTypeClaim pr.1 := fun pr hpr => hps pr (List.mem_cons_of_mem _ hpr)
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit (vargs := [Val.con "MkPair" [_, u], _]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vr1, hvr1, hmr⟩; cases eval_var_eq hvr1 rfl
    have hbr := matchClause_con_hit (vargs := [_, u]) rfl hmr
    rcases eval_matchE_inv hbr with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
    have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, Val.int np, Val.int ni,
      encodeList all, encodeList ctors, Val.int nn, isRec, isRefl]) rfl hmc
    rcases eval_con_inv hbc with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
    rw [hp.l_append] at ha1look; injection ha1look with ha1d'; subst ha1d'
    rcases evalList_2_inv ha1vs with ⟨a1x, a1y, rfl, ha1x, ha1y⟩
    cases eval_var_eq ha1x rfl
    rcases eval_global_inv ha1y with ⟨a2vs, a2d, ha2vs, ha2look, _, ha2body⟩
    rw [hp.l_append] at ha2look; injection ha2look with ha2d'; subst ha2d'
    rcases evalList_2_inv ha2vs with ⟨a2x, a2y, rfl, ha2x, ha2y⟩
    cases eval_var_eq ha2x rfl
    rcases eval_global_inv ha2y with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_rd_type_names_lists] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
    have hr_eq := eval_rd_type_names_lists_den hp rest a2y hrest hgbody; subst hr_eq
    have ha2_eq := eval_append_inv hp.l_append all (pendingTypeNames (rest.map Prod.fst)) a1y ha2body; subst ha2_eq
    have ha1_eq := eval_append_inv hp.l_append ctors (all ++ pendingTypeNames (rest.map Prod.fst)) c2 ha1body; subst ha1_eq
    injection hceq with hw
    simp only [List.map_cons, pendingTypeNames, decodeValList_encodeList, List.append_assoc]
    exact hw

private theorem eval_rd_claim_names_den {p : Prog} (hp : ReadProg p) :
    ∀ (ps : List (Val × Val)) (w : Val), (∀ pr ∈ ps, WFCtorClaim pr.1 ∨ WFRecClaim pr.1) →
    Eval p [("rs", encodeList (ps.map fun (c, u) => Val.con "MkPair" [c, u]))]
      fn_rd_claim_names.body (Result.val w) →
    w = encodeList (claimNames (ps.map Prod.fst))
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩; cases eval_var_eq hvr rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
  | (c, u) :: rest, w, hps, h => by
    have hrest : ∀ pr ∈ rest, WFCtorClaim pr.1 ∨ WFRecClaim pr.1 := fun pr hpr => hps pr (List.mem_cons_of_mem _ hpr)
    rcases hps (c, u) (List.mem_cons_self ..) with hcc | hrc
    · rcases hcc with ⟨name, ty, induct, us, cidx, np, nf, rfl, _, _, _, _, _, _, _⟩
      rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩; cases eval_var_eq hvr rfl
      have hb := matchClause_con_hit (vargs := [Val.con "MkPair" [_, u], _]) rfl (matchClause_con_miss (by decide) hm)
      rcases eval_matchE_inv hb with ⟨vr1, hvr1, hmr⟩; cases eval_var_eq hvr1 rfl
      have hbr := matchClause_con_hit (vargs := [_, u]) rfl hmr
      rcases eval_con_inv hbr with ⟨cvs, hcvs, hceq⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      rcases eval_matchE_inv hc1 with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
      have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, induct, Val.int cidx, Val.int np, Val.int nf]) rfl hmc
      cases eval_var_eq hbc rfl
      rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_claim_names] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
      rw [eval_rd_claim_names_den hp rest c2 hrest hgbody] at hceq
      injection hceq
    · rcases hrc with ⟨name, ty, k, us, all, rules, np, ni, nm, nmin, rfl, _, _, _, _, _, _, _, _, _, _⟩
      rcases eval_matchE_inv h with ⟨vr, hvr, hm⟩; cases eval_var_eq hvr rfl
      have hb := matchClause_con_hit (vargs := [Val.con "MkPair" [_, u], _]) rfl (matchClause_con_miss (by decide) hm)
      rcases eval_matchE_inv hb with ⟨vr1, hvr1, hmr⟩; cases eval_var_eq hvr1 rfl
      have hbr := matchClause_con_hit (vargs := [_, u]) rfl hmr
      rcases eval_con_inv hbr with ⟨cvs, hcvs, hceq⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      rcases eval_matchE_inv hc1 with ⟨vc, hvc, hmc⟩; cases eval_var_eq hvc rfl
      have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, encodeList all,
        Val.int np, Val.int ni, Val.int nm, Val.int nmin, encodeList rules, k]) rfl (matchClause_con_miss (by decide) hmc)
      cases eval_var_eq hbc rfl
      rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_claim_names] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
      rw [eval_rd_claim_names_den hp rest c2 hrest hgbody] at hceq
      injection hceq

private theorem eval_rd_pending_names_den {p : Prog} (hp : ReadProg p)
    (tps cps rps : List (Val × Val)) (w : Val)
    (htps : ∀ pr ∈ tps, WFTypeClaim pr.1)
    (hcps : ∀ pr ∈ cps, WFCtorClaim pr.1)
    (hrps : ∀ pr ∈ rps, WFRecClaim pr.1)
    (h : Eval p [("types", encodeList (tps.map fun (c, u) => Val.con "MkPair" [c, u])),
                 ("ctors", encodeList (cps.map fun (c, u) => Val.con "MkPair" [c, u])),
                 ("recs", encodeList (rps.map fun (c, u) => Val.con "MkPair" [c, u]))]
      fn_rd_pending_names.body (Result.val w)) :
    w = encodeList (pendingTypeNames (tps.map Prod.fst) ++
      (claimNames (cps.map Prod.fst) ++ claimNames (rps.map Prod.fst))) := by
  rcases eval_global_inv h with ⟨a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
  rw [hp.l_append] at ha1look; injection ha1look with ha1d'; subst ha1d'
  rcases evalList_2_inv ha1vs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_global_inv hv1 with ⟨tvs, td, htvs, htlook, _, htbody⟩
  rw [hp.l_rd_type_names_lists] at htlook; injection htlook with htd; subst htd
  rcases evalList_1_inv htvs with ⟨gt, rfl, hgt⟩; cases eval_var_eq hgt rfl
  have hv1_eq := eval_rd_type_names_lists_den hp tps v1 htps htbody; subst hv1_eq
  rcases eval_global_inv hv2 with ⟨a2vs, a2d, ha2vs, ha2look, _, ha2body⟩
  rw [hp.l_append] at ha2look; injection ha2look with ha2d'; subst ha2d'
  rcases evalList_2_inv ha2vs with ⟨vc, vr, rfl, hvc, hvr⟩
  rcases eval_global_inv hvc with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
  rw [hp.l_rd_claim_names] at hclook; injection hclook with hcd; subst hcd
  rcases evalList_1_inv hcvs with ⟨gc, rfl, hgc⟩; cases eval_var_eq hgc rfl
  have hvc_eq := eval_rd_claim_names_den hp cps vc (fun pr hpr => Or.inl (hcps pr hpr)) hcbody; subst hvc_eq
  rcases eval_global_inv hvr with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_claim_names] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_1_inv hrvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
  have hvr_eq := eval_rd_claim_names_den hp rps vr (fun pr hpr => Or.inr (hrps pr hpr)) hrbody; subst hvr_eq
  have ha2_eq := eval_append_inv hp.l_append (claimNames (cps.map Prod.fst)) (claimNames (rps.map Prod.fst)) v2 ha2body
  subst ha2_eq
  exact eval_append_inv hp.l_append (pendingTypeNames (tps.map Prod.fst))
    (claimNames (cps.map Prod.fst) ++ claimNames (rps.map Prod.fst)) w ha1body

private theorem eval_rd_ind_ctors_den {p : Prog} (hp : ReadProg p) (tname : Val) :
    ∀ (ccs : List Val) (w : Val), (∀ c ∈ ccs, WFCtorClaim c) →
    Eval p [("tname", tname), ("ccs", encodeList ccs)] fn_rd_ind_ctors.body (Result.val w) →
    ∃ out : List Val, w = encodeList out ∧ FilterIndCtors tname ccs out
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr with hw
    exact ⟨[], hw, FilterIndCtors.nil⟩
  | c :: rest, w, hccs, h => by
    rcases hccs c (List.mem_cons_self ..) with ⟨name, ty, induct, us, cidx, np, nf, rfl, _, _, _, _, _, _, _⟩
    have hrest : ∀ c ∈ rest, WFCtorClaim c := fun c hc => hccs c (List.mem_cons_of_mem _ hc)
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vc1, hvc1, hmc⟩; cases eval_var_eq hvc1 rfl
    have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, induct, Val.int cidx, Val.int np, Val.int nf]) rfl hmc
    rcases eval_matchE_inv hbc with ⟨veq, hveq, hmeq⟩
    rcases eval_equal_inv hveq with ⟨v1, v2, b, h1, h2, rfl, ht, hf⟩
    cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl
    cases b with
    | true =>
      have heq := ht rfl; subst heq
      have hbt := matchClause_con_hit rfl hmeq
      rcases eval_con_inv hbt with ⟨cvs, hcvs, hceq⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      rcases eval_con_inv hc1 with ⟨ivs, hivs, hieq⟩
      rcases evalList_2_inv hivs with ⟨i1, i2, rfl, hi1, hi2⟩
      cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl
      injection hieq with hc1_eq; subst hc1_eq
      rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_ind_ctors] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨gt, gr, rfl, hgt, hgr⟩
      cases eval_var_eq hgt rfl; cases eval_var_eq hgr rfl
      rcases eval_rd_ind_ctors_den hp induct rest c2 hrest hgbody with ⟨out, rfl, hout⟩
      injection hceq with hw
      exact ⟨Val.con "IndCtor" [name, ty] :: out, hw, FilterIndCtors.hit name (encodeList us) ty (Val.int cidx) (Val.int np) (Val.int nf) rest out hout⟩
    | false =>
      have hne := hf rfl
      have hbf := matchClause_con_hit rfl (matchClause_con_miss (by decide) hmeq)
      rcases eval_global_inv hbf with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_ind_ctors] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨gt, gr, rfl, hgt, hgr⟩
      cases eval_var_eq hgt rfl; cases eval_var_eq hgr rfl
      rcases eval_rd_ind_ctors_den hp tname rest w hrest hgbody with ⟨out, rfl, hout⟩
      exact ⟨out, rfl, FilterIndCtors.miss name (encodeList us) ty induct (Val.int cidx) (Val.int np) (Val.int nf) rest out hne hout⟩

private theorem eval_rd_ind_types_den {p : Prog} (hp : ReadProg p)
    (ccs : List Val) (hccs : ∀ c ∈ ccs, WFCtorClaim c) :
    ∀ (tcs : List Val) (w : Val), (∀ t ∈ tcs, WFTypeClaim t) →
    Eval p [("tcs", encodeList tcs), ("ccs", encodeList ccs)] fn_rd_ind_types.body (Result.val w) →
    ∃ types : List Val, w = encodeList types ∧ IndTypesRel ccs tcs types
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr with hw
    exact ⟨[], hw, IndTypesRel.nil⟩
  | t :: rest, w, htcs, h => by
    rcases htcs t (List.mem_cons_self ..) with ⟨name, ty, isRec, isRefl, us, all, ctors, np, ni, nn, rfl,
      _, _, _, _, _, _, _, _, _, _⟩
    have hrest : ∀ t ∈ rest, WFTypeClaim t := fun t ht => htcs t (List.mem_cons_of_mem _ ht)
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vt1, hvt1, hmt⟩; cases eval_var_eq hvt1 rfl
    have hbt := matchClause_con_hit (vargs := [name, encodeList us, ty, Val.int np, Val.int ni,
      encodeList all, encodeList ctors, Val.int nn, isRec, isRefl]) rfl hmt
    rcases eval_con_inv hbt with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    rcases eval_con_inv hc1 with ⟨ivs, hivs, hieq⟩
    rcases evalList_3_inv hivs with ⟨i1, i2, i3, rfl, hi1, hi2, hi3⟩
    cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl
    rcases eval_global_inv hi3 with ⟨icvs, icd, hicvs, hiclook, _, hicbody⟩
    rw [hp.l_rd_ind_ctors] at hiclook; injection hiclook with hicd'; subst hicd'
    rcases evalList_2_inv hicvs with ⟨gn, gc, rfl, hgn, hgc⟩
    cases eval_var_eq hgn rfl; cases eval_var_eq hgc rfl
    rcases eval_rd_ind_ctors_den hp name ccs i3 hccs hicbody with ⟨inds, rfl, hinds⟩
    injection hieq with hc1_eq; subst hc1_eq
    rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_rd_ind_types] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_2_inv hgvs with ⟨gr, gc2, rfl, hgr, hgc2⟩
    cases eval_var_eq hgr rfl; cases eval_var_eq hgc2 rfl
    rcases eval_rd_ind_types_den hp ccs hccs rest c2 hrest hgbody with ⟨types, rfl, htypes⟩
    injection hceq with hw
    exact ⟨Val.con "IndType" [name, ty, encodeList inds] :: types, hw,
      IndTypesRel.cons name (encodeList us) ty (Val.int np) (Val.int ni) (encodeList all)
        (encodeList ctors) (Val.int nn) isRec isRefl rest inds types hinds htypes⟩

private theorem eval_rd_ctor_input_names_den {p : Prog} (hp : ReadProg p) :
    ∀ (ctors : List Val) (w : Val), (∀ c ∈ ctors, WFIndCtor c) →
    Eval p [("ctors", encodeList ctors)] fn_rd_ctor_input_names.body (Result.val w) →
    w = encodeList (decodeIndCtorNames (encodeList ctors))
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
  | c :: rest, w, hcs, h => by
    rcases hcs c (List.mem_cons_self ..) with ⟨name, ty, rfl, _, _⟩
    have hrest : ∀ c ∈ rest, WFIndCtor c := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vc1, hvc1, hmc⟩; cases eval_var_eq hvc1 rfl
    have hbc := matchClause_con_hit (vargs := [name, ty]) rfl hmc
    rcases eval_con_inv hbc with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_rd_ctor_input_names] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
    rw [eval_rd_ctor_input_names_den hp rest c2 hrest hgbody] at hceq
    injection hceq

private theorem eval_rd_input_names_den {p : Prog} (hp : ReadProg p) :
    ∀ (types : List Val) (w : Val), (∀ t ∈ types, WFIndType t) →
    Eval p [("types", encodeList types)] fn_rd_input_names.body (Result.val w) →
    w = encodeList (inputTypeNames types)
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
  | t :: rest, w, hts, h => by
    rcases hts t (List.mem_cons_self ..) with ⟨name, ty, ctors, rfl, hname, _, hctors⟩
    have hrest : ∀ t ∈ rest, WFIndType t := fun t ht => hts t (List.mem_cons_of_mem _ ht)
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vt1, hvt1, hmt⟩; cases eval_var_eq hvt1 rfl
    have hbt := matchClause_con_hit (vargs := [name, ty, encodeList ctors]) rfl hmt
    rcases eval_con_inv hbt with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨avs, ad, havs, halook, _, habody⟩
    rw [hp.l_append] at halook; injection halook with had; subst had
    rcases evalList_2_inv havs with ⟨ax, ay, rfl, hax, hay⟩
    rcases eval_global_inv hax with ⟨cnvs, cnd, hcnvs, hcnlook, _, hcnbody⟩
    rw [hp.l_rd_ctor_input_names] at hcnlook; injection hcnlook with hcnd; subst hcnd
    rcases evalList_1_inv hcnvs with ⟨gc, rfl, hgc⟩; cases eval_var_eq hgc rfl
    have hax_eq := eval_rd_ctor_input_names_den hp ctors ax hctors hcnbody; subst hax_eq
    rcases eval_con_inv hay with ⟨rvs, hrvs, hreq⟩
    rcases evalList_2_inv hrvs with ⟨rrec, rrest, rfl, hrrec, hrrest⟩
    have hrec_eq := hp.rec_name_sound _ _ name rrec hname (Eval.var _ "name" _ rfl) hrrec; subst hrec_eq
    rcases eval_global_inv hrrest with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_rd_input_names] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
    have hrest_eq := eval_rd_input_names_den hp rest rrest hrest hgbody; subst hrest_eq
    injection hreq with hay_eq; subst hay_eq
    have ha_eq := eval_append_inv hp.l_append (decodeIndCtorNames (encodeList ctors))
      (Val.con "Str" [name, encodeStr "rec"] :: inputTypeNames rest) c2 habody; subst ha_eq
    injection hceq

private theorem eval_rd_type_claim_names_den {p : Prog} (hp : ReadProg p) :
    ∀ (tcs : List Val) (w : Val), (∀ t ∈ tcs, WFTypeClaim t) →
    Eval p [("tcs", encodeList tcs)] fn_rd_type_claim_names.body (Result.val w) →
    w = encodeList (checkTypeClaimNames tcs)
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
  | t :: rest, w, htcs, h => by
    rcases htcs t (List.mem_cons_self ..) with ⟨name, ty, isRec, isRefl, us, all, ctors, np, ni, nn, rfl,
      _, _, _, _, _, _, _, _, _, _⟩
    have hrest : ∀ t ∈ rest, WFTypeClaim t := fun t ht => htcs t (List.mem_cons_of_mem _ ht)
    rcases eval_matchE_inv h with ⟨vt, hvt, hm⟩; cases eval_var_eq hvt rfl
    have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_matchE_inv hb with ⟨vt1, hvt1, hmt⟩; cases eval_var_eq hvt1 rfl
    have hbt := matchClause_con_hit (vargs := [name, encodeList us, ty, Val.int np, Val.int ni,
      encodeList all, encodeList ctors, Val.int nn, isRec, isRefl]) rfl hmt
    rcases eval_con_inv hbt with ⟨cvs, hcvs, hceq⟩
    rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
    cases eval_var_eq hc1 rfl
    rcases eval_global_inv hc2 with ⟨a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
    rw [hp.l_append] at ha1look; injection ha1look with ha1d'; subst ha1d'
    rcases evalList_2_inv ha1vs with ⟨a1x, a1y, rfl, ha1x, ha1y⟩
    cases eval_var_eq ha1x rfl
    rcases eval_global_inv ha1y with ⟨a2vs, a2d, ha2vs, ha2look, _, ha2body⟩
    rw [hp.l_append] at ha2look; injection ha2look with ha2d'; subst ha2d'
    rcases evalList_2_inv ha2vs with ⟨a2x, a2y, rfl, ha2x, ha2y⟩
    cases eval_var_eq ha2x rfl
    rcases eval_global_inv ha2y with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_rd_type_claim_names] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
    have hrest_eq := eval_rd_type_claim_names_den hp rest a2y hrest hgbody; subst hrest_eq
    have ha2_eq := eval_append_inv hp.l_append ctors (checkTypeClaimNames rest) a1y ha2body; subst ha2_eq
    have ha1_eq := eval_append_inv hp.l_append all (ctors ++ checkTypeClaimNames rest) c2 ha1body; subst ha1_eq
    injection hceq with hw
    simp only [checkTypeClaimNames, decodeValList_encodeList, List.append_assoc]
    exact hw

private theorem eval_rd_claim_list_names_den {p : Prog} (hp : ReadProg p) :
    ∀ (cs : List Val) (w : Val), (∀ c ∈ cs, WFCtorClaim c ∨ WFRecClaim c) →
    Eval p [("cs", encodeList cs)] fn_rd_claim_list_names.body (Result.val w) →
    w = encodeList (claimNames cs)
  | [], w, _, h => by
    rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
    have hb := matchClause_con_hit rfl hm
    rcases eval_con_inv hb with ⟨vs, hvs, hr⟩; rw [evalList_nil_inv hvs] at hr; injection hr
  | c :: rest, w, hcs, h => by
    have hrest : ∀ c ∈ rest, WFCtorClaim c ∨ WFRecClaim c := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    rcases hcs c (List.mem_cons_self ..) with hcc | hrc
    · rcases hcc with ⟨name, ty, induct, us, cidx, np, nf, rfl, _, _, _, _, _, _, _⟩
      rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
      have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
      rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      rcases eval_matchE_inv hc1 with ⟨vc1, hvc1, hmc⟩; cases eval_var_eq hvc1 rfl
      have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, induct, Val.int cidx, Val.int np, Val.int nf]) rfl hmc
      cases eval_var_eq hbc rfl
      rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_claim_list_names] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
      rw [eval_rd_claim_list_names_den hp rest c2 hrest hgbody] at hceq
      injection hceq
    · rcases hrc with ⟨name, ty, k, us, all, rules, np, ni, nm, nmin, rfl, _, _, _, _, _, _, _, _, _, _⟩
      rcases eval_matchE_inv h with ⟨vc, hvc, hm⟩; cases eval_var_eq hvc rfl
      have hb := matchClause_con_hit (vargs := [_, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
      rcases eval_con_inv hb with ⟨cvs, hcvs, hceq⟩
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      rcases eval_matchE_inv hc1 with ⟨vc1, hvc1, hmc⟩; cases eval_var_eq hvc1 rfl
      have hbc := matchClause_con_hit (vargs := [name, encodeList us, ty, encodeList all,
        Val.int np, Val.int ni, Val.int nm, Val.int nmin, encodeList rules, k]) rfl (matchClause_con_miss (by decide) hmc)
      cases eval_var_eq hbc rfl
      rcases eval_global_inv hc2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_claim_list_names] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
      rw [eval_rd_claim_list_names_den hp rest c2 hrest hgbody] at hceq
      injection hceq

private theorem eval_rd_ind_names_den {p : Prog} (hp : ReadProg p)
    (types tcs ccs rcs : List Val) (w : Val)
    (htypes : ∀ t ∈ types, WFIndType t) (htcs : ∀ t ∈ tcs, WFTypeClaim t)
    (hccs : ∀ c ∈ ccs, WFCtorClaim c) (hrcs : ∀ r ∈ rcs, WFRecClaim r)
    (h : Eval p [("types", encodeList types), ("tcs", encodeList tcs),
      ("ccs", encodeList ccs), ("rcs", encodeList rcs)] fn_rd_ind_names.body (Result.val w)) :
    w = encodeList (inputTypeNames types ++ (checkTypeClaimNames tcs ++ (claimNames ccs ++ claimNames rcs))) := by
  rcases eval_global_inv h with ⟨a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
  rw [hp.l_append] at ha1look; injection ha1look with ha1d'; subst ha1d'
  rcases evalList_2_inv ha1vs with ⟨v1, v2, rfl, hv1, hv2⟩
  rcases eval_global_inv hv1 with ⟨ivs, id, hivs, hilook, _, hibody⟩
  rw [hp.l_rd_input_names] at hilook; injection hilook with hid; subst hid
  rcases evalList_1_inv hivs with ⟨gt, rfl, hgt⟩; cases eval_var_eq hgt rfl
  have hv1_eq := eval_rd_input_names_den hp types v1 htypes hibody; subst hv1_eq
  rcases eval_global_inv hv2 with ⟨a2vs, a2d, ha2vs, ha2look, _, ha2body⟩
  rw [hp.l_append] at ha2look; injection ha2look with ha2d'; subst ha2d'
  rcases evalList_2_inv ha2vs with ⟨v2a, v2b, rfl, hv2a, hv2b⟩
  rcases eval_global_inv hv2a with ⟨tvs, td, htvs, htlook, _, htbody⟩
  rw [hp.l_rd_type_claim_names] at htlook; injection htlook with htd; subst htd
  rcases evalList_1_inv htvs with ⟨gtc, rfl, hgtc⟩; cases eval_var_eq hgtc rfl
  have hv2a_eq := eval_rd_type_claim_names_den hp tcs v2a htcs htbody; subst hv2a_eq
  rcases eval_global_inv hv2b with ⟨a3vs, a3d, ha3vs, ha3look, _, ha3body⟩
  rw [hp.l_append] at ha3look; injection ha3look with ha3d'; subst ha3d'
  rcases evalList_2_inv ha3vs with ⟨vc, vr, rfl, hvc, hvr⟩
  rcases eval_global_inv hvc with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
  rw [hp.l_rd_claim_list_names] at hclook; injection hclook with hcd; subst hcd
  rcases evalList_1_inv hcvs with ⟨gcc, rfl, hgcc⟩; cases eval_var_eq hgcc rfl
  have hvc_eq := eval_rd_claim_list_names_den hp ccs vc (fun x hx => Or.inl (hccs x hx)) hcbody; subst hvc_eq
  rcases eval_global_inv hvr with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_claim_list_names] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_1_inv hrvs with ⟨grc, rfl, hgrc⟩; cases eval_var_eq hgrc rfl
  have hvr_eq := eval_rd_claim_list_names_den hp rcs vr (fun x hx => Or.inr (hrcs x hx)) hrbody; subst hvr_eq
  have ha3 := eval_append_inv hp.l_append (claimNames ccs) (claimNames rcs) v2b ha3body; subst ha3
  have ha2 := eval_append_inv hp.l_append (checkTypeClaimNames tcs) (claimNames ccs ++ claimNames rcs) v2 ha2body; subst ha2
  exact eval_append_inv hp.l_append (inputTypeNames types)
    (checkTypeClaimNames tcs ++ (claimNames ccs ++ claimNames rcs)) w ha1body

private theorem eval_rd_inductive_den {p : Prog} (hp : ReadProg p)
    {lineNo st v w : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("v", v)] fn_rd_inductive.body (Result.val w)) :
    DenotesInductivePayload dst.names dst.exprs v w := by
  rcases eval_letE_inv h with ⟨vf, hvf, h2⟩
  rcases eval_rd_object_str_inv hp (keys := ["types", "ctors", "recs"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
  rcases eval_letE_inv h2 with ⟨vtypes, hvtypes, h3⟩
  rcases eval_global_inv hvtypes with ⟨tvs, td, htvs, htlook, _, htbody⟩
  rw [hp.l_rd_type_records] at htlook; injection htlook with htd; subst htd
  rcases evalList_3_inv htvs with ⟨gn, gst, gva, rfl, hgn, hgst, hgva⟩
  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
  rcases eval_global_inv hgva with ⟨a1vs, a1d, ha1vs, ha1look, _, ha1body⟩
  rw [hp.l_rd_array] at ha1look; injection ha1look with ha1d'; subst ha1d'
  rcases evalList_2_inv ha1vs with ⟨a1n, a1v, rfl, ha1n, ha1v⟩; cases eval_var_eq ha1n rfl
  have hftypes := eval_rd_get_str_inv hp (k := "types") rfl ha1v
  have harr_types := eval_rd_array_val_inv hp ha1body
  rcases eval_rd_type_records_den hp hst href gva vtypes htbody with ⟨tvals, tps, rfl, rfl, htps_den, htps_wf⟩
  rcases eval_letE_inv h3 with ⟨vctors, hvctors, h4⟩
  rcases eval_global_inv hvctors with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
  rw [hp.l_rd_ctor_records] at hclook; injection hclook with hcd; subst hcd
  rcases evalList_3_inv hcvs with ⟨gn, gst, gva2, rfl, hgn, hgst, hgva2⟩
  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
  rcases eval_global_inv hgva2 with ⟨a2vs, a2d, ha2vs, ha2look, _, ha2body⟩
  rw [hp.l_rd_array] at ha2look; injection ha2look with ha2d'; subst ha2d'
  rcases evalList_2_inv ha2vs with ⟨a2n, a2v, rfl, ha2n, ha2v⟩; cases eval_var_eq ha2n rfl
  have hfctors := eval_rd_get_str_inv hp (k := "ctors") rfl ha2v
  have harr_ctors := eval_rd_array_val_inv hp ha2body
  rcases eval_rd_ctor_records_den hp hst href gva2 vctors hcbody with ⟨cvals, cps, rfl, rfl, hcps_den, hcps_wf⟩
  rcases eval_letE_inv h4 with ⟨vrecs, hvrecs, h5⟩
  rcases eval_global_inv hvrecs with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_rd_rec_records] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_3_inv hrvs with ⟨gn, gst, gva3, rfl, hgn, hgst, hgva3⟩
  cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl
  rcases eval_global_inv hgva3 with ⟨a3vs, a3d, ha3vs, ha3look, _, ha3body⟩
  rw [hp.l_rd_array] at ha3look; injection ha3look with ha3d'; subst ha3d'
  rcases evalList_2_inv ha3vs with ⟨a3n, a3v, rfl, ha3n, ha3v⟩; cases eval_var_eq ha3n rfl
  have hfrecs := eval_rd_get_str_inv hp (k := "recs") rfl ha3v
  have harr_recs := eval_rd_array_val_inv hp ha3body
  rcases eval_rd_rec_records_den hp hst href gva3 vrecs hrbody with ⟨rvals, rps, rfl, rfl, hrps_den, hrps_wf⟩
  rcases eval_letE_inv h5 with ⟨vnames, hvnames, hcond⟩
  rcases eval_global_inv hvnames with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
  rw [hp.l_rd_dedup] at hdlook; injection hdlook with hdd; subst hdd
  rcases evalList_1_inv hdvs with ⟨vpn, rfl, hvpn⟩
  rcases eval_global_inv hvpn with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
  rw [hp.l_rd_pending_names] at hplook; injection hplook with hpd; subst hpd
  rcases evalList_3_inv hpvs with ⟨gt, gc, gr, rfl, hgt, hgc, hgr⟩
  cases eval_var_eq hgt rfl; cases eval_var_eq hgc rfl; cases eval_var_eq hgr rfl
  have hvpn_eq := eval_rd_pending_names_den hp tps cps rps vpn
    (fun pr hpr => (htps_wf pr hpr).1) (fun pr hpr => (hcps_wf pr hpr).1) (fun pr hpr => (hrps_wf pr hpr).1) hpbody
  subst hvpn_eq
  rcases eval_rd_dedup_den hp _ vnames hdbody with ⟨pnames, rfl, hpnames_ded⟩
  -- Evaluate `or (rd-any-unsafe? types) (or (rd-any-unsafe? ctors) (rd-any-unsafe? recs))`
  rcases eval_matchE_inv hcond with ⟨vuns_cond, hvuns_cond, hm1⟩
  have huns_val : vuns_cond = boolVal (anyUnsafePairs tps || anyUnsafePairs cps || anyUnsafePairs rps) := by
    rcases eval_matchE_inv hvuns_cond with ⟨vu1, hvu1, hmu1⟩
    rcases eval_global_inv hvu1 with ⟨u1vs, u1d, hu1vs, hu1look, _, hu1body⟩
    rw [hp.l_rd_any_unsafe_p] at hu1look; injection hu1look with hu1d'; subst hu1d'
    rcases evalList_1_inv hu1vs with ⟨g1, rfl, hg1⟩; cases eval_var_eq hg1 rfl
    have hu1_eq := eval_rd_any_unsafe_den hp tps vu1 (fun pr hpr => (htps_wf pr hpr).2) hu1body; subst hu1_eq
    cases hb1 : anyUnsafePairs tps with
    | true =>
      rw [hb1] at hmu1
      have hbt := matchClause_con_hit rfl hmu1
      rcases eval_con_inv hbt with ⟨tvs2, htvs2, hteq2⟩; rw [evalList_nil_inv htvs2] at hteq2
      injection hteq2
    | false =>
      rw [hb1] at hmu1
      have hbf := matchClause_con_hit rfl (matchClause_con_miss (by decide) hmu1)
      rcases eval_matchE_inv hbf with ⟨vu2, hvu2, hmu2⟩
      rcases eval_global_inv hvu2 with ⟨u2vs, u2d, hu2vs, hu2look, _, hu2body⟩
      rw [hp.l_rd_any_unsafe_p] at hu2look; injection hu2look with hu2d'; subst hu2d'
      rcases evalList_1_inv hu2vs with ⟨g2, rfl, hg2⟩; cases eval_var_eq hg2 rfl
      have hu2_eq := eval_rd_any_unsafe_den hp cps vu2 (fun pr hpr => (hcps_wf pr hpr).2) hu2body; subst hu2_eq
      cases hb2 : anyUnsafePairs cps with
      | true =>
        rw [hb2] at hmu2
        have hbt := matchClause_con_hit rfl hmu2
        rcases eval_con_inv hbt with ⟨tvs2, htvs2, hteq2⟩; rw [evalList_nil_inv htvs2] at hteq2
        injection hteq2
      | false =>
        rw [hb2] at hmu2
        have hbf2 := matchClause_con_hit rfl (matchClause_con_miss (by decide) hmu2)
        rcases eval_global_inv hbf2 with ⟨u3vs, u3d, hu3vs, hu3look, _, hu3body⟩
        rw [hp.l_rd_any_unsafe_p] at hu3look; injection hu3look with hu3d'; subst hu3d'
        rcases evalList_1_inv hu3vs with ⟨g3, rfl, hg3⟩; cases eval_var_eq hg3 rfl
        have hu3_eq := eval_rd_any_unsafe_den hp rps vuns_cond (fun pr hpr => (hrps_wf pr hpr).2) hu3body
        simpa using hu3_eq
  refine ⟨kvs, a1v, a2v, a3v, tvals, cvals, rvals, tps, cps, rps,
    hobj, hftypes, harr_types, hfctors, harr_ctors, hfrecs, harr_recs, htps_den, hcps_den, hrps_den, ?_⟩
  subst huns_val
  cases hbu : (anyUnsafePairs tps || anyUnsafePairs cps || anyUnsafePairs rps) with
  | true =>
    rw [hbu] at hm1
    have hb1 := matchClause_con_hit rfl hm1
    rcases eval_con_inv hb1 with ⟨pvs2, hpvs2, hpeq2⟩
    rcases evalList_2_inv hpvs2 with ⟨pn, pt, rfl, hpn, hpt⟩; cases eval_var_eq hpn rfl
    rcases eval_con_inv hpt with ⟨tvs2, htvs2, hteq2⟩; rw [evalList_nil_inv htvs2] at hteq2
    injection hteq2 with hteq2'; subst hteq2'; injection hpeq2 with hw
    simpa [hbu] using ⟨pnames, hpnames_ded, hw⟩
  | false =>
    rw [hbu] at hm1
    have hb1f := matchClause_con_hit rfl (matchClause_con_miss (by decide) hm1)
    rcases eval_matchE_inv hb1f with ⟨veq_nil, hveq_nil, hm2⟩
    rcases eval_equal_inv hveq_nil with ⟨e1, e2, beq, he1, he2, rfl, ht, hf⟩
    cases eval_var_eq he1 rfl
    have he2' := eval_nil_inv he2; subst he2'
    cases beq with
    | true =>
      have hnil := ht rfl
      have htps_nil : tps = [] := by
        cases tps with
        | nil => rfl
        | cons _ _ => simp [encodeList] at hnil
      subst htps_nil
      have hb2 := matchClause_con_hit rfl hm2
      rcases eval_con_inv hb2 with ⟨pvs2, hpvs2, hpeq2⟩
      rcases evalList_2_inv hpvs2 with ⟨pn, pf, rfl, hpn, hpf⟩; cases eval_var_eq hpn rfl
      rcases eval_con_inv hpf with ⟨fvs2, hfvs2, hfeq2⟩; rw [evalList_nil_inv hfvs2] at hfeq2
      injection hfeq2 with hfeq2'; subst hfeq2'; injection hpeq2 with hw
      simpa [hbu] using ⟨pnames, hpnames_ded, hw⟩
    | false =>
      have hne := hf rfl
      have hb2f := matchClause_con_hit rfl (matchClause_con_miss (by decide) hm2)
      rcases eval_global_inv hb2f with ⟨ivs, id, hivs, hilook, _, hibody⟩
      rw [hp.l_rd_inductive_item] at hilook; injection hilook with hid; subst hid
      rcases evalList_3_inv hivs with ⟨vtcs, vccs, vrcs, rfl, hvtcs, hvccs, hvrcs⟩
      rcases eval_global_inv hvtcs with ⟨c1vs, c1d, hc1vs, hc1look, _, hc1body⟩
      rw [hp.l_rd_claims] at hc1look; injection hc1look with hc1d'; subst hc1d'
      rcases evalList_1_inv hc1vs with ⟨gt, rfl, hgt⟩; cases eval_var_eq hgt rfl
      have hvtcs_eq := eval_rd_claims_den hp tps vtcs hc1body; subst hvtcs_eq
      rcases eval_global_inv hvccs with ⟨c2vs, c2d, hc2vs, hc2look, _, hc2body⟩
      rw [hp.l_rd_claims] at hc2look; injection hc2look with hc2d'; subst hc2d'
      rcases evalList_1_inv hc2vs with ⟨gc, rfl, hgc⟩; cases eval_var_eq hgc rfl
      have hvccs_eq := eval_rd_claims_den hp cps vccs hc2body; subst hvccs_eq
      rcases eval_global_inv hvrcs with ⟨c3vs, c3d, hc3vs, hc3look, _, hc3body⟩
      rw [hp.l_rd_claims] at hc3look; injection hc3look with hc3d'; subst hc3d'
      rcases evalList_1_inv hc3vs with ⟨gr, rfl, hgr⟩; cases eval_var_eq hgr rfl
      have hvrcs_eq := eval_rd_claims_den hp rps vrcs hc3body; subst hvrcs_eq
      cases tps with
      | nil => exact absurd rfl hne
      | cons t0 trest =>
        rcases (htps_wf t0 (List.mem_cons_self ..)).1 with
          ⟨name, ty, isRec, isRefl, us, all, ctors, np, ni, nn, ht0_eq, _, _, _, _, _, _, _, _, _, _⟩
        rcases t0 with ⟨t0c, t0u⟩; dsimp only at ht0_eq; subst ht0_eq
        have htcs_wf : ∀ t ∈ (Val.con "TypeClaim" [name, encodeList us, ty, Val.int np, Val.int ni,
          encodeList all, encodeList ctors, Val.int nn, isRec, isRefl] :: trest.map Prod.fst), WFTypeClaim t := by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | hm'
          · exact (htps_wf _ (List.mem_cons_self ..)).1
          · rcases List.mem_map.mp hm' with ⟨pr, hpr, rfl⟩
            exact (htps_wf pr (List.mem_cons_of_mem _ hpr)).1
        have hccs_wf : ∀ c ∈ cps.map Prod.fst, WFCtorClaim c := by
          intro c hc; rcases List.mem_map.mp hc with ⟨pr, hpr, rfl⟩; exact (hcps_wf pr hpr).1
        have hrcs_wf : ∀ r ∈ rps.map Prod.fst, WFRecClaim r := by
          intro r hr; rcases List.mem_map.mp hr with ⟨pr, hpr, rfl⟩; exact (hrps_wf pr hpr).1
        rcases eval_matchE_inv hibody with ⟨vt, hvt, hmt⟩; cases eval_var_eq hvt rfl
        have hbt := matchClause_con_hit (vargs := [_, encodeList (trest.map Prod.fst)]) rfl hmt
        rcases eval_matchE_inv hbt with ⟨vt0, hvt0, hmt0⟩; cases eval_var_eq hvt0 rfl
        have hbt0 := matchClause_con_hit (vargs := [name, encodeList us, ty, Val.int np, Val.int ni,
          encodeList all, encodeList ctors, Val.int nn, isRec, isRefl]) rfl hmt0
        rcases eval_letE_inv hbt0 with ⟨vtypes', hvtypes', hcheck⟩
        rcases eval_global_inv hvtypes' with ⟨itvs, itd, hitvs, hitlook, _, hitbody⟩
        rw [hp.l_rd_ind_types] at hitlook; injection hitlook with hitd'; subst hitd'
        rcases evalList_2_inv hitvs with ⟨gtcs, gccs, rfl, hgtcs, hgccs⟩
        cases eval_var_eq hgtcs rfl; cases eval_var_eq hgccs rfl
        rcases eval_rd_ind_types_den hp (cps.map Prod.fst) hccs_wf _ vtypes' htcs_wf hitbody with ⟨types, rfl, htypes_rel⟩
        rcases eval_rd_ind_types_inv hp (cps.map Prod.fst) hccs_wf _ (encodeList types) htcs_wf hitbody with ⟨types', ht_eq, htypes_wf⟩
        have ht_eq' := encodeList_injective ht_eq; subst ht_eq'
        rcases eval_con_inv hcheck with ⟨chvs, hchvs, hcheq⟩
        rcases evalList_3_inv hchvs with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
        cases eval_var_eq hc1 rfl
        rcases eval_global_inv hc2 with ⟨dvs2, dd2, hdvs2, hdlook2, _, hdbody2⟩
        rw [hp.l_rd_dedup] at hdlook2; injection hdlook2 with hdd2; subst hdd2
        rcases evalList_1_inv hdvs2 with ⟨vin, rfl, hvin⟩
        rcases eval_global_inv hvin with ⟨invs, ind_, hinvs, hinlook, _, hinbody⟩
        rw [hp.l_rd_ind_names] at hinlook; injection hinlook with hind; subst hind
        rcases evalList_4_inv hinvs with ⟨g1, g2, g3, g4, rfl, hg1, hg2, hg3, hg4⟩
        cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg3 rfl; cases eval_var_eq hg4 rfl
        have hvin_eq := eval_rd_ind_names_den hp types _ (cps.map Prod.fst) (rps.map Prod.fst) vin
          htypes_wf htcs_wf hccs_wf hrcs_wf hinbody; subst hvin_eq
        rcases eval_rd_dedup_den hp _ c2 hdbody2 with ⟨inames, rfl, hinames_ded⟩
        rcases eval_con_inv hc3 with ⟨ivs2, hivs2, hieq2⟩
        rcases evalList_4_inv hivs2 with ⟨iu, inp, ity, icl, rfl, hiu, hinp, hity, hicl⟩
        cases eval_var_eq hiu rfl; cases eval_var_eq hinp rfl; cases eval_var_eq hity rfl
        rcases eval_con_inv hicl with ⟨clvs, hclvs, hcleq⟩
        rcases evalList_3_inv hclvs with ⟨cl1, cl2, cl3, rfl, hcl1, hcl2, hcl3⟩
        cases eval_var_eq hcl1 rfl; cases eval_var_eq hcl2 rfl; cases eval_var_eq hcl3 rfl
        injection hcleq with hicl_eq; subst hicl_eq
        injection hieq2 with hc3_eq; subst hc3_eq
        injection hcheq with hw
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
        exact ⟨types, inames, htypes_rel, hinames_ded, hw⟩

-- Declaration & record dispatch denotational refinement (M-4..M-7)

private theorem eval_rd_plain_eq {p : Prog}
    (k name us ty oval hint w : Val)
    (h : Eval p [("kind", k), ("name", name), ("us", us), ("type", ty), ("value", oval), ("hint", hint)]
      fn_rd_plain.body (Result.val w)) :
    w = Val.con "Check" [name, encodeList [name], Val.con "Declaration" [k, name, us, ty, oval, hint]] := by
  rcases eval_con_inv h with ⟨cvs, hcvs, hceq⟩
  rcases evalList_3_inv hcvs with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
  cases eval_var_eq hc1 rfl
  rcases eval_con_inv hc2 with ⟨lvs, hlvs, hleq⟩
  rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
  cases eval_var_eq hl1 rfl
  have hl2' := eval_nil_inv hl2; subst hl2'
  injection hleq with hc2_eq; subst hc2_eq
  rcases eval_con_inv hc3 with ⟨dvs, hdvs, hdeq⟩
  rcases evalList_6_inv hdvs with ⟨d1, d2, d3, d4, d5, d6, rfl, hd1, hd2, hd3, hd4, hd5, hd6⟩
  cases eval_var_eq hd1 rfl; cases eval_var_eq hd2 rfl; cases eval_var_eq hd3 rfl
  cases eval_var_eq hd4 rfl; cases eval_var_eq hd5 rfl; cases eval_var_eq hd6 rfl
  injection hdeq with hc3_eq; subst hc3_eq
  injection hceq

private theorem eval_rd_decl_den {p : Prog} (hp : ReadProg p)
    {lineNo st kind v w : Val} {dst : DeclReadState}
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("st", st), ("kind", kind), ("v", v)] fn_rd_decl.body (Result.val w)) :
    ∃ kstr : String, kind = encodeStr kstr ∧ DenotesDeclPayload dst.names dst.levels dst.exprs kstr v w := by
  -- 1. axiom
  rcases eval_matchE_inv h with ⟨_, hv1, hm1⟩
  cases hm1 with
  | conHit _ _ _ _ _ _ ta _ hte htl hb =>
    rw [vargs_nil_of_len0 htl] at hte; subst hte
    have hk := eval_equal_var_str_true_inv "axiom" rfl hv1
    rcases eval_letE_inv hb with ⟨vf, hvf, hl2⟩
    rcases eval_rd_object_str_inv hp (keys := ["name", "levelParams", "type", "isUnsafe"]) rfl rfl hvf with ⟨kvs, rfl, hobj⟩
    rcases eval_letE_inv hl2 with ⟨vname, hvname, hl3⟩
    rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href hvname with ⟨vn_j, hfn, hdn⟩
    rcases eval_letE_inv hl3 with ⟨vus, hvus, hl4⟩
    rcases eval_field_names_den hp "levelParams" rfl rfl rfl hst href hvus with ⟨vus_j, us, hfus, rfl, hdus⟩
    rcases eval_letE_inv hl4 with ⟨vty, hvty, hif⟩
    rcases eval_field_expr_ref_den hp "type" rfl rfl rfl hst href hvty with ⟨vty_j, hfty, hdty⟩
    rcases eval_matchE_inv hif with ⟨vuns, hvuns, hmif⟩
    rcases eval_field_bool_den hp "isUnsafe" rfl rfl hvuns with ⟨vuns_j, hfuns, hduns⟩
    cases hmif with
    | conHit _ _ _ _ _ _ ta2 _ hte2 htl2 hbt =>
      rw [vargs_nil_of_len0 htl2] at hte2; subst hte2
      rcases eval_con_inv hbt with ⟨pvs, hpvs, hpeq⟩
      rcases evalList_2_inv hpvs with ⟨pn, pt, rfl, hpn, hpt⟩
      rcases eval_con_inv hpn with ⟨lvs, hlvs, hleq⟩
      rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2'⟩
      cases eval_var_eq hl1 rfl
      have hl2'' := eval_nil_inv hl2'; subst hl2''
      injection hleq with hpn_eq; subst hpn_eq
      rcases eval_con_inv hpt with ⟨tvs, htvs, hteq⟩; rw [evalList_nil_inv htvs] at hteq; injection hteq with hteq'; subst hteq'
      injection hpeq with hw
      exact ⟨"axiom", hk, Or.inl ⟨rfl, kvs, vn_j, vus_j, vty_j, vuns_j, vname, vty, Val.con "True" [], us,
        hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfuns, hduns, Or.inl ⟨rfl, hw⟩⟩⟩
    | conMiss _ _ _ _ _ _ _ _ hmif2 =>
      cases hmif2 with
      | conMiss _ _ _ _ _ _ _ _ hmif3 => exact absurd hmif3 matchClause_nil_false
      | conHit _ _ _ _ _ _ fa2 _ hfe2 hfl2 hbf =>
        rw [vargs_nil_of_len0 hfl2] at hfe2; subst hfe2
        rcases eval_global_inv hbf with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
        rw [hp.l_rd_plain] at hplook; injection hplook with hpd; subst hpd
        rcases evalList_6_inv hpvs with ⟨p1, p2, p3, p4, p5, p6, rfl, hp1, hp2, hp3, hp4, hp5, hp6⟩
        rcases eval_con_inv hp1 with ⟨k1, hk1, hr1⟩; rw [evalList_nil_inv hk1] at hr1; injection hr1 with hk1'; subst hk1'
        cases eval_var_eq hp2 rfl; cases eval_var_eq hp3 rfl; cases eval_var_eq hp4 rfl
        rcases eval_con_inv hp5 with ⟨k5, hk5, hr5⟩; rw [evalList_nil_inv hk5] at hr5; injection hr5 with hk5'; subst hk5'
        rcases eval_con_inv hp6 with ⟨k6, hk6, hr6⟩; rw [evalList_nil_inv hk6] at hr6; injection hr6 with hk6'; subst hk6'
        have hw := eval_rd_plain_eq _ vname (encodeList us) vty _ _ w hpbody
        exact ⟨"axiom", hk, Or.inl ⟨rfl, kvs, vn_j, vus_j, vty_j, vuns_j, vname, vty, Val.con "False" [], us,
          hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfuns, hduns, Or.inr ⟨rfl, hw⟩⟩⟩
  | conMiss _ _ _ _ _ _ _ _ hm1' =>
    cases hm1' with
    | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
    | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
      -- 2. def
      rcases eval_matchE_inv hb1f with ⟨_, hv2, hm2⟩
      cases hm2 with
      | conHit _ _ _ _ _ _ ta _ hte htl hb =>
        rw [vargs_nil_of_len0 htl] at hte; subst hte
        have hk := eval_equal_var_str_true_inv "def" rfl hv2
        rcases eval_letE_inv hb with ⟨vf, hvf, hl2⟩
        rcases eval_rd_object_str_inv hp (keys := ["name", "levelParams", "type", "value", "hints", "safety", "all"])
          rfl rfl hvf with ⟨kvs, rfl, hobj⟩
        rcases eval_letE_inv hl2 with ⟨vname, hvname, hl3⟩
        rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href hvname with ⟨vn_j, hfn, hdn⟩
        rcases eval_letE_inv hl3 with ⟨vus, hvus, hl4⟩
        rcases eval_field_names_den hp "levelParams" rfl rfl rfl hst href hvus with ⟨vus_j, us, hfus, rfl, hdus⟩
        rcases eval_letE_inv hl4 with ⟨vty, hvty, hl5⟩
        rcases eval_field_expr_ref_den hp "type" rfl rfl rfl hst href hvty with ⟨vty_j, hfty, hdty⟩
        rcases eval_letE_inv hl5 with ⟨vval, hvval, hl6⟩
        rcases eval_field_expr_ref_den hp "value" rfl rfl rfl hst href hvval with ⟨vval_j, hfval, hdval⟩
        rcases eval_letE_inv hl6 with ⟨vhint, hvhint, hl7⟩
        rcases eval_global_inv hvhint with ⟨h5vs, h5d, hh5vs, hh5l, _, hh5b⟩
        rw [hp.l_rd_hints] at hh5l; injection hh5l with hh5d'; subst hh5d'
        rcases evalList_2_inv hh5vs with ⟨gn5, gv5, rfl, hgn5, hgv5⟩; cases eval_var_eq hgn5 rfl
        have hfhint := eval_rd_get_str_inv hp (k := "hints") rfl hgv5
        have hdhint := eval_rd_hints_den hp hh5b
        rcases eval_letE_inv hl7 with ⟨vsafe, hvsafe, hl8⟩
        rcases eval_global_inv hvsafe with ⟨h6vs, h6d, hh6vs, hh6l, _, hh6b⟩
        rw [hp.l_rd_safety] at hh6l; injection hh6l with hh6d'; subst hh6d'
        rcases evalList_2_inv hh6vs with ⟨gn6, gv6, rfl, hgn6, hgv6⟩; cases eval_var_eq hgn6 rfl
        have hfsafe := eval_rd_get_str_inv hp (k := "safety") rfl hgv6
        have hdsafe := eval_rd_safety_den hp hh6b
        rcases eval_letE_inv hl8 with ⟨vall, hvall, hif⟩
        rcases eval_field_names_den hp "all" rfl rfl rfl hst href hvall with ⟨vall_j, all, hfall, rfl, hdall⟩
        rcases eval_matchE_inv hif with ⟨vsf, hvsf, hmif⟩; cases eval_var_eq hvsf rfl
        cases hmif with
        | conHit _ _ _ _ _ _ ta2 _ hte2 htl2 hbt =>
          rw [vargs_nil_of_len0 htl2] at hte2; subst hte2
          rcases eval_global_inv hbt with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
          rw [hp.l_rd_plain] at hplook; injection hplook with hpd; subst hpd
          rcases evalList_6_inv hpvs with ⟨p1, p2, p3, p4, p5, p6, rfl, hp1, hp2, hp3, hp4, hp5, hp6⟩
          rcases eval_con_inv hp1 with ⟨k1, hk1, hr1⟩; rw [evalList_nil_inv hk1] at hr1; injection hr1 with hk1'; subst hk1'
          cases eval_var_eq hp2 rfl; cases eval_var_eq hp3 rfl; cases eval_var_eq hp4 rfl
          rcases eval_con_inv hp5 with ⟨s5, hs5, hr5⟩
          rcases evalList_1_inv hs5 with ⟨sv, rfl, hsv⟩; cases eval_var_eq hsv rfl
          injection hr5 with hp5_eq; subst hp5_eq
          cases eval_var_eq hp6 rfl
          have hw := eval_rd_plain_eq _ vname (encodeList us) vty _ vhint w hpbody
          exact ⟨"def", hk, Or.inr (Or.inl ⟨rfl, kvs, vn_j, vus_j, vty_j, vval_j, gv5, gv6, vall_j,
            vname, vty, vval, vhint, Val.con "True" [], us, all,
            hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfval, hdval, hfhint, hdhint, hfsafe, hdsafe, hfall, hdall,
            Or.inl ⟨rfl, hw⟩⟩)⟩
        | conMiss _ _ _ _ _ _ _ _ hmif2 =>
          cases hmif2 with
          | conMiss _ _ _ _ _ _ _ _ hmif3 => exact absurd hmif3 matchClause_nil_false
          | conHit _ _ _ _ _ _ fa2 _ hfe2 hfl2 hbf =>
            rw [vargs_nil_of_len0 hfl2] at hfe2; subst hfe2
            rcases eval_con_inv hbf with ⟨pvs, hpvs, hpeq⟩
            rcases evalList_2_inv hpvs with ⟨pn, pt, rfl, hpn, hpt⟩
            rcases eval_con_inv hpn with ⟨lvs, hlvs, hleq⟩
            rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2'⟩
            cases eval_var_eq hl1 rfl
            have hl2'' := eval_nil_inv hl2'; subst hl2''
            injection hleq with hpn_eq; subst hpn_eq
            rcases eval_con_inv hpt with ⟨tvs, htvs, hteq⟩; rw [evalList_nil_inv htvs] at hteq; injection hteq with hteq'; subst hteq'
            injection hpeq with hw
            exact ⟨"def", hk, Or.inr (Or.inl ⟨rfl, kvs, vn_j, vus_j, vty_j, vval_j, gv5, gv6, vall_j,
              vname, vty, vval, vhint, Val.con "False" [], us, all,
              hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfval, hdval, hfhint, hdhint, hfsafe, hdsafe, hfall, hdall,
              Or.inr ⟨rfl, hw⟩⟩)⟩
      | conMiss _ _ _ _ _ _ _ _ hm2' =>
        cases hm2' with
        | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
        | conHit _ _ _ _ _ _ _ _ _ _ hb2f =>
          -- 3. thm
          rcases eval_matchE_inv hb2f with ⟨_, hv3, hm3⟩
          cases hm3 with
          | conHit _ _ _ _ _ _ ta _ hte htl hb =>
            rw [vargs_nil_of_len0 htl] at hte; subst hte
            have hk := eval_equal_var_str_true_inv "thm" rfl hv3
            rcases eval_letE_inv hb with ⟨vf, hvf, hl2⟩
            rcases eval_rd_object_str_inv hp (keys := ["name", "levelParams", "type", "value", "all"])
              rfl rfl hvf with ⟨kvs, rfl, hobj⟩
            rcases eval_letE_inv hl2 with ⟨vname, hvname, hl3⟩
            rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href hvname with ⟨vn_j, hfn, hdn⟩
            rcases eval_letE_inv hl3 with ⟨vus, hvus, hl4⟩
            rcases eval_field_names_den hp "levelParams" rfl rfl rfl hst href hvus with ⟨vus_j, us, hfus, rfl, hdus⟩
            rcases eval_letE_inv hl4 with ⟨vty, hvty, hl5⟩
            rcases eval_field_expr_ref_den hp "type" rfl rfl rfl hst href hvty with ⟨vty_j, hfty, hdty⟩
            rcases eval_letE_inv hl5 with ⟨vval, hvval, hl6⟩
            rcases eval_field_expr_ref_den hp "value" rfl rfl rfl hst href hvval with ⟨vval_j, hfval, hdval⟩
            rcases eval_letE_inv hl6 with ⟨vall, hvall, hpl⟩
            rcases eval_field_names_den hp "all" rfl rfl rfl hst href hvall with ⟨vall_j, all, hfall, rfl, hdall⟩
            rcases eval_global_inv hpl with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
            rw [hp.l_rd_plain] at hplook; injection hplook with hpd; subst hpd
            rcases evalList_6_inv hpvs with ⟨p1, p2, p3, p4, p5, p6, rfl, hp1, hp2, hp3, hp4, hp5, hp6⟩
            rcases eval_con_inv hp1 with ⟨k1, hk1, hr1⟩; rw [evalList_nil_inv hk1] at hr1; injection hr1 with hk1'; subst hk1'
            cases eval_var_eq hp2 rfl; cases eval_var_eq hp3 rfl; cases eval_var_eq hp4 rfl
            rcases eval_con_inv hp5 with ⟨s5, hs5, hr5⟩
            rcases evalList_1_inv hs5 with ⟨sv, rfl, hsv⟩; cases eval_var_eq hsv rfl
            injection hr5 with hp5_eq; subst hp5_eq
            rcases eval_con_inv hp6 with ⟨k6, hk6, hr6⟩; rw [evalList_nil_inv hk6] at hr6; injection hr6 with hk6'; subst hk6'
            have hw := eval_rd_plain_eq _ vname (encodeList us) vty _ _ w hpbody
            exact ⟨"thm", hk, Or.inr (Or.inr (Or.inl ⟨rfl, kvs, vn_j, vus_j, vty_j, vval_j, vall_j,
              vname, vty, vval, us, all,
              hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfval, hdval, hfall, hdall, hw⟩))⟩
          | conMiss _ _ _ _ _ _ _ _ hm3' =>
            cases hm3' with
            | conMiss _ _ _ _ _ _ _ _ hm3'' => exact absurd hm3'' matchClause_nil_false
            | conHit _ _ _ _ _ _ _ _ _ _ hb3f =>
              -- 4. opaque
              rcases eval_matchE_inv hb3f with ⟨_, hv4, hm4⟩
              cases hm4 with
              | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                rw [vargs_nil_of_len0 htl] at hte; subst hte
                have hk := eval_equal_var_str_true_inv "opaque" rfl hv4
                rcases eval_letE_inv hb with ⟨vf, hvf, hl2⟩
                rcases eval_rd_object_str_inv hp (keys := ["name", "levelParams", "type", "value", "isUnsafe", "all"])
                  rfl rfl hvf with ⟨kvs, rfl, hobj⟩
                rcases eval_letE_inv hl2 with ⟨vname, hvname, hl3⟩
                rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href hvname with ⟨vn_j, hfn, hdn⟩
                rcases eval_letE_inv hl3 with ⟨vus, hvus, hl4⟩
                rcases eval_field_names_den hp "levelParams" rfl rfl rfl hst href hvus with ⟨vus_j, us, hfus, rfl, hdus⟩
                rcases eval_letE_inv hl4 with ⟨vty, hvty, hl5⟩
                rcases eval_field_expr_ref_den hp "type" rfl rfl rfl hst href hvty with ⟨vty_j, hfty, hdty⟩
                rcases eval_letE_inv hl5 with ⟨vval, hvval, hl6⟩
                rcases eval_field_expr_ref_den hp "value" rfl rfl rfl hst href hvval with ⟨vval_j, hfval, hdval⟩
                rcases eval_letE_inv hl6 with ⟨vuns, hvuns, hl7⟩
                rcases eval_field_bool_den hp "isUnsafe" rfl rfl hvuns with ⟨vuns_j, hfuns, hduns⟩
                rcases eval_letE_inv hl7 with ⟨vall, hvall, hif⟩
                rcases eval_field_names_den hp "all" rfl rfl rfl hst href hvall with ⟨vall_j, all, hfall, rfl, hdall⟩
                rcases eval_matchE_inv hif with ⟨vu, hvu, hmif⟩; cases eval_var_eq hvu rfl
                cases hmif with
                | conHit _ _ _ _ _ _ ta2 _ hte2 htl2 hbt =>
                  rw [vargs_nil_of_len0 htl2] at hte2; subst hte2
                  rcases eval_con_inv hbt with ⟨pvs, hpvs, hpeq⟩
                  rcases evalList_2_inv hpvs with ⟨pn, pt, rfl, hpn, hpt⟩
                  rcases eval_con_inv hpn with ⟨lvs, hlvs, hleq⟩
                  rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2'⟩
                  cases eval_var_eq hl1 rfl
                  have hl2'' := eval_nil_inv hl2'; subst hl2''
                  injection hleq with hpn_eq; subst hpn_eq
                  rcases eval_con_inv hpt with ⟨tvs, htvs, hteq⟩; rw [evalList_nil_inv htvs] at hteq; injection hteq with hteq'; subst hteq'
                  injection hpeq with hw
                  exact ⟨"opaque", hk, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, kvs, vn_j, vus_j, vty_j, vval_j, vuns_j, vall_j,
                    vname, vty, vval, Val.con "True" [], us, all,
                    hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfval, hdval, hfuns, hduns, hfall, hdall,
                    Or.inl ⟨rfl, hw⟩⟩)))⟩
                | conMiss _ _ _ _ _ _ _ _ hmif2 =>
                  cases hmif2 with
                  | conMiss _ _ _ _ _ _ _ _ hmif3 => exact absurd hmif3 matchClause_nil_false
                  | conHit _ _ _ _ _ _ fa2 _ hfe2 hfl2 hbf =>
                    rw [vargs_nil_of_len0 hfl2] at hfe2; subst hfe2
                    rcases eval_global_inv hbf with ⟨pvs, pd, hpvs, hplook, _, hpbody⟩
                    rw [hp.l_rd_plain] at hplook; injection hplook with hpd; subst hpd
                    rcases evalList_6_inv hpvs with ⟨p1, p2, p3, p4, p5, p6, rfl, hp1, hp2, hp3, hp4, hp5, hp6⟩
                    rcases eval_con_inv hp1 with ⟨k1, hk1, hr1⟩; rw [evalList_nil_inv hk1] at hr1; injection hr1 with hk1'; subst hk1'
                    cases eval_var_eq hp2 rfl; cases eval_var_eq hp3 rfl; cases eval_var_eq hp4 rfl
                    rcases eval_con_inv hp5 with ⟨s5, hs5, hr5⟩
                    rcases evalList_1_inv hs5 with ⟨sv, rfl, hsv⟩; cases eval_var_eq hsv rfl
                    injection hr5 with hp5_eq; subst hp5_eq
                    rcases eval_con_inv hp6 with ⟨k6, hk6, hr6⟩; rw [evalList_nil_inv hk6] at hr6; injection hr6 with hk6'; subst hk6'
                    have hw := eval_rd_plain_eq _ vname (encodeList us) vty _ _ w hpbody
                    exact ⟨"opaque", hk, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, kvs, vn_j, vus_j, vty_j, vval_j, vuns_j, vall_j,
                      vname, vty, vval, Val.con "False" [], us, all,
                      hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfval, hdval, hfuns, hduns, hfall, hdall,
                      Or.inr ⟨rfl, hw⟩⟩)))⟩
              | conMiss _ _ _ _ _ _ _ _ hm4' =>
                cases hm4' with
                | conMiss _ _ _ _ _ _ _ _ hm4'' => exact absurd hm4'' matchClause_nil_false
                | conHit _ _ _ _ _ _ _ _ _ _ hb4f =>
                  -- 5. quot
                  rcases eval_matchE_inv hb4f with ⟨_, hv5, hm5⟩
                  cases hm5 with
                  | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                    rw [vargs_nil_of_len0 htl] at hte; subst hte
                    have hk := eval_equal_var_str_true_inv "quot" rfl hv5
                    rcases eval_letE_inv hb with ⟨vf, hvf, hl2⟩
                    rcases eval_rd_object_str_inv hp (keys := ["name", "levelParams", "type", "kind"])
                      rfl rfl hvf with ⟨kvs, rfl, hobj⟩
                    rcases eval_letE_inv hl2 with ⟨vname, hvname, hl3⟩
                    rcases eval_field_name_ref_den hp "name" rfl rfl rfl hst href hvname with ⟨vn_j, hfn, hdn⟩
                    rcases eval_letE_inv hl3 with ⟨vus, hvus, hl4⟩
                    rcases eval_field_names_den hp "levelParams" rfl rfl rfl hst href hvus with ⟨vus_j, us, hfus, rfl, hdus⟩
                    rcases eval_letE_inv hl4 with ⟨vty, hvty, hl5⟩
                    rcases eval_field_expr_ref_den hp "type" rfl rfl rfl hst href hvty with ⟨vty_j, hfty, hdty⟩
                    rcases eval_letE_inv hl5 with ⟨vq, hvq, hchk⟩
                    rcases eval_global_inv hvq with ⟨qvs, qd, hqvs, hqlook, _, hqbody⟩
                    rw [hp.l_rd_quot_kind] at hqlook; injection hqlook with hqd; subst hqd
                    rcases evalList_2_inv hqvs with ⟨gnq, gvq, rfl, hgnq, hgvq⟩; cases eval_var_eq hgnq rfl
                    have hfq := eval_rd_get_str_inv hp (k := "kind") rfl hgvq
                    have hdq := eval_rd_quot_kind_den hp hqbody
                    rcases eval_con_inv hchk with ⟨cvs, hcvs, hceq⟩
                    rcases evalList_3_inv hcvs with ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
                    cases eval_var_eq hc1 rfl
                    rcases eval_con_inv hc2 with ⟨lvs, hlvs, hleq⟩
                    rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2'⟩
                    cases eval_var_eq hl1 rfl
                    have hl2'' := eval_nil_inv hl2'; subst hl2''
                    injection hleq with hc2_eq; subst hc2_eq
                    rcases eval_con_inv hc3 with ⟨qvs2, hqvs2, hqeq⟩
                    rcases evalList_4_inv hqvs2 with ⟨q1, q2, q3, q4, rfl, hq1, hq2, hq3, hq4⟩
                    cases eval_var_eq hq1 rfl; cases eval_var_eq hq2 rfl
                    cases eval_var_eq hq3 rfl; cases eval_var_eq hq4 rfl
                    injection hqeq with hc3_eq; subst hc3_eq
                    injection hceq with hw
                    exact ⟨"quot", hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, kvs, vn_j, vus_j, vty_j, gvq,
                      vname, vty, vq, us, hobj, hfn, hdn, hfus, hdus, hfty, hdty, hfq, hdq, hw⟩))))⟩
                  | conMiss _ _ _ _ _ _ _ _ hm5' =>
                    cases hm5' with
                    | conMiss _ _ _ _ _ _ _ _ hm5'' => exact absurd hm5'' matchClause_nil_false
                    | conHit _ _ _ _ _ _ _ _ _ _ hb5f =>
                      -- 6. inductive
                      rcases eval_matchE_inv hb5f with ⟨_, hv6, hm6⟩
                      cases hm6 with
                      | conHit _ _ _ _ _ _ ta _ hte htl hb =>
                        rw [vargs_nil_of_len0 htl] at hte; subst hte
                        have hk := eval_equal_var_str_true_inv "inductive" rfl hv6
                        rcases eval_global_inv hb with ⟨ivs, id, hivs, hilook, _, hibody⟩
                        rw [hp.l_rd_inductive] at hilook; injection hilook with hid; subst hid
                        rcases evalList_3_inv hivs with ⟨gn, gst, gv, rfl, hgn, hgst, hgv⟩
                        cases eval_var_eq hgn rfl; cases eval_var_eq hgst rfl; cases eval_var_eq hgv rfl
                        exact ⟨"inductive", hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
                          eval_rd_inductive_den hp hst href hibody⟩))))⟩
                      | conMiss _ _ _ _ _ _ _ _ hm6' =>
                        cases hm6' with
                        | conMiss _ _ _ _ _ _ _ _ hm6'' => exact absurd hm6'' matchClause_nil_false
                        | conHit _ _ _ _ _ _ _ _ _ _ hb6f =>
                          exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hb6f)

private theorem eval_rd_other_field_inv {p : Prog} (hp : ReadProg p) :
    ∀ (kvs : List (Val × Val)) (key w : Val),
    Eval p [("fields", encodeFields kvs), ("key", key)] fn_rd_other_field.body (Result.val w) →
    ∃ k v, w = Val.con "JField" [k, v] ∧ (k, v) ∈ kvs ∧ k ≠ key
  | [], _, _, h => by
    rcases eval_matchE_inv h with ⟨vf, hvf, hm⟩; cases eval_var_eq hvf rfl
    exact absurd (matchClause_con_miss (by decide) hm) matchClause_nil_false
  | (k, v) :: rest, key, w, h => by
    rcases eval_matchE_inv h with ⟨vf, hvf, hm⟩; cases eval_var_eq hvf rfl
    have hb := matchClause_con_hit (vargs := [Val.con "JField" [k, v], encodeFields rest]) rfl hm
    rcases eval_matchE_inv hb with ⟨vf1, hvf1, hmf⟩; cases eval_var_eq hvf1 rfl
    have hbf := matchClause_con_hit (vargs := [k, v]) rfl hmf
    rcases eval_matchE_inv hbf with ⟨veq, hveq, hmeq⟩
    rcases eval_equal_inv hveq with ⟨v1, v2, b, h1, h2, rfl, _, hf⟩
    cases eval_var_eq h1 rfl; cases eval_var_eq h2 rfl
    cases b with
    | true =>
      have hbt := matchClause_con_hit rfl hmeq
      rcases eval_global_inv hbt with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_other_field] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨gr, gk, rfl, hgr, hgk⟩
      cases eval_var_eq hgr rfl; cases eval_var_eq hgk rfl
      rcases eval_rd_other_field_inv hp rest key w hgbody with ⟨k', v', hw, hmem, hne⟩
      exact ⟨k', v', hw, List.mem_cons_of_mem _ hmem, hne⟩
    | false =>
      have hbf2 := matchClause_con_hit rfl (matchClause_con_miss (by decide) hmeq)
      cases eval_var_eq hbf2 rfl
      exact ⟨k, v, rfl, List.mem_cons_self .., hf rfl⟩

private theorem eval_rd_index_record_den {p : Prog} (hp : ReadProg p)
    {lineNo key st st' : Val} {kvs : List (Val × Val)} {dst : DeclReadState}
    (hkey : key = encodeStr "in" ∨ key = encodeStr "il" ∨ key = encodeStr "ie")
    (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("fields", encodeFields kvs), ("key", key), ("st", st)]
      fn_rd_index_record.body (Result.val st')) :
    ∃ dst', DenotesLine dst dst' (Val.con "JObj" [encodeFields kvs]) ∧ StateRefines hp st' dst' := by
  rcases eval_matchE_inv h with ⟨vcond, hvcond, hm⟩
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm' =>
    cases hm' with
    | conHit _ _ _ _ _ _ _ _ _ _ hbf => exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hbf)
    | conMiss _ _ _ _ _ _ _ _ hm'' => exact absurd hm'' matchClause_nil_false
  | conHit _ _ _ _ _ _ ta _ hte htl hbt =>
    rw [vargs_nil_of_len0 htl] at hte; subst hte
    -- kvs.length = 2
    rcases eval_int_eq_true_inv hvcond with ⟨lf, l2, hlf, hl2, hleq⟩
    cases eval_int_eq hl2
    rcases eval_global_inv hlf with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [hp.l_length] at hllook; injection hllook with hld; subst hld
    rcases evalList_1_inv hlvs with ⟨gf, rfl, hgf⟩; cases eval_var_eq hgf rfl
    rcases eval_length_inv hp.l_length _ _ hlbody with ⟨fxs, hfxs_eq, hlf_eq⟩
    have hfxs_eq' := encodeList_injective hfxs_eq; subst hfxs_eq'
    injection hlf_eq with hlf_eq'
    have hlen2 : kvs.length = 2 := by rw [List.length_map] at hlf_eq'; omega
    -- index = rd-get fields key
    rcases eval_letE_inv hbt with ⟨vidx, hvidx, hl2'⟩
    have hidx_mem : (key, vidx) ∈ kvs := by
      rcases eval_global_inv hvidx with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [hp.l_rd_get] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_2_inv hgvs with ⟨gf', gk', rfl, hgf', hgk'⟩
      cases eval_var_eq hgf' rfl; cases eval_var_eq hgk' rfl
      rcases eval_matchE_inv hgbody with ⟨vr, hvr, hmr⟩
      rcases eval_global_inv hvr with ⟨fvs, fd, hfvs, hflook, _, hfbody⟩
      rw [hp.l_rd_field] at hflook; injection hflook with hfd; subst hfd
      rcases evalList_2_inv hfvs with ⟨f1, f2, rfl, hf1, hf2⟩
      cases eval_var_eq hf1 rfl; cases eval_var_eq hf2 rfl
      rcases eval_rd_field_inv hp.l_rd_field kvs key vr hfbody with ⟨rfl, _⟩ | ⟨vv, hmem, rfl⟩
      · exact absurd (matchClause_con_miss (by decide) hmr) matchClause_nil_false
      · have hbs := matchClause_con_hit (vargs := [vv]) rfl hmr; cases eval_var_eq hbs rfl; exact hmem
    -- other = rd-other-field fields key
    rcases eval_letE_inv hl2' with ⟨vother, hvother, hmo⟩
    rcases eval_global_inv hvother with ⟨ovs, od, hovs, holook, _, hobody⟩
    rw [hp.l_rd_other_field] at holook; injection holook with hod; subst hod
    rcases evalList_2_inv hovs with ⟨of1, ok1, rfl, hof1, hok1⟩
    cases eval_var_eq hof1 rfl; cases eval_var_eq hok1 rfl
    rcases eval_rd_other_field_inv hp kvs key vother hobody with ⟨vkind, vpay, rfl, hoth_mem, _⟩
    rcases eval_matchE_inv hmo with ⟨vo, hvo, hmoth⟩; cases eval_var_eq hvo rfl
    have hbf := matchClause_con_hit (vargs := [vkind, vpay]) rfl hmoth
    rcases eval_matchE_inv hbf with ⟨vc1, hvc1, hm1⟩
    cases hm1 with
    | conHit _ _ _ _ _ _ ta1 _ hte1 htl1 hbn =>
      rw [vargs_nil_of_len0 htl1] at hte1; subst hte1
      have hkey_in := eval_equal_var_str_true_inv "in" rfl hvc1; subst hkey_in
      rcases eval_global_inv hbn with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
      rw [hp.l_rd_name_record] at hnlook; injection hnlook with hnd; subst hnd
      rcases evalList_5_inv hnvs with ⟨g1, g2, g3, g4, g5, rfl, hg1, hg2, hg3, hg4, hg5⟩
      cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg3 rfl
      cases eval_var_eq hg4 rfl; cases eval_var_eq hg5 rfl
      rcases eval_rd_name_record_den hp hst href hnbody with ⟨i, x, rfl, hfresh, hden, href'⟩
      refine ⟨{ dst with names := tableUpdate dst.names i x }, DenotesLine.nameRec dst _ i x hfresh ?_, href'⟩
      rcases hden with ⟨rfl, kvs', vpre, vstr, pre, s, hobj', hfpre, hdpre, hfstr, hdstr, hx⟩ |
                       ⟨rfl, kvs', vpre, vi, pre, num, hobj', hfpre, hdpre, hfi, hdi, hx⟩
      · exact Or.inl ⟨vpay, kvs', vpre, vstr, pre, s, ⟨kvs, rfl, hlen2, hidx_mem, hoth_mem⟩,
          hobj', hfpre, hdpre, hfstr, hdstr, hx⟩
      · exact Or.inr ⟨vpay, kvs', vpre, vi, pre, num, ⟨kvs, rfl, hlen2, hidx_mem, hoth_mem⟩,
          hobj', hfpre, hdpre, hfi, hdi, hx⟩
    | conMiss _ _ _ _ _ _ _ _ hm1' =>
      cases hm1' with
      | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
      | conHit _ _ _ _ _ _ fa1 _ hfe1 hfl1 hb1f =>
        rw [vargs_nil_of_len0 hfl1] at hfe1; subst hfe1
        rcases eval_equal_inv hvc1 with ⟨e1, e2, b1, he1, he2, hbw1, _, hne_in⟩
        cases eval_var_eq he1 rfl; have he2' := eval_exprStr "in" e2 he2; subst he2'
        have hnot_in : key ≠ encodeStr "in" := by
          cases b1 with | true => simp [boolVal] at hbw1 | false => exact hne_in rfl
        rcases eval_matchE_inv hb1f with ⟨vc2, hvc2, hm2⟩
        cases hm2 with
        | conHit _ _ _ _ _ _ ta2 _ hte2 htl2 hbl =>
          rw [vargs_nil_of_len0 htl2] at hte2; subst hte2
          have hkey_il := eval_equal_var_str_true_inv "il" rfl hvc2; subst hkey_il
          rcases eval_global_inv hbl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
          rw [hp.l_rd_level_record] at hllook; injection hllook with hld; subst hld
          rcases evalList_5_inv hlvs with ⟨g1, g2, g3, g4, g5, rfl, hg1, hg2, hg3, hg4, hg5⟩
          cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg3 rfl
          cases eval_var_eq hg4 rfl; cases eval_var_eq hg5 rfl
          rcases eval_rd_level_record_den hp hst href hlbody with ⟨i, x, rfl, hfresh, hden, href'⟩
          refine ⟨{ dst with levels := tableUpdate dst.levels i x }, DenotesLine.levelRec dst _ i x hfresh ?_, href'⟩
          rcases hden with ⟨rfl, a, hda, hx⟩ | ⟨rfl, va, vb, a, b, harr, hda, hdb, hx⟩ |
                           ⟨rfl, va, vb, a, b, harr, hda, hdb, hx⟩ | ⟨rfl, n, hdn, hx⟩
          · exact Or.inl ⟨vpay, a, ⟨kvs, rfl, hlen2, hidx_mem, hoth_mem⟩, hda, hx⟩
          · exact Or.inr (Or.inl ⟨vpay, va, vb, a, b, ⟨kvs, rfl, hlen2, hidx_mem, hoth_mem⟩, harr, hda, hdb, hx⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨vpay, va, vb, a, b, ⟨kvs, rfl, hlen2, hidx_mem, hoth_mem⟩, harr, hda, hdb, hx⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨vpay, n, ⟨kvs, rfl, hlen2, hidx_mem, hoth_mem⟩, hdn, hx⟩))
        | conMiss _ _ _ _ _ _ _ _ hm2' =>
          cases hm2' with
          | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
          | conHit _ _ _ _ _ _ fa2 _ hfe2 hfl2 hbe =>
            rw [vargs_nil_of_len0 hfl2] at hfe2; subst hfe2
            rcases eval_equal_inv hvc2 with ⟨e1, e2, b2, he1, he2, hbw2, _, hne_il⟩
            cases eval_var_eq he1 rfl; have he2' := eval_exprStr "il" e2 he2; subst he2'
            have hnot_il : key ≠ encodeStr "il" := by
              cases b2 with | true => simp [boolVal] at hbw2 | false => exact hne_il rfl
            have hkey_ie : key = encodeStr "ie" := by
              rcases hkey with h | h | h
              · exact absurd h hnot_in
              · exact absurd h hnot_il
              · exact h
            subst hkey_ie
            rcases eval_global_inv hbe with ⟨evs, ed, hevs, helook, _, hebody⟩
            rw [hp.l_rd_expr_record] at helook; injection helook with hed; subst hed
            rcases evalList_5_inv hevs with ⟨g1, g2, g3, g4, g5, rfl, hg1, hg2, hg3, hg4, hg5⟩
            cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg3 rfl
            cases eval_var_eq hg4 rfl; cases eval_var_eq hg5 rfl
            rcases eval_rd_expr_record_den hp hst href hebody with ⟨i, kstr, x, rfl, rfl, hfresh, hden, href'⟩
            exact ⟨{ dst with exprs := tableUpdate dst.exprs i x },
              DenotesLine.exprRec dst _ i x hfresh ⟨kstr, vpay, ⟨kvs, rfl, hlen2, hidx_mem, hoth_mem⟩, hden⟩, href'⟩

private theorem eval_rd_add_item_den {p : Prog} (hp : ReadProg p)
    {st item st' : Val} {dst : DeclReadState}
    (href : StateRefines hp st dst)
    (h : Eval p [("st", st), ("item", item)] fn_rd_add_item.body (Result.val st')) :
    StateRefines hp st' { dst with items := dst.items ++ [item] } := by
  rcases href with ⟨fmt, ns, ls, es, items, rfl, hns, hls, hes, hit⟩
  rcases eval_matchE_inv h with ⟨vst, hvst, hm⟩; cases eval_var_eq hvst rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hm
  rcases eval_con_inv hb with ⟨svs, hsvs, hseq⟩
  rcases evalList_5_inv hsvs with ⟨s0, s1, s2, s3, s4, rfl, hs0, hs1, hs2, hs3, hs4⟩
  cases eval_var_eq hs0 rfl; cases eval_var_eq hs1 rfl; cases eval_var_eq hs2 rfl; cases eval_var_eq hs3 rfl
  rcases eval_con_inv hs4 with ⟨cvs, hcvs, hceq⟩
  rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
  cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
  injection hceq with hs4_eq; subst hs4_eq; injection hseq with hst'_eq
  exact ⟨fmt, ns, ls, es, item :: items, hst'_eq, hns, hls, hes, by simp [List.reverse_cons, hit]⟩

private theorem eval_rd_record_den {p : Prog} (hp : ReadProg p)
    {lineNo v st st' : Val} {dst : DeclReadState}
    (hjk : JsonKeysOk v) (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("n", lineNo), ("v", v), ("st", st)] fn_rd_record.body (Result.val st')) :
    ∃ dst', DenotesLine dst dst' v ∧ StateRefines hp st' dst' := by
  rcases eval_matchE_inv h with ⟨vv, hvv, hm⟩; cases eval_var_eq hvv rfl
  cases hm with
  | conMiss _ _ _ _ _ _ _ _ hm_def =>
    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hm_def))
  | conHit _ _ _ _ _ _ oargs _ hoeq holen hbo =>
    rcases vargs_1_of_len1 holen with ⟨vf, rfl⟩; subst hoeq
    have hkvs_ex : ∃ kvs : List (Val × Val), vf = encodeFields kvs := by
      generalize hveq : Val.con "JObj" [vf] = vj at hjk
      cases hjk with
      | obj kvs _ _ => injection hveq with _ ha; injection ha with hvf; exact ⟨kvs, hvf⟩
      | arr _ _ => injection hveq with htag; exact absurd htag (by decide)
      | other _ hnotobj _ => exact absurd hveq.symm (hnotobj vf)
    rcases hkvs_ex with ⟨kvs, rfl⟩
    rcases eval_matchE_inv hbo with ⟨_, _, hm1⟩
    cases hm1 with
    | conHit _ _ _ _ _ _ _ _ _ _ hbie =>
      rcases eval_global_inv hbie with ⟨ivs, id, hivs, hilook, _, hibody⟩
      rw [hp.l_rd_index_record] at hilook; injection hilook with hid; subst hid
      rcases evalList_4_inv hivs with ⟨g1, g2, g3, g4, rfl, hg1, hg2, hg3, hg4⟩
      cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg4 rfl
      have hg3' := eval_exprStr "ie" g3 hg3; subst hg3'
      exact eval_rd_index_record_den hp (Or.inr (Or.inr rfl)) hst href hibody
    | conMiss _ _ _ _ _ _ _ _ hm1' =>
      cases hm1' with
      | conMiss _ _ _ _ _ _ _ _ hm1'' => exact absurd hm1'' matchClause_nil_false
      | conHit _ _ _ _ _ _ _ _ _ _ hb1f =>
        rcases eval_matchE_inv hb1f with ⟨_, _, hm2⟩
        cases hm2 with
        | conHit _ _ _ _ _ _ _ _ _ _ hbin =>
          rcases eval_global_inv hbin with ⟨ivs, id, hivs, hilook, _, hibody⟩
          rw [hp.l_rd_index_record] at hilook; injection hilook with hid; subst hid
          rcases evalList_4_inv hivs with ⟨g1, g2, g3, g4, rfl, hg1, hg2, hg3, hg4⟩
          cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg4 rfl
          have hg3' := eval_exprStr "in" g3 hg3; subst hg3'
          exact eval_rd_index_record_den hp (Or.inl rfl) hst href hibody
        | conMiss _ _ _ _ _ _ _ _ hm2' =>
          cases hm2' with
          | conMiss _ _ _ _ _ _ _ _ hm2'' => exact absurd hm2'' matchClause_nil_false
          | conHit _ _ _ _ _ _ _ _ _ _ hb2f =>
            rcases eval_matchE_inv hb2f with ⟨_, _, hm3⟩
            cases hm3 with
            | conHit _ _ _ _ _ _ _ _ _ _ hbil =>
              rcases eval_global_inv hbil with ⟨ivs, id, hivs, hilook, _, hibody⟩
              rw [hp.l_rd_index_record] at hilook; injection hilook with hid; subst hid
              rcases evalList_4_inv hivs with ⟨g1, g2, g3, g4, rfl, hg1, hg2, hg3, hg4⟩
              cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl; cases eval_var_eq hg4 rfl
              have hg3' := eval_exprStr "il" g3 hg3; subst hg3'
              exact eval_rd_index_record_den hp (Or.inr (Or.inl rfl)) hst href hibody
            | conMiss _ _ _ _ _ _ _ _ hm3' =>
              cases hm3' with
              | conMiss _ _ _ _ _ _ _ _ hm3'' => exact absurd hm3'' matchClause_nil_false
              | conHit _ _ _ _ _ _ _ _ _ _ hb3f =>
                rcases eval_matchE_inv hb3f with ⟨vf', hvf', hmf⟩; cases eval_var_eq hvf' rfl
                cases hmf with
                | conMiss _ _ _ _ _ _ _ _ hmf2 =>
                  cases hmf2 with
                  | conHit _ _ _ _ _ _ _ _ _ _ hbnil => exact False.elim (eval_rd_bad_val_false hp.l_rd_bad hbnil)
                  | conMiss _ _ _ _ _ _ _ _ hmf3 => exact absurd hmf3 matchClause_nil_false
                | conHit _ _ _ _ _ _ cargs _ hceq hclen hbc =>
                  rcases vargs_2_of_len2 hclen with ⟨vf1, vrest, rfl⟩
                  rcases eval_matchE_inv hbc with ⟨vr, hvr, hmr⟩; cases eval_var_eq hvr rfl
                  cases hmr with
                  | conMiss _ _ _ _ _ _ _ _ hmr_def =>
                    exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_default_inv hmr_def))
                  | conHit _ _ _ _ _ _ nargs _ hneq hnlen hbn =>
                    rw [vargs_nil_of_len0 hnlen] at hneq; subst hneq
                    rcases eval_matchE_inv hbn with ⟨vf1', hvf1', hmf1⟩; cases eval_var_eq hvf1' rfl
                    cases hmf1 with
                    | conMiss _ _ _ _ _ _ _ _ hmf1' => exact absurd hmf1' matchClause_nil_false
                    | conHit _ _ _ _ _ _ fargs _ hfeq hflen hbf1 =>
                      rcases vargs_2_of_len2 hflen with ⟨vkind, vpay, rfl⟩; subst hfeq
                      rcases eval_global_inv hbf1 with ⟨avs, ad, havs, halook, _, habody⟩
                      rw [hp.l_rd_add_item] at halook; injection halook with had; subst had
                      rcases evalList_2_inv havs with ⟨ast, ait, rfl, hast, hait⟩
                      cases eval_var_eq hast rfl
                      rcases eval_global_inv hait with ⟨dvs, dd, hdvs, hdlook, _, hdbody⟩
                      rw [hp.l_rd_decl] at hdlook; injection hdlook with hdd; subst hdd
                      rcases evalList_4_inv hdvs with ⟨g1, g2, g3, g4, rfl, hg1, hg2, hg3, hg4⟩
                      cases eval_var_eq hg1 rfl; cases eval_var_eq hg2 rfl
                      cases eval_var_eq hg3 rfl; cases eval_var_eq hg4 rfl
                      rcases eval_rd_decl_den hp hst href hdbody with ⟨kstr, rfl, hden⟩
                      have href' := eval_rd_add_item_den hp href habody
                      rw [hceq]
                      exact ⟨{ dst with items := dst.items ++ [ait] },
                        DenotesLine.declRec dst _ ait ⟨kstr, vpay, rfl, hden⟩, href'⟩

/-! ### 11. Top-level `read-header`, `read-lines`, `read-items`, `read-export` -/

private theorem eval_read_header_inv {p : Prog} (hp : ReadProg p)
    (v st0 : Val)
    (h : Eval p [("v", v)] fn_read_header.body (Result.val st0)) :
    v ≠ Val.con "JBad" [] ∧ JsonKeysOk v ∧ ValidHeader p v ∧ DenotesHeader v ∧
      StateOk hp st0 ∧ StateRefines hp st0 initDeclState := by
  rcases eval_letE_inv h with ⟨vok, hvok, hbody⟩
  rcases eval_global_inv hvok with ⟨hvs, hd, hhvs, hhlook, _, hhbody⟩
  rw [hp.l_rd_header] at hhlook; injection hhlook with hhd; subst hhd
  rcases evalList_1_inv hhvs with ⟨vj, rfl, hvj⟩
  rcases eval_global_inv hvj with ⟨jvs, jd, hjvs, hjlook, _, hjbody⟩
  rw [hp.l_rd_json] at hjlook; injection hjlook with hjd; subst hjd
  rcases evalList_2_inv hjvs with ⟨j1, jv, rfl, _, hjv⟩
  cases eval_var_eq hjv rfl
  rcases eval_rd_json_val_inv hp.l_rd_bad hp.l_json_keys_ok_p hp.l_json_fields_ok_p
    hp.l_json_items_ok_p hp.l_field_keys hp.l_distinct_p hp.l_member_p hp.l_not j1 v vj hjbody with
    ⟨rfl, hnotbad, hjk⟩
  rcases eval_rd_header_val_inv hp vj vok hhbody with ⟨hwfmt, hvh⟩
  have hdh := validHeader_denotes hp hjk hvh
  -- Initial state: RdState fmt (tree-insert Leaf (rd-key 0) Anon) (tree-insert Leaf (rd-key 0) Zero) Leaf Nil
  rcases eval_con_inv hbody with ⟨svs, hsvs, hseq⟩
  rcases evalList_5_inv hsvs with ⟨fmt0, ns0, ls0, es0, it0, rfl, hfmt0, hns0, hls0, hes0, hit0⟩
  cases eval_var_eq hfmt0 rfl
  -- ns0
  rcases eval_global_inv hns0 with ⟨nvs, nd, hnvs, hnlook, _, hnbody⟩
  rw [hp.l_tree_insert] at hnlook; injection hnlook with hnd; subst hnd
  rcases evalList_3_inv hnvs with ⟨nl, nk, na, rfl, hnl, hnk, hna⟩
  rcases eval_con_inv hnl with ⟨l1, hl1, hr1⟩; rw [evalList_nil_inv hl1] at hr1; injection hr1 with hl1'; subst hl1'
  rcases eval_global_inv hnk with ⟨k1vs, k1d, hk1vs, hk1look, _, hk1body⟩
  rw [hp.l_rd_key] at hk1look; injection hk1look with hk1d'; subst hk1d'
  rcases evalList_1_inv hk1vs with ⟨kz, rfl, hkz⟩
  have hkz' := eval_int_inv hkz; injection hkz' with hkz''; subst hkz''
  have hk1eq := eval_rd_key_inv hk1body; subst hk1eq
  rcases eval_con_inv hna with ⟨a1, ha1, hra1⟩; rw [evalList_nil_inv ha1] at hra1; injection hra1 with ha1'; subst ha1'
  rcases hp.tree_insert_sound _ 0 _ ns0 hp.leaf_ok (by omega) (hp.leaf_map 0) hnbody with ⟨hns_ok, hns_0, hns_oth⟩
  -- ls0
  rcases eval_global_inv hls0 with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [hp.l_tree_insert] at hllook; injection hllook with hld; subst hld
  rcases evalList_3_inv hlvs with ⟨ll, lk, lz, rfl, hll, hlk, hlz⟩
  rcases eval_con_inv hll with ⟨l2, hl2, hr2⟩; rw [evalList_nil_inv hl2] at hr2; injection hr2 with hl2'; subst hl2'
  rcases eval_global_inv hlk with ⟨k2vs, k2d, hk2vs, hk2look, _, hk2body⟩
  rw [hp.l_rd_key] at hk2look; injection hk2look with hk2d'; subst hk2d'
  rcases evalList_1_inv hk2vs with ⟨kz2, rfl, hkz2⟩
  have hkz2' := eval_int_inv hkz2; injection hkz2' with hkz2''; subst hkz2''
  have hk2eq := eval_rd_key_inv hk2body; subst hk2eq
  rcases eval_con_inv hlz with ⟨z1, hz1, hrz1⟩; rw [evalList_nil_inv hz1] at hrz1; injection hrz1 with hz1'; subst hz1'
  rcases hp.tree_insert_sound _ 0 _ ls0 hp.leaf_ok (by omega) (hp.leaf_map 0) hlbody with ⟨hls_ok, hls_0, hls_oth⟩
  -- es0 = Leaf, it0 = Nil
  rcases eval_con_inv hes0 with ⟨e1, he1, hre1⟩; rw [evalList_nil_inv he1] at hre1; injection hre1 with he1'; subst he1'
  rcases eval_con_inv hit0 with ⟨i1, hi1, hri1⟩; rw [evalList_nil_inv hi1] at hri1; injection hri1 with hi1'; subst hi1'
  injection hseq with hst0_eq
  refine ⟨hnotbad, hjk, hvh, hdh,
    ⟨vok, ns0, ls0, Val.con "Leaf" [], [], hst0_eq, hwfmt, ⟨hns_ok, ?_⟩, ⟨hls_ok, ?_⟩,
      ⟨hp.leaf_ok, fun i x hx => by rw [hp.leaf_map] at hx; cases hx⟩, hns_0, hls_0, by simp⟩,
    ⟨vok, ns0, ls0, Val.con "Leaf" [], [], hst0_eq, ?_, ?_, fun i => hp.leaf_map i, rfl⟩⟩
  · intro i x hx
    by_cases hi0 : i = 0
    · subst hi0; rw [hns_0] at hx; injection hx with hx'; subst hx'; exact WFName.anon
    · rw [hns_oth i hi0, hp.leaf_map] at hx; cases hx
  · intro i x hx
    by_cases hi0 : i = 0
    · subst hi0; rw [hls_0] at hx; injection hx with hx'; subst hx'; exact WFLevel.zero
    · rw [hls_oth i hi0, hp.leaf_map] at hx; cases hx
  · intro i
    by_cases hi0 : i = 0
    · subst hi0; simpa [initDeclState] using hns_0
    · have hi0' : (i : Int) ≠ 0 := by omega
      simp only [initDeclState, hi0, ite_false]; rw [hns_oth i hi0', hp.leaf_map]
  · intro i
    by_cases hi0 : i = 0
    · subst hi0; simpa [initDeclState] using hls_0
    · have hi0' : (i : Int) ≠ 0 := by omega
      simp only [initDeclState, hi0, ite_false]; rw [hls_oth i hi0', hp.leaf_map]

private theorem eval_read_lines_inv {p : Prog} (hp : ReadProg p) :
    ∀ (lines : List Val) (n : Int) (st st' : Val) (dst : DeclReadState),
    StateOk hp st → StateRefines hp st dst →
    Eval p [("lines", encodeList lines), ("n", Val.int n), ("st", st)] fn_read_lines.body (Result.val st') →
    (∀ v ∈ lines, v ≠ Val.con "JBad" [] ∧ JsonKeysOk v) ∧ StateOk hp st' ∧
      ∃ dst', DenotesLines dst lines dst' ∧ StateRefines hp st' dst'
  | [], _, st, st', dst, hst, href, h => by
    rcases eval_matchE_inv h with ⟨vl, hvl, hm⟩; cases eval_var_eq hvl rfl
    have hb := matchClause_con_hit rfl hm
    cases eval_var_eq hb rfl
    exact ⟨by simp, hst, dst, DenotesLines.nil dst, href⟩
  | v :: rest, n, st, st', dst, hst, href, h => by
    rcases eval_matchE_inv h with ⟨vl, hvl, hm⟩; cases eval_var_eq hvl rfl
    have hb := matchClause_con_hit (vargs := [v, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
    rcases eval_global_inv hb with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
    rw [hp.l_read_lines] at hglook; injection hglook with hgd; subst hgd
    rcases evalList_3_inv hgvs with ⟨gr, gn1, gst1, rfl, hgr, hgn1, hgst1⟩
    cases eval_var_eq hgr rfl
    rcases eval_prim_inv hgn1 with ⟨pvs, hpvs, hprim⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    cases eval_var_eq hp1 rfl
    have hp2' := eval_int_inv hp2; injection hp2' with hp2''; subst hp2''
    simp only [evalPrim] at hprim; injection hprim with hgn1_eq; subst hgn1_eq
    rcases eval_global_inv hgst1 with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
    rw [hp.l_rd_record] at hrlook; injection hrlook with hrd; subst hrd
    rcases evalList_3_inv hrvs with ⟨rn, rj, rst, rfl, hrn, hrj, hrst⟩
    cases eval_var_eq hrn rfl; cases eval_var_eq hrst rfl
    rcases eval_global_inv hrj with ⟨jvs, jd, hjvs, hjlook, _, hjbody⟩
    rw [hp.l_rd_json] at hjlook; injection hjlook with hjd; subst hjd
    rcases evalList_2_inv hjvs with ⟨jn, jv, rfl, hjn, hjv⟩
    cases eval_var_eq hjn rfl; cases eval_var_eq hjv rfl
    rcases eval_rd_json_val_inv hp.l_rd_bad hp.l_json_keys_ok_p hp.l_json_fields_ok_p
      hp.l_json_items_ok_p hp.l_field_keys hp.l_distinct_p hp.l_member_p hp.l_not
      (Val.int n) v rj hjbody with ⟨rfl, hnotbad, hjk⟩
    have hst1 := eval_rd_record_inv hp (Val.int n) rj st gst1 hst hrbody
    rcases eval_rd_record_den hp hjk hst href hrbody with ⟨dst1, hline1, href1⟩
    rcases eval_read_lines_inv hp rest (n + 1) gst1 st' dst1 hst1 href1 hgbody with
      ⟨hrest_ok, hst', dst', hlines', href'⟩
    refine ⟨fun x hx => ?_, hst', dst', DenotesLines.cons dst dst1 dst' rj rest hline1 hlines', href'⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨hnotbad, hjk⟩
    · exact hrest_ok x hmem

private theorem eval_read_items_inv {p : Prog} (hp : ReadProg p)
    (st res : Val) (dst : DeclReadState) (hst : StateOk hp st) (href : StateRefines hp st dst)
    (h : Eval p [("st", st)] fn_read_items.body (Result.val res)) :
    ∃ items : List Val, res = Val.con "Items" [encodeList items] ∧
      (∀ it ∈ items, WFInputItem it) ∧ items = dst.items := by
  rcases hst with ⟨fmt, ns, ls, es, items, rfl, _, _, _, _, _, _, hitems⟩
  rcases href with ⟨fmt', ns', ls', es', items', heq, _, _, _, hrev_dst⟩
  injection heq with _ ha; injection ha with _ hr0; injection hr0 with _ hr1; injection hr1 with _ hr2; injection hr2 with _ hr3
  injection hr3 with hit_eq _
  have hit_eq' := encodeList_injective hit_eq; subst hit_eq'
  rcases eval_matchE_inv h with ⟨vst, hvst, hm⟩; cases eval_var_eq hvst rfl
  have hb := matchClause_con_hit (vargs := [fmt, ns, ls, es, encodeList items]) rfl hm
  rcases eval_con_inv hb with ⟨ivs, hivs, hieq⟩
  rcases evalList_1_inv hivs with ⟨vrev, rfl, hvrev⟩
  rcases eval_global_inv hvrev with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [hp.l_reverse] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_1_inv hrvs with ⟨git, rfl, hgit⟩; cases eval_var_eq hgit rfl
  have hrev_eq := eval_reverse_inv hp.l_reverse_onto items vrev hrbody; subst hrev_eq
  injection hieq with hres
  exact ⟨items.reverse, hres, fun it hit => hitems it (List.mem_reverse.mp hit), hrev_dst⟩

/-- **O-READ-1 (Top-level soundness of `read-export`, RD-1..RD-13, M-1..M-7).**
    1. If `read-export` returns `Result.val res` on a list of JSON lines, then:
       - the file is non-empty (`lines = first :: rest`);
       - line 1 satisfies RD-13 (`≠ JBad`, `JsonKeysOk`), RD-1 (`{"meta": ...}`),
         and RD-2 (`format.version = "3.1.p"`);
       - every subsequent line satisfies RD-13 (`≠ JBad`, `JsonKeysOk`);
       - `res = (Items items)` where every item satisfies `WFInputItem` (ENC-1..ENC-4);
       - **`DenotesExport lines items`** holds: every name/level/expr index record and
         every declaration line in `lines` is faithfully decoded in exact file order
         according to the independent declarative specification M-1..M-7 (ruling out
         dropped, reordered, or fabricated declarations).
    2. An empty file (`lines = []`) always aborts with `(Malformed)`. -/
theorem O_READ_1_read_export_sound {p : Prog} (hp : ReadProg p) :
    (∀ (lines : List Val) (res : Val),
      Eval p [("lines", encodeList lines)] fn_read_export.body (Result.val res) →
      ∃ first rest items,
        lines = first :: rest ∧
        first ≠ Val.con "JBad" [] ∧ JsonKeysOk first ∧ ValidHeader p first ∧
        (∀ v ∈ rest, v ≠ Val.con "JBad" [] ∧ JsonKeysOk v) ∧
        res = Val.con "Items" [encodeList items] ∧
        (∀ it ∈ items, WFInputItem it) ∧
        DenotesExport lines items) ∧
    (∀ r, Eval p [("lines", encodeList [])] fn_read_export.body r →
      ∃ pv, r = Result.abort (Val.con "Malformed" []) pv) := by
  refine ⟨?_, ?_⟩
  · intro lines res h
    cases lines with
    | nil =>
      rcases eval_matchE_inv h with ⟨vl, hvl, hm⟩; cases eval_var_eq hvl rfl
      exact False.elim (eval_rd_bad_val_false hp.l_rd_bad (matchClause_con_hit rfl hm))
    | cons first rest =>
      rcases eval_matchE_inv h with ⟨vl, hvl, hm⟩; cases eval_var_eq hvl rfl
      have hb := matchClause_con_hit (vargs := [first, encodeList rest]) rfl (matchClause_con_miss (by decide) hm)
      rcases eval_global_inv hb with ⟨ivs, id, hivs, hilook, _, hibody⟩
      rw [hp.l_read_items] at hilook; injection hilook with hid; subst hid
      rcases evalList_1_inv hivs with ⟨st', rfl, hst'⟩
      rcases eval_global_inv hst' with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
      rw [hp.l_read_lines] at hllook; injection hllook with hld; subst hld
      rcases evalList_3_inv hlvs with ⟨lrest, l2, st0, rfl, hlrest, hl2, hst0⟩
      cases eval_var_eq hlrest rfl
      have hl2' := eval_int_inv hl2; injection hl2' with hl2''; subst hl2''
      rcases eval_global_inv hst0 with ⟨hvs, hd, hhvs, hhlook, _, hhbody⟩
      rw [hp.l_read_header] at hhlook; injection hhlook with hhd; subst hhd
      rcases evalList_1_inv hhvs with ⟨hf, rfl, hhf⟩; cases eval_var_eq hhf rfl
      rcases eval_read_header_inv hp first st0 hhbody with ⟨hnb, hjk, hvh, hdh, hst0_ok, hst0_ref⟩
      rcases eval_read_lines_inv hp rest 2 st0 st' initDeclState hst0_ok hst0_ref hlbody with
        ⟨hrest_ok, hst'_ok, dst_final, hlines_den, hst'_ref⟩
      rcases eval_read_items_inv hp st' res dst_final hst'_ok hst'_ref hibody with ⟨items, hres, hitems_wf, hitems_eq⟩
      exact ⟨first, rest, items, rfl, hnb, hjk, hvh, hrest_ok, hres, hitems_wf,
        ⟨first, rest, dst_final, rfl, hdh, hlines_den, hitems_eq⟩⟩
  · intro r h
    rcases eval_matchE_inv h with ⟨vl, hvl, hm⟩; cases eval_var_eq hvl rfl
    exact eval_rd_bad_abort hp.l_rd_bad (matchClause_con_hit rfl hm)

end Lean4Lisp.Proofs.O_READ_1

