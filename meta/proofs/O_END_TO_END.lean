-- meta/proofs/O_END_TO_END.lean -- End-to-end soundness composition of all 12
-- mechanised Lean 4 proof slices directly over the single unified 516-function
-- exported KC kernel AST (`build/KCModel.lean`, `Lean4Lisp.Kernel.prog`).
--
-- Composes (sorry-free, 0 warnings, standard axioms only):
--   - O-ENV-1     (`O_ENV_1.lean`:    name-compare, AVL env-lookup / env-insert / empty-env)
--   - O-LVL-1     (`O_LVL_1.lean`:    level<=, level-equiv)
--   - O-LVL-2     (`O_LVL_2.lean`:    level-instantiate, semantic substitution)
--   - O-SUB-1/2/3 (`O_SUB_3.lean`, `O_SUB_1_2.lean`: bvars-below?, instantiate, abstract, open-body)
--   - O-QUOT-1    (`O_QUOT_1.lean`:   check-quot)
--   - O-LIT-1/2   (`O_LIT_1_2.lean`:  nat/bool/str shapes, literal expansion, natop-compute/valid/step)
--   - O-READ-1    (`O_READ_1.lean`:   read-export, RD-1..RD-13, ENC-1..ENC-4)
--   - O-DECL-1    (`O_DECL_1.lean`:   check-declaration, D-FRESH, D-UPARAMS, D-CLOSED, ENC-7)
--   - O-CORE      (`O_CORE.lean`:     O-STR-1, O-RED-1, O-CONV-1, O-INF-1)
--   - O-IND       (`O_IND.lean`:      O-IND-1..O-IND-6, check-inductive)
--   - O-NEST-1    (`O_NEST_1.lean`:   nested-translate, check-nested-fresh, finish-nested, zero aux leakage)
--
-- Top-level theorem:
--   `O_END_TO_END_kernel_sound` over `Lean4Lisp.Kernel.prog` (all 516 KC functions).

import KCModel
import O_DECL_1
import O_READ_1
import O_LIT_1_2
import O_CORE
import O_IND
import O_NEST_1

namespace Lean4Lisp.Proofs.O_END_TO_END

open KC
open Lean4Lisp.Kernel

set_option maxRecDepth 8192

/-! ### 1. General `KC.Eval` metatheory: determinism & downward subprogram restriction -/

theorem eval_det {p : Prog} {env : Env} {e : Expr} {r1 r2 : Result}
    (h1 : Eval p env e r1) (h2 : Eval p env e r2) : r1 = r2 :=
  @Eval.rec p
    (fun env e r1 _ => ∀ r2, Eval p env e r2 → r1 = r2)
    (fun env es vs1 _ => ∀ vs2, EvalList p env es vs2 → vs1 = vs2)
    (fun env v cls r1 _ => ∀ r2, MatchClause p env v cls r2 → r1 = r2)
    (fun _ _ _ h2 => by cases h2; rfl)
    (fun _ _ _ hl1 _ h2 => by cases h2 with | var _ _ _ hl2 => rw [hl1] at hl2; injection hl2 with h; subst h; rfl)
    (fun _ _ _ _ _ ih _ h2 => by cases h2 with | con _ _ _ _ hl2 => rw [ih _ hl2])
    (fun _ _ _ _ h2 => by cases h2; rfl)
    (fun _ _ _ _ _ _ hp1 ih _ h2 => by cases h2 with | prim _ _ _ _ _ hl2 hp2 => rw [ih _ hl2] at hp1; rw [← hp1, hp2])
    (fun _ _ _ _ _ _ _ hlook1 _ _ ihA ihB _ h2 => by
      cases h2 with
      | global _ _ _ _ _ _ hl2 hlook2 _ hb2 =>
        rw [hlook1] at hlook2; injection hlook2 with hd; subst hd
        rw [ihA _ hl2] at ihB; exact ihB _ hb2)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ihF ihA ihB _ h2 => by
      cases h2 with
      | call _ _ _ _ _ _ _ _ hf2 ha2 _ hb2 =>
        have hfeq := ihF _ hf2; injection hfeq with hf'; injection hf' with hp hb hc
        subst hp; subst hb; subst hc
        rw [ihA _ ha2] at ihB; exact ihB _ hb2)
    (fun _ _ _ _ _ _ _ _ ih1 ih2 _ h2 => by
      cases h2 with
      | letE _ _ _ _ _ _ h1' h2' =>
        have hv := ih1 _ h1'; injection hv with hv'; subst hv'; exact ih2 _ h2')
    (fun _ _ _ _ _ _ _ ih1 ih2 _ h2 => by
      cases h2 with
      | abort _ _ _ _ _ h1' h2' =>
        have ht := ih1 _ h1'; injection ht with ht'; subst ht'
        have hp := ih2 _ h2'; injection hp with hp'; subst hp'; rfl)
    (fun _ _ _ _ _ _ _ ihS ihM _ h2 => by
      cases h2 with
      | matchE _ _ _ _ _ hs2 hm2 =>
        have hv := ihS _ hs2; injection hv with hv'; subst hv'; exact ihM _ hm2)
    (fun _ _ h2 => by cases h2; rfl)
    (fun _ _ _ _ _ _ _ ih1 ih2 _ h2 => by
      cases h2 with
      | cons _ _ _ _ _ h1' h2' =>
        have hv := ih1 _ h1'; injection hv with hv'; subst hv'
        rw [ih2 _ h2'])
    (fun _ _ _ _ _ _ ih _ h2 => by cases h2 with | default _ _ _ _ _ hb2 => exact ih _ hb2)
    (fun _ _ _ _ _ _ _ _ heq1 hlen1 _ ih _ h2 => by
      cases h2 with
      | conHit _ _ _ _ _ _ _ _ heq2 _ hb2 =>
        rw [heq1] at heq2; injection heq2 with _ hargs; subst hargs; exact ih _ hb2
      | conMiss _ _ _ _ _ _ _ hmiss _ => exact False.elim (hmiss _ heq1 hlen1))
    (fun _ _ _ _ _ _ _ hmiss1 _ ih _ h2 => by
      cases h2 with
      | conHit _ _ _ _ _ _ _ _ heq2 hlen2 _ => exact False.elim (hmiss1 _ heq2 hlen2)
      | conMiss _ _ _ _ _ _ _ _ hm2 => exact ih _ hm2)
    env e r1 h1 r2 h2

mutual
  /-- Inductive predicate: `e` is first-order (no `Expr.call`) and every `Expr.global g`
      targets a function satisfying `S g`. (Zero `String.beq` reduction in proof terms.) -/
  inductive ExprClosedIn (S : String → Prop) : Expr → Prop where
    | int (n : Int) : ExprClosedIn S (Expr.int n)
    | var (x : String) : ExprClosedIn S (Expr.var x)
    | con (tag : String) (args : List Expr) :
        ExprListClosedIn S args → ExprClosedIn S (Expr.con tag args)
    | global (g : String) (args : List Expr) :
        S g → ExprListClosedIn S args → ExprClosedIn S (Expr.global g args)
    | prim (op : String) (args : List Expr) :
        ExprListClosedIn S args → ExprClosedIn S (Expr.prim op args)
    | lam (params : List String) (body : Expr) :
        ExprClosedIn S body → ExprClosedIn S (Expr.lam params body)
    | letE (x : String) (e1 e2 : Expr) :
        ExprClosedIn S e1 → ExprClosedIn S e2 → ExprClosedIn S (Expr.letE x e1 e2)
    | abort (te pe : Expr) :
        ExprClosedIn S te → ExprClosedIn S pe → ExprClosedIn S (Expr.abort te pe)
    | matchE (scrut : Expr) (clauses : List Clause) :
        ExprClosedIn S scrut → ClauseListClosedIn S clauses → ExprClosedIn S (Expr.matchE scrut clauses)

  inductive ExprListClosedIn (S : String → Prop) : List Expr → Prop where
    | nil : ExprListClosedIn S []
    | cons (e : Expr) (es : List Expr) :
        ExprClosedIn S e → ExprListClosedIn S es → ExprListClosedIn S (e :: es)

  inductive ClauseListClosedIn (S : String → Prop) : List Clause → Prop where
    | nil : ClauseListClosedIn S []
    | con (tag : String) (vars : List String) (body : Expr) (rest : List Clause) :
        ExprClosedIn S body → ClauseListClosedIn S rest →
        ClauseListClosedIn S (Clause.con tag vars body :: rest)
    | default (body : Expr) (rest : List Clause) :
        ExprClosedIn S body → ClauseListClosedIn S rest →
        ClauseListClosedIn S (Clause.default body :: rest)
end

/-- `S` is a call-closed first-order subprogram shared identically by `p₁` and `p₂`. -/
structure ClosedSubProg (S : String → Prop) (p₁ p₂ : Prog) : Prop where
  agree  : ∀ g, S g → lookupProg p₂ g = lookupProg p₁ g
  closed : ∀ g d, S g → lookupProg p₂ g = some d → ExprClosedIn S d.body

theorem eval_restrict {S : String → Prop} {p₁ p₂ : Prog}
    (hsub : ClosedSubProg S p₁ p₂) {env : Env} {e : Expr} {r : Result}
    (hc : ExprClosedIn S e) (h : Eval p₂ env e r) :
    Eval p₁ env e r :=
  @Eval.rec p₂
    (fun env e r _ => ExprClosedIn S e → Eval p₁ env e r)
    (fun env es vs _ => ExprListClosedIn S es → EvalList p₁ env es vs)
    (fun env v cls r _ => ClauseListClosedIn S cls → MatchClause p₁ env v cls r)
    (fun env n _ => Eval.int env n)
    (fun env x v hl _ => Eval.var env x v hl)
    (fun env tag args vs _ ih hc => by cases hc with | con _ _ ha => exact Eval.con env tag args vs (ih ha))
    (fun env params body _ => Eval.lam env params body)
    (fun env op args vs r _ hp ih hc => by cases hc with | prim _ _ ha => exact Eval.prim env op args vs r (ih ha) hp)
    (fun env g args vs d r _ hlook hlen _ ihArgs ihBody hc => by
      cases hc with
      | global _ _ hg hargs =>
        have hlook₁ : lookupProg p₁ g = some d := (hsub.agree g hg).symm.trans hlook
        have hbody : ExprClosedIn S d.body := hsub.closed g d hg hlook
        exact Eval.global env g args vs d r (ihArgs hargs) hlook₁ hlen (ihBody hbody))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc => nomatch hc)
    (fun env x e1 e2 v r _ _ ih1 ih2 hc => by
      cases hc with | letE _ _ _ h1 h2 => exact Eval.letE env x e1 e2 v r (ih1 h1) (ih2 h2))
    (fun env te pe tv pv _ _ ih1 ih2 hc => by
      cases hc with | abort _ _ h1 h2 => exact Eval.abort env te pe tv pv (ih1 h1) (ih2 h2))
    (fun env scrut clauses v r _ _ ihS ihM hc => by
      cases hc with | matchE _ _ hs hm => exact Eval.matchE env scrut clauses v r (ihS hs) (ihM hm))
    (fun env _ => EvalList.nil env)
    (fun env e es v vs _ _ ih1 ih2 hc => by
      cases hc with | cons _ _ h1 h2 => exact EvalList.cons env e es v vs (ih1 h1) (ih2 h2))
    (fun env v body rest r _ ih hc => by
      cases hc with | default _ _ hb _ => exact MatchClause.default env v body rest r (ih hb))
    (fun env v tag vars body rest vargs r heq hlen _ ih hc => by
      cases hc with | con _ _ _ _ hb _ => exact MatchClause.conHit env v tag vars body rest vargs r heq hlen (ih hb))
    (fun env v tag vars body rest r hmiss _ ih hc => by
      cases hc with | con _ _ _ _ _ hr => exact MatchClause.conMiss env v tag vars body rest r hmiss (ih hr))
    env e r h hc

/-! ### 2. Lifting `O_ENV_1`, `O_LVL_1`, `O_LVL_2`, `O_SUB_1_2`, `O_SUB_3` to `KCModel.prog` -/

/-- Inductive membership predicate for the 46-function call-closed first-order subprogram
    of `name.kc`, `level.kc`, `expr.kc`, `subst.kc`, and `env.kc`. -/
inductive BaseFn : String → Prop where
  | abstract : BaseFn "abstract"
  | abstract_at : BaseFn "abstract-at"
  | abstract_at_node : BaseFn "abstract-at-node"
  | adjoin : BaseFn "adjoin"
  | balance_factor : BaseFn "balance-factor"
  | bvar_range : BaseFn "bvar-range"
  | bvars_below_p : BaseFn "bvars-below?"
  | codepoints_compare : BaseFn "codepoints-compare"
  | covered_p : BaseFn "covered?"
  | empty_env : BaseFn "empty-env"
  | env_insert : BaseFn "env-insert"
  | env_lookup : BaseFn "env-lookup"
  | has_fvar_p : BaseFn "has-fvar?"
  | imax_rhs_params : BaseFn "imax-rhs-params"
  | insert_offset : BaseFn "insert-offset"
  | instantiate : BaseFn "instantiate"
  | instantiate_at : BaseFn "instantiate-at"
  | instantiate_at_node : BaseFn "instantiate-at-node"
  | int_compare : BaseFn "int-compare"
  | int_max : BaseFn "int-max"
  | int_lt_eq : BaseFn "int<="
  | length : BaseFn "length"
  | level_equiv : BaseFn "level-equiv"
  | level_instantiate : BaseFn "level-instantiate"
  | level_split : BaseFn "level-split"
  | level_split_limit : BaseFn "level-split-limit"
  | level_lt_eq : BaseFn "level<="
  | lookup : BaseFn "lookup"
  | make_node : BaseFn "make-node"
  | max_offset : BaseFn "max-offset"
  | member_p : BaseFn "member?"
  | merge_offsets : BaseFn "merge-offsets"
  | name_compare : BaseFn "name-compare"
  | name_rank : BaseFn "name-rank"
  | nf_max : BaseFn "nf-max"
  | nf_shift : BaseFn "nf-shift"
  | nf_lt_eq : BaseFn "nf<="
  | normal_form : BaseFn "normal-form"
  | not : BaseFn "not"
  | open_body : BaseFn "open-body"
  | rebalance : BaseFn "rebalance"
  | rotate_left : BaseFn "rotate-left"
  | rotate_right : BaseFn "rotate-right"
  | shift_offsets : BaseFn "shift-offsets"
  | tree_height : BaseFn "tree-height"
  | tree_insert : BaseFn "tree-insert"
  | tree_lookup : BaseFn "tree-lookup"
  | zero_relevant_params : BaseFn "zero-relevant-params"
  | zero_status : BaseFn "zero-status"

local macro "prove_closed" : tactic =>
  `(tactic| repeat (first
    | apply ExprClosedIn.int
    | apply ExprClosedIn.var
    | apply ExprClosedIn.con
    | apply ExprClosedIn.global
    | apply ExprClosedIn.prim
    | apply ExprClosedIn.lam
    | apply ExprClosedIn.letE
    | apply ExprClosedIn.abort
    | apply ExprClosedIn.matchE
    | apply ExprListClosedIn.nil
    | apply ExprListClosedIn.cons
    | apply ClauseListClosedIn.nil
    | apply ClauseListClosedIn.con
    | apply ClauseListClosedIn.default
    | exact BaseFn.abstract | exact BaseFn.abstract_at | exact BaseFn.abstract_at_node | exact BaseFn.adjoin
    | exact BaseFn.balance_factor | exact BaseFn.bvar_range | exact BaseFn.bvars_below_p
    | exact BaseFn.codepoints_compare | exact BaseFn.covered_p
    | exact BaseFn.empty_env | exact BaseFn.env_insert | exact BaseFn.env_lookup | exact BaseFn.has_fvar_p
    | exact BaseFn.imax_rhs_params | exact BaseFn.insert_offset
    | exact BaseFn.instantiate | exact BaseFn.instantiate_at | exact BaseFn.instantiate_at_node
    | exact BaseFn.int_compare | exact BaseFn.int_max | exact BaseFn.int_lt_eq
    | exact BaseFn.length | exact BaseFn.level_equiv | exact BaseFn.level_instantiate
    | exact BaseFn.level_split | exact BaseFn.level_split_limit | exact BaseFn.level_lt_eq
    | exact BaseFn.lookup | exact BaseFn.make_node | exact BaseFn.max_offset
    | exact BaseFn.member_p | exact BaseFn.merge_offsets | exact BaseFn.name_compare
    | exact BaseFn.name_rank | exact BaseFn.nf_max | exact BaseFn.nf_shift
    | exact BaseFn.nf_lt_eq | exact BaseFn.normal_form | exact BaseFn.not
    | exact BaseFn.open_body | exact BaseFn.rebalance | exact BaseFn.rotate_left
    | exact BaseFn.rotate_right | exact BaseFn.shift_offsets | exact BaseFn.tree_height
    | exact BaseFn.tree_insert | exact BaseFn.tree_lookup
    | exact BaseFn.zero_relevant_params | exact BaseFn.zero_status))

set_option maxHeartbeats 1000000 in
private theorem baseFns_agree :
    ∀ g, BaseFn g →
      lookupProg Lean4Lisp.Kernel.prog g = lookupProg Lean4Lisp.Kernel.Slice.prog g := by
  intro g hg
  cases hg <;> rfl

set_option maxHeartbeats 1000000 in
private theorem baseFns_closed :
    ∀ g d, BaseFn g →
      lookupProg Lean4Lisp.Kernel.prog g = some d →
      ExprClosedIn BaseFn d.body := by
  intro g d hg hl
  cases hg <;> (injection hl with hd; subst hd; prove_closed)

private theorem baseFns_closedSubProg :
    ClosedSubProg BaseFn Lean4Lisp.Kernel.Slice.prog Lean4Lisp.Kernel.prog :=
  ⟨baseFns_agree, baseFns_closed⟩

private theorem avl_to_bst : ∀ {t : O_ENV_1.MTree}, t.AVL → t.BST
  | .leaf, _ => trivial
  | .node _ _ _ _ _, ⟨hl, hr, hlt, hgt, _, _, _⟩ =>
      ⟨avl_to_bst hl, avl_to_bst hr, hlt, hgt⟩

-- Lifted O-ENV-1 theorems on `Lean4Lisp.Kernel.prog`

theorem name_compare_sound_model (a b : O_ENV_1.MName) (r : Val)
    (h : Eval prog [("a", O_ENV_1.encodeName a), ("b", O_ENV_1.encodeName b)]
      fn_name_compare.body (Result.val r)) :
    r = O_ENV_1.encodeOrd (O_ENV_1.nameCmp a b) :=
  O_ENV_1.eval_name_compare_inv a b
    (eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.name_compare rfl) h)

theorem tree_lookup_sound_model (t : O_ENV_1.MTree) (name : O_ENV_1.MName) (r : Val)
    (h : Eval prog [("t", O_ENV_1.encodeTree t), ("name", O_ENV_1.encodeName name)]
      fn_tree_lookup.body (Result.val r)) :
    r = O_ENV_1.encodeOption (t.lookup name) :=
  O_ENV_1.tree_lookup_sound t name
    (eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.tree_lookup rfl) h)

theorem tree_insert_sound_model (t : O_ENV_1.MTree) (name : O_ENV_1.MName) (c res : Val)
    (havl : t.AVL) (hfresh : t.lookup name = none)
    (h : Eval prog [("t", O_ENV_1.encodeTree t), ("name", O_ENV_1.encodeName name), ("c", c)]
      fn_tree_insert.body (Result.val res)) :
    ∃ t' : O_ENV_1.MTree,
      res = O_ENV_1.encodeTree t' ∧ t'.AVL ∧ t'.lookup name = some c ∧
      (∀ other, other ≠ name → t'.lookup other = t.lookup other) := by
  have hnot : ¬ t.hasKey name := fun hk => by
    rcases (O_ENV_1.MTree.lookup_isSome_iff_hasKey (avl_to_bst havl)).mpr hk with ⟨v, hv⟩
    rw [hfresh] at hv; cases hv
  rcases O_ENV_1.tree_insert_sound t name c havl hnot
      (eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.tree_insert rfl) h) with
    ⟨t', hres, havl', _, hlook, _, _⟩
  exact ⟨t', hres, havl', by simpa using hlook name,
         fun other hne => by simpa [hne] using hlook other⟩

theorem env_lookup_sound_model (t : O_ENV_1.MTree) (m : Val) (name : O_ENV_1.MName) (r : Val)
    (h : Eval prog [("env", O_ENV_1.encodeEnv t m), ("name", O_ENV_1.encodeName name)]
      fn_env_lookup.body (Result.val r)) :
    r = O_ENV_1.encodeOption (t.lookup name) :=
  O_QUOT_1.quotProg_KCSlice.envLookupSound t m name r
    (eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.env_lookup rfl) h)

theorem env_insert_sound_model (t : O_ENV_1.MTree) (m c env' : Val) (name : O_ENV_1.MName)
    (havl : t.AVL) (hfresh : t.lookup name = none)
    (h : Eval prog [("env", O_ENV_1.encodeEnv t m), ("name", O_ENV_1.encodeName name), ("c", c)]
      fn_env_insert.body (Result.val env')) :
    ∃ t' : O_ENV_1.MTree,
      env' = O_ENV_1.encodeEnv t' m ∧ t'.AVL ∧ t'.lookup name = some c ∧
      (∀ other, other ≠ name → t'.lookup other = t.lookup other) :=
  O_ENV_1.O_ENV_1_env_insert_sound t m c env' name havl hfresh
    (eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.env_insert rfl) h)

theorem env_insert_dup_aborts_model (t : O_ENV_1.MTree) (m c v : Val) (name : O_ENV_1.MName)
    (hbst : t.BST) (hdup : t.lookup name = some v) :
    ¬ ∃ r, Eval prog [("env", O_ENV_1.encodeEnv t m), ("name", O_ENV_1.encodeName name), ("c", c)]
      fn_env_insert.body (Result.val r) := fun ⟨r, h⟩ =>
  O_ENV_1.O_ENV_1_env_insert_dup_aborts t m c v name hbst hdup
    ⟨r, eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.env_insert rfl) h⟩

-- Lifted O-LVL-1 & O-LVL-2 theorems on `Lean4Lisp.Kernel.prog`

theorem level_leq_sound_model (a b : O_LVL_2.MLevel)
    (h : Eval prog [("a", O_LVL_2.encodeLevel a), ("b", O_LVL_2.encodeLevel b)]
      fn_level_lt_eq.body (Result.val (Val.con "True" []))) :
    ∀ V, a.eval V ≤ b.eval V :=
  O_LVL_1.O_LVL_1_level_leq_sound a b
    (eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.level_lt_eq rfl) h)

theorem level_equiv_sound_model (a b : O_LVL_2.MLevel)
    (h : Eval prog [("a", O_LVL_2.encodeLevel a), ("b", O_LVL_2.encodeLevel b)]
      fn_level_equiv.body (Result.val (Val.con "True" []))) :
    ∀ V, a.eval V = b.eval V :=
  O_LVL_1.O_LVL_1_level_equiv_sound a b
    (eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.level_equiv rfl) h)

theorem level_instantiate_sound_model (ml : O_LVL_2.MLevel) (sub : Val) (σ : Val → O_LVL_2.MLevel)
    (hσ : O_LVL_2.RepresentsSubst sub σ) (r : Val)
    (h : Eval prog [("l", O_LVL_2.encodeLevel ml), ("subst", sub)]
      fn_level_instantiate.body (Result.val r)) :
    r = O_LVL_2.encodeLevel (ml.subst σ) ∧
    ∀ V : Val → Nat, (ml.subst σ).eval V = ml.eval (fun n => (σ n).eval V) := by
  have h1 := eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.level_instantiate rfl) h
  have h2 := O_LVL_2.O_LVL_2_level_instantiate ml sub σ hσ
  have heq := eval_det h1 h2
  injection heq with hr
  exact ⟨hr, fun V => O_LVL_2.MLevel.eval_subst V σ ml⟩

-- Lifted O-SUB-1/2/3 theorems on `Lean4Lisp.Kernel.prog`

theorem instantiate_sound_model (body v : O_SUB_1_2.MExpr) (r : Val)
    (h : Eval prog [("body", O_SUB_1_2.encodeExpr body), ("v", O_SUB_1_2.encodeExpr v)]
      fn_instantiate.body (Result.val r)) :
    r = O_SUB_1_2.encodeExpr (body.instantiateAt v 0) := by
  have h1 := eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.instantiate rfl) h
  have h2 := O_SUB_1_2.O_SUB_1_instantiate body v
  have heq := eval_det h1 h2
  injection heq

theorem open_abstract_sound_model (e : O_SUB_1_2.MExpr) (k : Int)
    (hclosed : e.bvarsBelow 0 = true) (e' r : Val)
    (habs : Eval prog [("e", O_SUB_1_2.encodeExpr e), ("k", Val.int k)]
      fn_abstract.body (Result.val e'))
    (hopen : Eval prog [("body", e'), ("k", Val.int k)]
      fn_open_body.body (Result.val r)) :
    r = O_SUB_1_2.encodeExpr e := by
  rcases O_SUB_1_2.O_SUB_2_open_abstract e k hclosed with ⟨e'', habs'', hopen''⟩
  have he' := eval_det (eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.abstract rfl) habs) habs''
  injection he' with he''; subst he''
  have hr := eval_det (eval_restrict baseFns_closedSubProg (baseFns_closed _ _ BaseFn.open_body rfl) hopen) hopen''
  injection hr

/-! ### 3. `QuotProg` on `Lean4Lisp.Kernel.prog` (`O-QUOT-1`) -/

theorem quotProg_KCModel : O_QUOT_1.QuotProg prog where
  l_not              := rfl
  l_length           := rfl
  l_member_p         := rfl
  l_codepoints_p     := rfl
  l_name_p           := rfl
  l_distinct_p       := rfl
  l_name_list_p      := rfl
  l_check_fresh      := rfl
  l_constant_kind    := rfl
  l_constant_uparams := rfl
  l_constant_type    := rfl
  l_nm2              := rfl
  l_quot_name        := rfl
  l_quot_uparams_ok  := rfl
  l_quot_has_kind    := rfl
  l_quot_prereqs_ok  := rfl
  l_eq_type          := rfl
  l_eq_refl_type     := rfl
  l_eq_shape_ok      := rfl
  l_rel_type         := rfl
  l_quot_app         := rfl
  l_quot_type_for    := rfl
  l_quot_type        := rfl
  l_env_lookup       := rfl
  envLookupSound     := env_lookup_sound_model

/-! ### 4. `LitProg` on `Lean4Lisp.Kernel.prog` (`O-LIT-1`, `O-LIT-2`) -/

theorem litProg_KCModel : O_LIT_1_2.LitProg prog where
  l_not                := rfl
  l_length             := rfl
  l_nth                := rfl
  l_member_p           := rfl
  l_all_p              := rfl
  l_append             := rfl
  l_int_lt_eq          := rfl
  l_int_max            := rfl
  l_nm2                := rfl
  l_env_lookup         := rfl
  l_env_mode           := rfl
  l_env_with_mode      := rfl
  l_env_insert         := rfl
  l_lookup_kind        := rfl
  l_constant_name      := rfl
  l_constant_kind      := rfl
  l_constant_uparams   := rfl
  l_constant_type      := rfl
  l_constant_validated := rfl
  l_definition_p       := rfl
  l_scope_env          := rfl
  l_empty_context      := rfl
  l_push_locals        := rfl
  l_nat_name           := rfl
  l_nat_type           := rfl
  l_nat_zero           := rfl
  l_nat_succ           := rfl
  l_bool_value         := rfl
  l_type_1             := rfl
  l_list_of            := rfl
  l_typed_constant     := rfl
  l_enum_shape         := rfl
  l_ctor_shapes        := rfl
  l_nat_shape          := rfl
  l_bool_shape         := rfl
  l_str_shape          := rfl
  l_list_ctor_shape    := rfl
  l_nat_lit_expand     := rfl
  l_str_lit_expand     := rfl
  l_char_list          := rfl
  l_expr_deps          := rfl
  l_literal_constants  := rfl
  l_names_sorted       := rfl
  l_literal_kinds      := rfl
  l_allowed_assump     := rfl
  l_insert_all         := rfl
  l_natop_of           := rfl
  l_natop_lookup       := rfl
  l_natop_bool         := rfl
  l_natop_type         := rfl
  l_natop_compute      := rfl
  l_bit_length         := rfl
  l_square_powers      := rfl
  l_bit_length_down    := rfl
  l_nat_pow            := rfl
  l_nat_gcd            := rfl
  l_bitwise            := rfl
  l_bitwise_split      := rfl
  l_bit_op             := rfl
  l_natop_valid        := rfl
  l_natop_step         := rfl
  l_natop_needs        := rfl
  l_bitwise_needs      := rfl
  l_validated_ops      := rfl
  l_natop_eqs_hold     := rfl

/-! ### 5. `ReadProg` on `Lean4Lisp.Kernel.prog` (`O-READ-1`, using `O-ENV-1` + `O-LIT-1/2`) -/

private theorem encodeCodepoints_inj : ∀ {xs ys : List Int},
    O_ENV_1.encodeIntList xs = O_ENV_1.encodeIntList ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [O_ENV_1.encodeIntList] at h
  | _ :: _, [], h => by simp [O_ENV_1.encodeIntList] at h
  | x :: xs, y :: ys, h => by
    simp only [O_ENV_1.encodeIntList, Val.con.injEq, true_and, List.cons.injEq, Val.int.injEq] at h
    rcases h with ⟨rfl, hr, _⟩
    rw [encodeCodepoints_inj hr]

private theorem encodeName_inj : ∀ {n1 n2 : O_ENV_1.MName},
    O_ENV_1.encodeName n1 = O_ENV_1.encodeName n2 → n1 = n2
  | .anon, .anon, _ => rfl
  | .str p1 s1, .str p2 s2, h => by
    simp only [O_ENV_1.encodeName, Val.con.injEq, true_and, List.cons.injEq] at h
    rcases h with ⟨hp, hs, _⟩
    rw [encodeName_inj hp, encodeCodepoints_inj hs]
  | .num p1 i1, .num p2 i2, h => by
    simp only [O_ENV_1.encodeName, Val.con.injEq, true_and, List.cons.injEq, Val.int.injEq] at h
    rcases h with ⟨hp, hi, _⟩
    rw [encodeName_inj hp, hi]
  | .ext a1, .ext a2, h => by
    simp only [O_ENV_1.encodeName, Val.con.injEq, true_and, List.cons.injEq] at h
    rcases h with ⟨ha, _⟩
    rw [encodeName_inj ha]
  | .anon, .str _ _, h | .anon, .num _ _, h | .anon, .ext _, h
  | .str _ _, .anon, h | .str _ _, .num _ _, h | .str _ _, .ext _, h
  | .num _ _, .anon, h | .num _ _, .str _ _, h | .num _ _, .ext _, h
  | .ext _, .anon, h | .ext _, .str _ _, h | .ext _, .num _ _, h => by
    simp [O_ENV_1.encodeName] at h

private theorem encodeTree_inj : ∀ {t1 t2 : O_ENV_1.MTree},
    O_ENV_1.encodeTree t1 = O_ENV_1.encodeTree t2 → t1 = t2
  | .leaf, .leaf, _ => rfl
  | .leaf, .node _ _ _ _ _, h => by simp [O_ENV_1.encodeTree] at h
  | .node _ _ _ _ _, .leaf, h => by simp [O_ENV_1.encodeTree] at h
  | .node h1 l1 k1 v1 r1, .node h2 l2 k2 v2 r2, h => by
    simp only [O_ENV_1.encodeTree, Val.con.injEq, true_and, List.cons.injEq, Val.int.injEq] at h
    rcases h with ⟨hh, hl, hk, hv, hr, _⟩
    have hh' : h1 = h2 := Int.ofNat.inj hh; subst hh'
    have hl' := encodeTree_inj hl; subst hl'
    have hk' := encodeName_inj hk; subst hk'
    subst hv
    have hr' := encodeTree_inj hr; subst hr'
    rfl

private theorem encodeOption_eq : ∀ o : Option Val,
    O_ENV_1.encodeOption o = O_READ_1.encodeOption o
  | none => rfl
  | some _ => rfl

private noncomputable def tableMapOfVal (v : Val) (i : Int) : Option Val :=
  open Classical in
  if h : ∃ t : O_ENV_1.MTree, v = O_ENV_1.encodeTree t then
    (Classical.choose h).lookup (.num .anon i)
  else none

private theorem tableMapOfVal_encode (t : O_ENV_1.MTree) (i : Int) :
    tableMapOfVal (O_ENV_1.encodeTree t) i = t.lookup (.num .anon i) := by
  classical
  have hex : ∃ t' : O_ENV_1.MTree, O_ENV_1.encodeTree t = O_ENV_1.encodeTree t' := ⟨t, rfl⟩
  unfold tableMapOfVal
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have heq : t = Classical.choose hex := encodeTree_inj (Classical.choose_spec hex)
  exact congrArg (O_ENV_1.MTree.lookup (.num .anon i)) heq.symm

noncomputable def readProg_KCModel : O_READ_1.ReadProg prog where
  l_not := rfl
  l_length := rfl
  l_member_p := rfl
  l_distinct_p := rfl
  l_append := rfl
  l_reverse_onto := rfl
  l_reverse := rfl
  l_adjoin := rfl
  l_position_from := rfl
  l_position := rfl
  l_nth := rfl
  l_take := rfl
  l_drop := rfl
  l_read_export := rfl
  l_read_header := rfl
  l_read_lines := rfl
  l_read_items := rfl
  l_rd_bad := rfl
  l_rd_json := rfl
  l_json_keys_ok_p := rfl
  l_json_fields_ok_p := rfl
  l_json_items_ok_p := rfl
  l_field_keys := rfl
  l_rd_header := rfl
  l_rd_member := rfl
  l_rd_parse_version := rfl
  l_rd_version_ok_p := rfl
  l_rd_fmt32_p := rfl
  l_rd_hex_digit := rfl
  l_rd_hex_bytes := rfl
  l_rd_split_dot := rfl
  l_digits_p := rfl
  l_all_digits_p := rfl
  l_digits_value := rfl
  l_digits_small := rfl
  l_rd_record := rfl
  l_rd_add_item := rfl
  l_rd_has_p := rfl
  l_rd_field := rfl
  l_rd_get := rfl
  l_rd_object := rfl
  l_all_members_p := rfl
  l_rd_index_record := rfl
  l_rd_other_field := rfl
  l_rd_key := rfl
  l_rd_index := rfl
  l_rd_define := rfl
  l_rd_ref := rfl
  l_rd_name_ref := rfl
  l_rd_level_ref := rfl
  l_rd_expr_ref := rfl
  l_rd_nat := rfl
  l_rd_bool := rfl
  l_rd_string := rfl
  l_rd_array := rfl
  l_rd_names := rfl
  l_rd_name_refs := rfl
  l_rd_level_refs := rfl
  l_rd_enum := rfl
  l_rd_binder_info := rfl
  l_rd_nat_string := rfl
  l_rd_name_record := rfl
  l_rd_level_record := rfl
  l_rd_level_pair := rfl
  l_rd_expr_record := rfl
  l_rd_expr := rfl
  l_rd_binder := rfl
  l_rd_decl := rfl
  l_rd_plain := rfl
  l_rd_hints := rfl
  l_rd_safety := rfl
  l_rd_quot_kind := rfl
  l_rd_inductive := rfl
  l_rd_type_records := rfl
  l_rd_ctor_records := rfl
  l_rd_rec_records := rfl
  l_rd_rules := rfl
  l_rd_any_unsafe_p := rfl
  l_rd_claims := rfl
  l_rd_pending_names := rfl
  l_rd_type_names_lists := rfl
  l_rd_claim_names := rfl
  l_rd_dedup := rfl
  l_rd_dedup_onto := rfl
  l_rd_inductive_item := rfl
  l_rd_ind_types := rfl
  l_rd_ind_ctors := rfl
  l_rd_ind_names := rfl
  l_rd_input_names := rfl
  l_rd_ctor_input_names := rfl
  l_rd_type_claim_names := rfl
  l_rd_claim_list_names := rfl
  TableOk := fun v => ∃ t : O_ENV_1.MTree, v = O_ENV_1.encodeTree t ∧ t.AVL
  tableMap := tableMapOfVal
  leaf_ok := ⟨.leaf, rfl, trivial⟩
  leaf_map := fun i => tableMapOfVal_encode .leaf i
  l_tree_lookup := rfl
  l_tree_insert := rfl
  tree_lookup_sound := by
    intro tv i r hok _ h
    rcases hok with ⟨t, rfl, _⟩
    rw [tableMapOfVal_encode, ← encodeOption_eq]
    exact tree_lookup_sound_model t (.num .anon i) r h
  tree_insert_sound := by
    intro tv i v t' hok _ hfresh h
    rcases hok with ⟨t, rfl, havl⟩
    rw [tableMapOfVal_encode] at hfresh
    rcases tree_insert_sound_model t (.num .anon i) v t' havl hfresh h with
      ⟨t'', rfl, havl'', hlook, hother⟩
    refine ⟨⟨t'', rfl, havl''⟩, ?_, ?_⟩
    · rw [tableMapOfVal_encode]; exact hlook
    · intro j hj
      rw [tableMapOfVal_encode, tableMapOfVal_encode]
      exact hother (.num .anon j) (fun heq => hj (by injection heq))
  nat_pow_sound := by
    intro env e1 e2 k r hk h1 h2 hcall
    cases hcall with
    | global _ _ _ vs d _ hargs hlook _ hbody =>
      have hlook' : lookupProg prog "nat-pow" = some fn_nat_pow := rfl
      rw [hlook'] at hlook; injection hlook with hd; subst hd
      cases hargs with
      | cons _ _ _ v1 _ hv1 hrest =>
        cases hrest with
        | cons _ _ _ v2 _ hv2 hnil =>
          cases hnil
          have hv1' := eval_det hv1 h1; injection hv1' with hv1''; subst hv1''
          have hv2' := eval_det hv2 h2; injection hv2' with hv2''; subst hv2''
          have hk' : (k.toNat : Int) = k := Int.toNat_of_nonneg hk
          rw [← hk'] at hbody
          have hr := O_LIT_1_2.eval_nat_pow_ok litProg_KCModel k.toNat 10 r hbody
          simpa using hr
  rec_name_sound := by
    intro env e n r _ he hcall
    cases hcall with
    | global _ _ _ vs d _ hargs hlook _ hbody =>
      have hlook' : lookupProg prog "rec-name" = some fn_rec_name := rfl
      rw [hlook'] at hlook; injection hlook with hd; subst hd
      cases hargs with
      | cons _ _ _ v1 _ hv1 hnil =>
        cases hnil
        have hv1' := eval_det hv1 he; injection hv1' with hv1''; subst v1
        unfold fn_rec_name at hbody; dsimp only at hbody
        cases hbody with
        | con _ _ _ cargs hcargs =>
          cases hcargs with
          | cons _ _ _ cn _ hcn hrest =>
            cases hcn with
            | var _ _ _ hl =>
              simp [lookupEnv] at hl
              cases hrest with
              | cons _ _ _ cs _ hcs hnil2 =>
                cases hnil2
                rw [← hl, O_READ_1.eval_exprStr "rec" cs hcs]

/-! ### 6. `DeclProg` on `Lean4Lisp.Kernel.prog` (`O-DECL-1`, using `O-ENV-1` + `O-LVL-1`) -/

theorem declProg_KCModel : O_DECL_1.DeclProg prog where
  l_not               := rfl
  l_member_p          := rfl
  l_codepoints_p      := rfl
  l_name_p            := rfl
  l_distinct_p        := rfl
  l_name_list_p       := rfl
  l_name_compare      := rfl
  l_name_insert       := rfl
  l_name_union        := rfl
  l_int_max           := rfl
  l_bvar_range        := rfl
  l_bvars_below_p     := rfl
  l_has_fvar_p        := rfl
  l_constants_of      := rfl
  l_expr_constants    := rfl
  l_env_lookup        := rfl
  l_env_insert        := rfl
  l_env_mode          := rfl
  l_constant_kind     := rfl
  l_constant_height   := rfl
  l_constant_axioms   := rfl
  l_definition_p      := rfl
  l_unfolds_p         := rfl
  l_level_equiv       := rfl
  l_check_fresh       := rfl
  l_check_uparams     := rfl
  l_check_closed      := rfl
  l_valid_hint_p      := rfl
  l_check_hint        := rfl
  l_check_value       := rfl
  l_check_typed_value := rfl
  l_check_kind        := rfl
  l_max_height        := rfl
  l_decl_height       := rfl
  l_axioms_of_names   := rfl
  l_decl_axioms       := rfl
  l_make_constant     := rfl
  l_check_declaration := rfl
  nameCompareSound    := name_compare_sound_model
  envLookupSound      := env_lookup_sound_model
  envInsertSound      := env_insert_sound_model
  levelEquivZeroSound := fun u h V => level_equiv_sound_model u .zero h V

/-! ### 7. `CoreProg` on `Lean4Lisp.Kernel.prog` (`O-CORE`, bridged with `O-LIT-1/2`) -/

/-- Mathematical literal typing & definitional equality axioms (SPEC §6.7–§6.8)
    connecting `O_LIT_1_2` (`NatShapeOk`, `StrShapeOk`, literal expansion, `nat-step`,
    `literal-defeq`) to the `TypeTheory` judgment interface of `O_CORE`. -/
structure LiteralTheory (TT : O_CORE.TypeTheory prog) : Prop where
  nat_lit_has_type : ∀ {E Δ Γ n},
      O_LIT_1_2.NatShapeOk prog E →
      TT.HasType E Δ Γ (Val.con "NatLit" [n]) O_LIT_1_2.natTypeVal
  str_lit_has_type : ∀ {E Δ Γ cs},
      Eval prog [("env", E)] fn_str_any_shape_p.body (Result.val (Val.con "True" [])) →
      TT.HasType E Δ Γ (Val.con "StrLit" [cs])
        (Val.con "Const" [Val.con "Str" [Val.con "Anon" [],
          Val.con "Cons" [Val.int 83, Val.con "Cons" [Val.int 116,
          Val.con "Cons" [Val.int 114, Val.con "Cons" [Val.int 105,
          Val.con "Cons" [Val.int 110, Val.con "Cons" [Val.int 103,
          Val.con "Nil" []]]]]]]], Val.con "Nil" []])
  byte_array_lit_has_type : ∀ {E Δ Γ bs bt},
      Eval prog [("env", E)] fn_byte_array_shape_p.body (Result.val (Val.con "True" [])) →
      Eval prog [] fn_byte_array_type.body (Result.val bt) →
      TT.HasType E Δ Γ (Val.con "ByteArrayLit" [bs]) bt
  byte_array_proj_defeq : ∀ {E Δ Γ bs r},
      Eval prog [("env", E)] fn_byte_array_shape_p.body (Result.val (Val.con "True" [])) →
      Eval prog [("bs", bs)] fn_byte_array_data_expand.body (Result.val r) →
      TT.DefEq E Δ Γ
        (Val.con "Proj" [DeclTT.declNameByteArray, Val.int 0, Val.con "ByteArrayLit" [bs]]) r
  str32_proj_defeq : ∀ {E Δ Γ cs bs},
      Eval prog [("env", E)] fn_str_shape_32_p.body (Result.val (Val.con "True" [])) →
      Eval prog [("cs", cs)] fn_utf8_encode.body (Result.val bs) →
      TT.DefEq E Δ Γ
        (Val.con "Proj" [DeclTT.declNameString, Val.int 0, Val.con "StrLit" [cs]])
        (Val.con "ByteArrayLit" [bs])
  nat_lit_expand_defeq : ∀ {E Δ Γ n e},
      Eval prog [("env", E), ("n", n)] fn_nat_lit_expand.body (Result.val (Val.con "Some" [e])) →
      TT.DefEq E Δ Γ (Val.con "NatLit" [n]) e
  str_lit_expand_defeq : ∀ {E Δ Γ cs e},
      Eval prog [("env", E), ("cs", cs)] fn_str_lit_expand.body (Result.val (Val.con "Some" [e])) →
      TT.DefEq E Δ Γ (Val.con "StrLit" [cs]) e
  nat_step_defeq : ∀ {m E Δ Γ e r},
      (∀ {m' E' Δ' Γ' x y}, m' < m →
        O_CORE.EvalN prog m' [("s", O_CORE.mkScope E' Δ' Γ'), ("e", x)] fn_whnf.body (Result.val y) →
        TT.DefEq E' Δ' Γ' x y) →
      O_CORE.EvalN prog m [("s", O_CORE.mkScope E Δ Γ), ("e", e)] fn_nat_step.body
        (Result.val (Val.con "Some" [r])) →
      TT.DefEq E Δ Γ e r
  literal_defeq_sound : ∀ {m E Δ Γ a b},
      (∀ {m' E' Δ' Γ' x y}, m' < m →
        O_CORE.EvalN prog m' [("s", O_CORE.mkScope E' Δ' Γ'), ("a", x), ("b", y)] fn_defeq.body
          (Result.val (Val.con "True" [])) →
        TT.DefEq E' Δ' Γ' x y) →
      O_CORE.EvalN prog m [("s", O_CORE.mkScope E Δ Γ), ("a", a), ("b", b)] fn_literal_defeq.body
        (Result.val (Val.con "True" [])) →
      TT.DefEq E Δ Γ a b

private theorem eval_nat_type_eq {nt : Val}
    (h : Eval prog [] fn_nat_type.body (Result.val nt)) :
    nt = O_LIT_1_2.natTypeVal := by
  have hcanon : Eval prog [] fn_nat_type.body (Result.val O_LIT_1_2.natTypeVal) := by
    refine Eval.con _ "Const" _ _ (EvalList.cons _ _ _ _ _ ?_
      (EvalList.cons _ _ _ _ _ (Eval.con _ "Nil" [] [] (EvalList.nil _)) (EvalList.nil _)))
    refine Eval.global _ "nat-name" [] [] fn_nat_name _ (EvalList.nil _) rfl rfl ?_
    refine Eval.con _ "Str" _ _ (EvalList.cons _ _ _ _ _ (Eval.con _ "Anon" [] [] (EvalList.nil _))
      (EvalList.cons _ _ _ _ _
        (Eval.con _ "Cons" _ _ (EvalList.cons _ _ _ _ _ (Eval.int _ 78)
          (EvalList.cons _ _ _ _ _
            (Eval.con _ "Cons" _ _ (EvalList.cons _ _ _ _ _ (Eval.int _ 97)
              (EvalList.cons _ _ _ _ _
                (Eval.con _ "Cons" _ _ (EvalList.cons _ _ _ _ _ (Eval.int _ 116)
                  (EvalList.cons _ _ _ _ _ (Eval.con _ "Nil" [] [] (EvalList.nil _)) (EvalList.nil _))))
                (EvalList.nil _))))
            (EvalList.nil _))))
        (EvalList.nil _)))
  have heq := eval_det h hcanon
  injection heq

theorem coreProg_KCModel (TT : O_CORE.TypeTheory prog) (LT : LiteralTheory TT) :
    O_CORE.CoreProg prog TT (fun _ => True) where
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
  l_eta_struct_p        := rfl
  l_projs_defeq_p       := rfl
  l_unit_like_p         := rfl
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
  l_inductive_v32_p     := rfl
  l_eta_prop_major      := rfl
  l_eta_rec_p           := rfl
  l_eta_rec_expand_p    := rfl
  l_eta_struct_partial_p := rfl
  l_unit_like_type_p    := rfl
  l_unit_like_fields_p  := rfl
  wf_int                := fun _ => trivial
  wf_con                := fun _ _ _ _ _ _ => trivial
  wf_con_mem            := fun _ _ => trivial
  wf_eval               := fun _ _ _ _ => trivial
  wf_nat_lit_expand     := fun _ _ _ _ _ => trivial
  wf_str_lit_expand     := fun _ _ _ _ _ => trivial
  natStepSound := by
    intro m E Δ Γ e r d hl _ _ _ hwhnf h
    have h0 : lookupProg prog "nat-step" = some fn_nat_step := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact LT.nat_step_defeq (fun hm hw => hwhnf hm trivial trivial hw) h
  natLitExpandSound := by
    intro E Δ Γ n e d hl _ _ h
    have h0 : lookupProg prog "nat-lit-expand" = some fn_nat_lit_expand := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact LT.nat_lit_expand_defeq h
  strLitExpandSound := by
    intro E Δ Γ cs e d hl _ h
    have h0 : lookupProg prog "str-lit-expand" = some fn_str_lit_expand := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact LT.str_lit_expand_defeq h
  literalDefeqSound := by
    intro m E Δ Γ a b d hl _ _ _ _ hdefeq h
    have h0 : lookupProg prog "literal-defeq" = some fn_literal_defeq := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact LT.literal_defeq_sound (fun hm hd => hdefeq hm trivial trivial trivial hd) h
  natShapeSound := by
    intro E Δ Γ n nt d1 d2 hl1 _ h1 hl2 _ h2
    have h01 : lookupProg prog "nat-shape?" = some fn_nat_shape_p := rfl
    have h02 : lookupProg prog "nat-type" = some fn_nat_type := rfl
    rw [h01] at hl1; injection hl1 with hd1; subst hd1
    rw [h02] at hl2; injection hl2 with hd2; subst hd2
    have hnt := eval_nat_type_eq h2; subst hnt
    exact LT.nat_lit_has_type (O_LIT_1_2.O_LIT_1_nat_shape_sound litProg_KCModel E h1)
  strShapeSound := by
    intro E Δ Γ cs d1 hl1 _ h1
    have h01 : lookupProg prog "str-any-shape?" = some fn_str_any_shape_p := rfl
    rw [h01] at hl1; injection hl1 with hd1; subst hd1
    exact LT.str_lit_has_type h1
  byteArrayShapeSound := by
    intro E Δ Γ bs bt d1 d2 hl1 _ h1 hl2 _ h2
    have h01 : lookupProg prog "byte-array-shape?" = some fn_byte_array_shape_p := rfl
    have h02 : lookupProg prog "byte-array-type" = some fn_byte_array_type := rfl
    rw [h01] at hl1; injection hl1 with hd1; subst hd1
    rw [h02] at hl2; injection hl2 with hd2; subst hd2
    exact LT.byte_array_lit_has_type h1 h2
  byteArrayProjSound := by
    intro E Δ Γ bs r d1 d2 hl1 _ h1 hl2 _ h2
    have h01 : lookupProg prog "byte-array-shape?" = some fn_byte_array_shape_p := rfl
    have h02 : lookupProg prog "byte-array-data-expand" = some fn_byte_array_data_expand := rfl
    rw [h01] at hl1; injection hl1 with hd1; subst hd1
    rw [h02] at hl2; injection hl2 with hd2; subst hd2
    exact LT.byte_array_proj_defeq h1 h2
  str32ProjSound := by
    intro E Δ Γ cs bs d1 d2 hl1 _ h1 hl2 _ h2
    have h01 : lookupProg prog "str-shape-32?" = some fn_str_shape_32_p := rfl
    have h02 : lookupProg prog "utf8-encode" = some fn_utf8_encode := rfl
    rw [h01] at hl1; injection hl1 with hd1; subst hd1
    rw [h02] at hl2; injection hl2 with hd2; subst hd2
    exact LT.str32_proj_defeq h1 h2

/-! ### 8. `NestProg` (`O-NEST-1`) and `IndProg` (`O-IND-1..6`) on `Lean4Lisp.Kernel.prog` -/

/-- Shared environment invariant: purely declarative ENC-5 (`O_ENV_1.MTree.AVL`).
    Zero operational `Eval` constructors; every environment extension in the kernel
    preserves `t.AVL` via `O_ENV_1.O_ENV_1_env_insert_sound`. -/
def EnvOkModel (E : Val) : Prop :=
  ∃ (t : O_ENV_1.MTree) (m : Val), E = O_ENV_1.encodeEnv t m ∧ t.AVL

/-- Valid Lean structured name (`O-ENV-1`, `MName`). -/
def IsNameModel (n : Val) : Prop :=
  ∃ nm : O_ENV_1.MName, n = O_ENV_1.encodeName nm

/-- Declarative AVL map update specification for `env-insert` (O-ENV-1). -/
def EnvInsertModel (E n c E' : Val) : Prop :=
  ∀ (t : O_ENV_1.MTree) (m : Val) (nm : O_ENV_1.MName),
    E = O_ENV_1.encodeEnv t m → n = O_ENV_1.encodeName nm → t.AVL →
    ∃ t' : O_ENV_1.MTree,
      E' = O_ENV_1.encodeEnv t' m ∧ t'.AVL ∧
      t'.lookup nm = some c ∧
      (∀ k, k ≠ nm → t'.lookup k = t.lookup k)

/-- Declarative semantic level substitution specification for `level-instantiate` (O-LVL-2). -/
def LevelInstModel (l sub r : Val) : Prop :=
  ∀ (ml : O_LVL_2.MLevel) (σ : Val → O_LVL_2.MLevel),
    l = O_LVL_2.encodeLevel ml → O_LVL_2.RepresentsSubst sub σ →
    r = O_LVL_2.encodeLevel (ml.subst σ) ∧
    ∀ V : Val → Nat, (ml.subst σ).eval V = ml.eval (fun n => (σ n).eval V)

/-- Declarative allowed-assumptions specification (O-LIT-1, A-EXT):
    in `NatAssume xs` mode, every existing assumption in `axs` is preserved in `r`
    and every assumption in `r` comes from `xs` or `axs`; in any other mode, `r = axs`. -/
def AxiomsOfModel (E axs r : Val) : Prop :=
  ∀ (t m : Val), E = Val.con "Env" [t, m] →
    (∃ xs, m = Val.con "NatAssume" [xs] ∧
      (∀ y, O_IND.MemKC y axs → O_IND.MemKC y r) ∧
      (∀ y, O_IND.MemKC y r → O_IND.MemKC y xs ∨ O_IND.MemKC y axs)) ∨
    ((∀ xs, m ≠ Val.con "NatAssume" [xs]) ∧ r = axs)

/-- Declarative well-formedness of inductive block names (all type & ctor names are `IsNameModel`). -/
def BlockNamesOkModel (tsL : List Val) : Prop :=
  ∀ t ∈ tsL, ∀ tn tty cs, t = Val.con "IndType" [tn, tty, cs] →
    IsNameModel tn ∧ ∀ csL, cs = O_IND.encodeList csL → ∀ c ∈ csL, ∀ cn cty, c = Val.con "IndCtor" [cn, cty] → IsNameModel cn

/-- Declarative nested-inductive translation specification (O-NEST-1):
    `none` marks a non-nested block; `some tr` guarantees `tr` is a `Translation`
    with non-empty auxiliary types `auxes` whose translated types preserve `BlockNamesOkModel`. -/
def NestedTranslateModel (_E _us _np types : Val) (opt : Option Val) : Prop :=
  match opt with
  | none => True
  | some tr =>
      ∀ tsL : List Val, types = O_IND.encodeList tsL →
        ∃ sp origs auxes ttypes bodies : Val,
          tr = Val.con "Translation" [sp, origs, auxes, ttypes, bodies] ∧
          auxes ≠ Val.con "Nil" [] ∧
          (∀ tsL' : List Val, ttypes = O_IND.encodeList tsL' →
            BlockNamesOkModel tsL → BlockNamesOkModel tsL')

private theorem memKC_nil {y : Val} (h : O_IND.MemKC y (Val.con "Nil" [])) : False := by
  generalize heq : Val.con "Nil" [] = v at h
  cases h <;> (injection heq with htag; exact absurd htag (by decide))

private def kcListLen : Val → Nat
  | Val.con "Cons" [_, tl] => kcListLen tl + 1
  | _ => 0

private theorem eval_name_insert_mem {n xs r : Val}
    (h : Eval prog [("n", n), ("xs", xs)] fn_name_insert.body (Result.val r)) :
    (∀ y, O_IND.MemKC y xs → O_IND.MemKC y r) ∧
    (∀ y, O_IND.MemKC y r → y = n ∨ O_IND.MemKC y xs) := by
  have aux : ∀ k {xs0 r0 : Val}, kcListLen xs0 = k →
      Eval prog [("n", n), ("xs", xs0)] fn_name_insert.body (Result.val r0) →
      (∀ y, O_IND.MemKC y xs0 → O_IND.MemKC y r0) ∧
      (∀ y, O_IND.MemKC y r0 → y = n ∨ O_IND.MemKC y xs0) := by
    intro k; induction k with
    | zero =>
      intro xs0 r0 hlen0 hk
      unfold fn_name_insert at hk; dsimp only at hk
      cases hk with
      | matchE _ _ _ vx _ hvx hmx =>
        cases hvx with
        | var _ _ _ hl =>
          simp only [lookupEnv, beq_iff_eq] at hl; injection hl with hl'; subst hl'
          cases hmx with
          | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
            cases vargs with
            | cons _ _ => cases hlen
            | nil =>
              subst heq
              cases hb with
              | con _ _ _ vns hvns =>
                cases hvns with
                | cons _ _ _ vn _ hvn hr1 =>
                  cases hvn with
                  | var _ _ _ hln =>
                    simp [lookupEnv] at hln; subst hln
                    cases hr1 with
                    | cons _ _ _ vnil _ hvnil hr2 =>
                      cases hr2
                      cases hvnil with
                      | con _ _ _ v0 hv0 =>
                        cases hv0
                        refine ⟨fun y hy => False.elim (memKC_nil hy), fun y hy => ?_⟩
                        cases hy with
                        | head => exact Or.inl rfl
                        | tail _ _ hnil' => exact False.elim (memKC_nil hnil')
          | conMiss _ _ _ _ _ _ _ _ hmx2 =>
            cases hmx2 with
            | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
              cases vargs with
              | nil => cases hlen
              | cons x rest1 =>
                cases rest1 with
                | nil => cases hlen
                | cons rest rest2 =>
                  cases rest2 with
                  | cons _ _ => cases hlen
                  | nil => subst heq; simp [kcListLen] at hlen0
            | conMiss _ _ _ _ _ _ _ _ hmx3 =>
              cases hmx3
    | succ k ih =>
      intro xs0 r0 hlen0 hk
      unfold fn_name_insert at hk; dsimp only at hk
      cases hk with
      | matchE _ _ _ vx _ hvx hmx =>
        cases hvx with
        | var _ _ _ hl =>
          simp only [lookupEnv, beq_iff_eq] at hl; injection hl with hl'; subst hl'
          cases hmx with
          | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
            cases vargs with
            | cons _ _ => cases hlen
            | nil => subst heq; simp [kcListLen] at hlen0
          | conMiss _ _ _ _ _ _ _ _ hmx2 =>
            cases hmx2 with
            | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
              cases vargs with
              | nil => cases hlen
              | cons x rest1 =>
                cases rest1 with
                | nil => cases hlen
                | cons rest rest2 =>
                  cases rest2 with
                  | cons _ _ => cases hlen
                  | nil =>
                    subst heq
                    simp only [kcListLen, Nat.add_right_cancel_iff] at hlen0
                    cases hb with
                    | matchE _ _ _ vc _ _ hmc =>
                      cases hmc with
                      | conHit _ _ _ _ _ _ _ _ _ _ hlt =>
                        cases hlt with
                        | con _ _ _ vcs hvcs =>
                          cases hvcs with
                          | cons _ _ _ vn' _ hvn' hr1 =>
                            cases hvn' with
                            | var _ _ _ hln' =>
                              simp [lookupEnv] at hln'; subst hln'
                              cases hr1 with
                              | cons _ _ _ vxs' _ hvxs' hr2 =>
                                cases hr2
                                cases hvxs' with
                                | var _ _ _ hlxs' =>
                                  simp [lookupEnv] at hlxs'; subst hlxs'
                                  refine ⟨fun y hy => O_IND.MemKC.tail _ _ hy, fun y hy => ?_⟩
                                  cases hy with
                                  | head => exact Or.inl rfl
                                  | tail _ _ hy' => exact Or.inr hy'
                      | conMiss _ _ _ _ _ _ _ _ hmc2 =>
                        cases hmc2 with
                        | conHit _ _ _ _ _ _ _ _ _ _ heqb =>
                          cases heqb with
                          | var _ _ _ hlxs =>
                            simp [lookupEnv] at hlxs; subst hlxs
                            exact ⟨fun y hy => hy, fun y hy => Or.inr hy⟩
                        | conMiss _ _ _ _ _ _ _ _ hmc3 =>
                          cases hmc3 with
                          | conHit _ _ _ _ _ _ _ _ _ _ hgt =>
                            cases hgt with
                            | con _ _ _ vcs hvcs =>
                              cases hvcs with
                              | cons _ _ _ vx' _ hvx' hr1 =>
                                cases hvx' with
                                | var _ _ _ hlx' =>
                                  simp [lookupEnv] at hlx'; subst hlx'
                                  cases hr1 with
                                  | cons _ _ _ vr' _ hvr' hr2 =>
                                    cases hr2
                                    cases hvr' with
                                    | global _ _ _ rvs rd _ hrvs hrlook _ hrb =>
                                      have hnl : lookupProg prog "name-insert" = some fn_name_insert := rfl
                                      rw [hnl] at hrlook; injection hrlook with hrd; subst hrd
                                      cases hrvs with
                                      | cons _ _ _ vn2 _ hvn2 hrr1 =>
                                        cases hvn2 with
                                        | var _ _ _ hln2 =>
                                          simp [lookupEnv] at hln2; subst hln2
                                          cases hrr1 with
                                          | cons _ _ _ vrest2 _ hvrest2 hrr2 =>
                                            cases hrr2
                                            cases hvrest2 with
                                            | var _ _ _ hlr2 =>
                                              simp [lookupEnv] at hlr2; subst hlr2
                                              rcases ih hlen0 hrb with ⟨ih_keep, ih_from⟩
                                              refine ⟨fun y hy => ?_, fun y hy => ?_⟩
                                              · cases hy with
                                                | head => exact O_IND.MemKC.head _
                                                | tail _ _ hy' => exact O_IND.MemKC.tail _ _ (ih_keep y hy')
                                              · cases hy with
                                                | head => exact Or.inr (O_IND.MemKC.head _)
                                                | tail _ _ hy' =>
                                                  rcases ih_from y hy' with rfl | hy''
                                                  · exact Or.inl rfl
                                                  · exact Or.inr (O_IND.MemKC.tail _ _ hy'')
                          | conMiss _ _ _ _ _ _ _ _ hmc4 =>
                            cases hmc4
            | conMiss _ _ _ _ _ _ _ _ hmx3 =>
              cases hmx3
  exact aux (kcListLen xs) rfl h

private theorem eval_insert_all_mem {xs acc r : Val}
    (h : Eval prog [("xs", xs), ("acc", acc)] fn_insert_all.body (Result.val r)) :
    (∀ y, O_IND.MemKC y acc → O_IND.MemKC y r) ∧
    (∀ y, O_IND.MemKC y r → O_IND.MemKC y xs ∨ O_IND.MemKC y acc) := by
  have aux : ∀ k {xs0 acc0 r0 : Val}, kcListLen xs0 = k →
      Eval prog [("xs", xs0), ("acc", acc0)] fn_insert_all.body (Result.val r0) →
      (∀ y, O_IND.MemKC y acc0 → O_IND.MemKC y r0) ∧
      (∀ y, O_IND.MemKC y r0 → O_IND.MemKC y xs0 ∨ O_IND.MemKC y acc0) := by
    intro k; induction k with
    | zero =>
      intro xs0 acc0 r0 hlen0 hk
      unfold fn_insert_all at hk; dsimp only at hk
      cases hk with
      | matchE _ _ _ vx _ hvx hmx =>
        cases hvx with
        | var _ _ _ hl =>
          simp only [lookupEnv, beq_iff_eq] at hl; injection hl with hl'; subst hl'
          cases hmx with
          | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
            cases vargs with
            | cons _ _ => cases hlen
            | nil =>
              subst heq
              cases hb with
              | var _ _ _ hla =>
                simp [lookupEnv] at hla; subst hla
                exact ⟨fun y hy => hy, fun y hy => Or.inr hy⟩
          | conMiss _ _ _ _ _ _ _ _ hmx2 =>
            cases hmx2 with
            | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
              cases vargs with
              | nil => cases hlen
              | cons x rest1 =>
                cases rest1 with
                | nil => cases hlen
                | cons rest rest2 =>
                  cases rest2 with
                  | cons _ _ => cases hlen
                  | nil => subst heq; simp [kcListLen] at hlen0
            | conMiss _ _ _ _ _ _ _ _ hmx3 =>
              cases hmx3
    | succ k ih =>
      intro xs0 acc0 r0 hlen0 hk
      unfold fn_insert_all at hk; dsimp only at hk
      cases hk with
      | matchE _ _ _ vx _ hvx hmx =>
        cases hvx with
        | var _ _ _ hl =>
          simp only [lookupEnv, beq_iff_eq] at hl; injection hl with hl'; subst hl'
          cases hmx with
          | conHit _ _ _ _ _ _ vargs _ heq hlen _ =>
            cases vargs with
            | cons _ _ => cases hlen
            | nil => subst heq; simp [kcListLen] at hlen0
          | conMiss _ _ _ _ _ _ _ _ hmx2 =>
            cases hmx2 with
            | conHit _ _ _ _ _ _ vargs _ heq hlen hb =>
              cases vargs with
              | nil => cases hlen
              | cons x rest1 =>
                cases rest1 with
                | nil => cases hlen
                | cons rest rest2 =>
                  cases rest2 with
                  | cons _ _ => cases hlen
                  | nil =>
                    subst heq
                    simp only [kcListLen, Nat.add_right_cancel_iff] at hlen0
                    cases hb with
                    | global _ _ _ ivs id_ _ hivs hilook _ hib =>
                      have hl : lookupProg prog "insert-all" = some fn_insert_all := rfl
                      rw [hl] at hilook; injection hilook with hid; subst hid
                      cases hivs with
                      | cons _ _ _ vrest _ hvrest hr1 =>
                        cases hvrest with
                        | var _ _ _ hlr =>
                          simp [lookupEnv] at hlr; subst hlr
                          cases hr1 with
                          | cons _ _ _ vacc1 _ hvacc1 hr2 =>
                            cases hr2
                            cases hvacc1 with
                            | global _ _ _ nvs nd _ hnvs hnlook _ hnb =>
                              have hnl : lookupProg prog "name-insert" = some fn_name_insert := rfl
                              rw [hnl] at hnlook; injection hnlook with hnd; subst hnd
                              cases hnvs with
                              | cons _ _ _ vx' _ hvx' hnr1 =>
                                cases hvx' with
                                | var _ _ _ hlx' =>
                                  simp [lookupEnv] at hlx'; subst hlx'
                                  cases hnr1 with
                                  | cons _ _ _ vacc' _ hvacc' hnr2 =>
                                    cases hnr2
                                    cases hvacc' with
                                    | var _ _ _ hla' =>
                                      simp [lookupEnv] at hla'; subst hla'
                                      rcases eval_name_insert_mem hnb with ⟨hni_keep, hni_from⟩
                                      rcases ih hlen0 hib with ⟨ih_keep, ih_from⟩
                                      refine ⟨fun y hy => ih_keep y (hni_keep y hy), fun y hy => ?_⟩
                                      rcases ih_from y hy with hrest | hacc1
                                      · exact Or.inl (O_IND.MemKC.tail _ _ hrest)
                                      · rcases hni_from y hacc1 with rfl | hacc0
                                        · exact Or.inl (O_IND.MemKC.head _)
                                        · exact Or.inr hacc0
            | conMiss _ _ _ _ _ _ _ _ hmx3 =>
              cases hmx3
  exact aux (kcListLen xs) rfl h

private theorem allowedAssumptionsSound_model {E axs r : Val}
    (h : Eval prog [("env", E), ("acc", axs)] fn_allowed_assumptions.body (Result.val r)) :
    AxiomsOfModel E axs r := by
  intro t m hE; subst hE
  have hmode : Eval prog [("env", Val.con "Env" [t, m])] fn_env_mode.body (Result.val m) := by
    unfold fn_env_mode; dsimp only
    apply Eval.matchE (v := Val.con "Env" [t, m]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conHit (vargs := [t, m])
    · rfl
    · rfl
    · exact Eval.var _ _ _ rfl
  rcases (O_LIT_1_2.O_LIT_1_expr_dependencies_sound litProg_KCModel).2 (Val.con "Env" [t, m]) axs r h with
    ⟨xs, hm_eval, hins⟩ | ⟨hnot, rfl⟩
  · have hm_eq := eval_det hmode hm_eval
    injection hm_eq with hm_val
    rcases eval_insert_all_mem hins with ⟨hkeep, hfrom⟩
    exact Or.inl ⟨xs, hm_val, hkeep, hfrom⟩
  · refine Or.inr ⟨?_, rfl⟩
    intro xs hmeq; subst hmeq
    exact hnot xs hmode

private theorem envInsertSound_model {E n c E' : Val}
    (hok : EnvOkModel E) (hn : IsNameModel n)
    (h : Eval prog [("env", E), ("name", n), ("c", c)] fn_env_insert.body (Result.val E')) :
    EnvOkModel E' ∧ EnvInsertModel E n c E' := by
  rcases hok with ⟨t, m, rfl, havl⟩
  rcases hn with ⟨nm, rfl⟩
  have hfresh : t.lookup nm = none := by
    cases hlu : t.lookup nm with
    | none => rfl
    | some v => exact False.elim (env_insert_dup_aborts_model t m c v nm havl.toBST hlu ⟨E', h⟩)
  rcases env_insert_sound_model t m c E' nm havl hfresh h with ⟨t', hE'eq, ht'avl, _, _⟩
  refine ⟨⟨t', m, hE'eq, ht'avl⟩, ?_⟩
  intro t2 m2 nm2 heq hneq havl2
  have h2 : Eval prog [("env", O_ENV_1.encodeEnv t2 m2), ("name", O_ENV_1.encodeName nm2), ("c", c)]
      fn_env_insert.body (Result.val E') := by
    rw [← heq, ← hneq]; exact h
  have hfresh2 : t2.lookup nm2 = none := by
    cases hlu : t2.lookup nm2 with
    | none => rfl
    | some v => exact False.elim (env_insert_dup_aborts_model t2 m2 c v nm2 havl2.toBST hlu ⟨E', h2⟩)
  exact env_insert_sound_model t2 m2 c E' nm2 havl2 hfresh2 h2

private theorem levelInstSound_model {l sub r : Val}
    (h : Eval prog [("l", l), ("subst", sub)] fn_level_instantiate.body (Result.val r)) :
    LevelInstModel l sub r := by
  intro ml σ hl hσ
  subst hl
  exact level_instantiate_sound_model ml sub σ hσ r h

/-- Shared environment lookup predicate across `O-ENV-1`, `O-IND`, and `O-NEST-1`. -/
def EnvLookupModel (E n : Val) (res : Option Val) : Prop :=
  ∀ (t : O_ENV_1.MTree) (m : Val) (nm : O_ENV_1.MName),
    E = O_ENV_1.encodeEnv t m → n = O_ENV_1.encodeName nm → t.lookup nm = res

/-- Shared typing judgment on raw scope contexts `ctx : Val` from `O_CORE.TypeTheory`
    with value well-formedness guard `WFVal`. -/
def HasTypeCtxWF (TT : O_CORE.TypeTheory prog) (WFVal : Val → Prop) (E Δ ctx e T : Val) : Prop :=
  ∀ Γ : O_CORE.CtxData,
    ctx = Val.con "Ctx" [Val.int Γ.depth, O_CORE.encodeValList Γ.entries] →
    WFVal (O_CORE.mkScope E Δ Γ) → WFVal e →
    WFVal T ∧ TT.HasType E Δ Γ e T

/-- Shared definitional equality on raw scope contexts `ctx : Val` from `O_CORE.TypeTheory`
    with value well-formedness guard `WFVal`. -/
def DefEqCtxWF (TT : O_CORE.TypeTheory prog) (WFVal : Val → Prop) (E Δ ctx a b : Val) : Prop :=
  ∀ Γ : O_CORE.CtxData,
    ctx = Val.con "Ctx" [Val.int Γ.depth, O_CORE.encodeValList Γ.entries] →
    WFVal (O_CORE.mkScope E Δ Γ) → WFVal a → WFVal b →
    TT.DefEq E Δ Γ a b

/-- Shared typing judgment on raw scope contexts `ctx : Val` from `O_CORE.TypeTheory`. -/
def HasTypeCtx (TT : O_CORE.TypeTheory prog) (E Δ ctx e T : Val) : Prop :=
  ∀ Γ : O_CORE.CtxData,
    ctx = Val.con "Ctx" [Val.int Γ.depth, O_CORE.encodeValList Γ.entries] →
    TT.HasType E Δ Γ e T

/-- Shared definitional equality on raw scope contexts `ctx : Val` from `O_CORE.TypeTheory`. -/
def DefEqCtx (TT : O_CORE.TypeTheory prog) (E Δ ctx a b : Val) : Prop :=
  ∀ Γ : O_CORE.CtxData,
    ctx = Val.con "Ctx" [Val.int Γ.depth, O_CORE.encodeValList Γ.entries] →
    TT.DefEq E Δ Γ a b

private theorem envLookup_of_none {E n : Val}
    (h : Eval prog [("env", E), ("name", n)] fn_env_lookup.body (Result.val (Val.con "None" []))) :
    EnvLookupModel E n none := by
  intro t m nm hE hn; subst hE; subst hn
  have hr := env_lookup_sound_model t m nm _ h
  cases hlk : t.lookup nm with
  | none => rfl
  | some c => rw [hlk] at hr; simp [O_ENV_1.encodeOption] at hr

private theorem envLookup_of_some {E n c : Val}
    (h : Eval prog [("env", E), ("name", n)] fn_env_lookup.body (Result.val (Val.con "Some" [c]))) :
    EnvLookupModel E n (some c) := by
  intro t m nm hE hn; subst hE; subst hn
  have hr := env_lookup_sound_model t m nm _ h
  cases hlk : t.lookup nm with
  | none => rw [hlk] at hr; simp [O_ENV_1.encodeOption] at hr
  | some c' =>
    rw [hlk] at hr; simp [O_ENV_1.encodeOption] at hr; subst hr; rfl

-- Decimal digit list specification for `int-digits` (proves `NestSem.intDigitsInj`)

private def intDigitsSpecAux : Nat → Int → List Int
  | 0, k => [48 + k]
  | fuel + 1, k =>
      if k < 10 then [48 + k]
      else intDigitsSpecAux fuel (Int.ediv k 10) ++ [48 + Int.emod k 10]

private def intDigitsSpec (k : Int) : List Int :=
  intDigitsSpecAux k.toNat k

private theorem int_ediv_10_lt {k : Int} (hk : ¬ k < 10) : (Int.ediv k 10).toNat < k.toNat := by
  have hk0 : 0 ≤ k := by omega
  have h1 : Int.ediv k 10 = ↑(k.toNat / 10) := by
    have hk' : k = ↑k.toNat := (Int.toNat_of_nonneg hk0).symm
    rw [hk']; rfl
  rw [h1]; omega

private theorem intDigitsSpecAux_eq_of_ge : ∀ (fuel : Nat) (k : Int),
    k.toNat ≤ fuel →
    intDigitsSpecAux fuel k =
      if k < 10 then [48 + k]
      else intDigitsSpecAux (Int.ediv k 10).toNat (Int.ediv k 10) ++ [48 + Int.emod k 10]
  | 0, k, hle => by
    have hk : k < 10 := by omega
    simp [intDigitsSpecAux, hk]
  | fuel + 1, k, hle => by
    by_cases hk : k < 10
    · simp [intDigitsSpecAux, hk]
    · simp only [intDigitsSpecAux, hk, ↓reduceIte]
      congr 1
      have hdiv_lt : (Int.ediv k 10).toNat ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (int_ediv_10_lt hk) hle)
      have hrec1 := intDigitsSpecAux_eq_of_ge fuel (Int.ediv k 10) hdiv_lt
      have hrec2 := intDigitsSpecAux_eq_of_ge (Int.ediv k 10).toNat (Int.ediv k 10) (Nat.le_refl _)
      rw [hrec1, ← hrec2]

private theorem intDigitsSpec_eq (k : Int) :
    intDigitsSpec k =
      if k < 10 then [48 + k]
      else intDigitsSpec (Int.ediv k 10) ++ [48 + Int.emod k 10] :=
  intDigitsSpecAux_eq_of_ge k.toNat k (Nat.le_refl _)

private theorem intDigitsSpec_nonempty (k : Int) : intDigitsSpec k ≠ [] := by
  rw [intDigitsSpec_eq]
  split <;> simp

private theorem intDigitsSpec_len_gt_one {k : Int} (hk : ¬ (k < 10)) :
    1 < (intDigitsSpec k).length := by
  rw [intDigitsSpec_eq k]; simp only [hk, ↓reduceIte, List.length_append, List.length_singleton]
  have hne := intDigitsSpec_nonempty (Int.ediv k 10)
  have hpos : 0 < (intDigitsSpec (Int.ediv k 10)).length := List.length_pos_iff.mpr hne
  omega

private theorem intDigitsSpec_inj_aux : ∀ (n : Nat) (k1 k2 : Int),
    k1.toNat ≤ n → intDigitsSpec k1 = intDigitsSpec k2 → k1 = k2 := by
  intro n
  induction n with
  | zero =>
    intro k1 k2 h1 heq
    have hk1 : k1 < 10 := by omega
    by_cases hk2 : k2 < 10
    · rw [intDigitsSpec_eq k1, intDigitsSpec_eq k2] at heq
      simp only [hk1, hk2, ↓reduceIte] at heq
      injection heq with hd; omega
    · have hlen := intDigitsSpec_len_gt_one hk2
      rw [← heq, intDigitsSpec_eq k1] at hlen; simp [hk1] at hlen
  | succ n ih =>
    intro k1 k2 h1 heq
    by_cases hk1 : k1 < 10
    · by_cases hk2 : k2 < 10
      · rw [intDigitsSpec_eq k1, intDigitsSpec_eq k2] at heq
        simp only [hk1, hk2, ↓reduceIte] at heq
        injection heq with hd; omega
      · have hlen := intDigitsSpec_len_gt_one hk2
        rw [← heq, intDigitsSpec_eq k1] at hlen; simp [hk1] at hlen
    · by_cases hk2 : k2 < 10
      · have hlen := intDigitsSpec_len_gt_one hk1
        rw [heq, intDigitsSpec_eq k2] at hlen; simp [hk2] at hlen
      · rw [intDigitsSpec_eq k1, intDigitsSpec_eq k2] at heq
        simp only [hk1, hk2, ↓reduceIte] at heq
        have hpair := List.append_inj_right' heq rfl
        have hinit := List.append_inj_left' heq rfl
        injection hpair with hmod
        have hdiv_le : (Int.ediv k1 10).toNat ≤ n :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (int_ediv_10_lt hk1) h1)
        have hdiv : Int.ediv k1 10 = Int.ediv k2 10 := ih _ _ hdiv_le hinit
        have hrec : ∀ k : Int, ¬ k < 10 → 10 * Int.ediv k 10 + Int.emod k 10 = k := by
          intro k hk
          have hk0 : 0 ≤ k := by omega
          have hk' : k = ↑k.toNat := (Int.toNat_of_nonneg hk0).symm
          rw [hk']
          have h1 : Int.ediv (↑k.toNat) 10 = ↑(k.toNat / 10) := rfl
          have h2 : Int.emod (↑k.toNat) 10 = ↑(k.toNat % 10) := rfl
          rw [h1, h2]; omega
        have hrec1 := hrec k1 hk1
        have hrec2 := hrec k2 hk2
        omega

private theorem intDigitsSpec_inj {k1 k2 : Int} (h : intDigitsSpec k1 = intDigitsSpec k2) :
    k1 = k2 :=
  intDigitsSpec_inj_aux k1.toNat k1 k2 (Nat.le_refl _) h

private theorem encodeIntList_inj : ∀ {xs ys : List Int},
    O_NEST_1.encodeList (xs.map Val.int) = O_NEST_1.encodeList (ys.map Val.int) → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [O_NEST_1.encodeList] at h
  | _ :: _, [], h => by simp [O_NEST_1.encodeList] at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, O_NEST_1.encodeList, Val.con.injEq, true_and, List.cons.injEq,
      Val.int.injEq] at h
    rcases h with ⟨rfl, hrest, _⟩
    rw [encodeIntList_inj hrest]

private theorem eval_append_list : ∀ (xs ys : List Val),
    Eval prog [("xs", O_NEST_1.encodeList xs), ("ys", O_NEST_1.encodeList ys)]
      fn_append.body (Result.val (O_NEST_1.encodeList (xs ++ ys)))
  | [], ys =>
      Eval.matchE _ _ _ _ _ (Eval.var _ "xs" _ rfl)
        (MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl (Eval.var _ "ys" _ rfl))
  | x :: xs, ys =>
      Eval.matchE _ _ _ _ _ (Eval.var _ "xs" _ rfl)
        (MatchClause.conMiss _ _ _ _ _ _ _ (fun _ heq => by injection heq with h; exact absurd h (by decide))
          (MatchClause.conHit _ _ _ _ _ _ [x, O_NEST_1.encodeList xs] _ rfl rfl
            (Eval.con _ "Cons" _ _
              (EvalList.cons _ _ _ x _ (Eval.var _ "x" _ rfl)
                (EvalList.cons _ _ _ _ _
                  (Eval.global _ "append" _ [O_NEST_1.encodeList xs, O_NEST_1.encodeList ys] fn_append _
                    (EvalList.cons _ _ _ _ _ (Eval.var _ "rest" _ rfl)
                      (EvalList.cons _ _ _ _ _ (Eval.var _ "ys" _ rfl) (EvalList.nil _)))
                    rfl rfl (eval_append_list xs ys))
                  (EvalList.nil _))))))

private theorem eval_int_digits_canon : ∀ (n : Nat) (k : Int),
    k.toNat ≤ n →
    Eval prog [("n", Val.int k)] fn_int_digits.body
      (Result.val (O_NEST_1.encodeList ((intDigitsSpec k).map Val.int))) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk10 : k < 10 := by omega
    rw [intDigitsSpec_eq k]; simp only [hk10, ↓reduceIte]
    exact Eval.matchE _ _ _ _ _
      (Eval.prim _ "<" _ [Val.int k, Val.int 10] _
        (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl)
          (EvalList.cons _ _ _ _ _ (Eval.int _ 10) (EvalList.nil _)))
        (by simp [evalPrim, hk10, boolVal]))
      (MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
        (Eval.con _ "Cons" _ _
          (EvalList.cons _ _ _ _ _
            (Eval.prim _ "+" _ [Val.int 48, Val.int k] _
              (EvalList.cons _ _ _ _ _ (Eval.int _ 48)
                (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl) (EvalList.nil _))) rfl)
            (EvalList.cons _ _ _ _ _ (Eval.con _ "Nil" [] [] (EvalList.nil _)) (EvalList.nil _)))))
  | succ n ih =>
    intro k hk
    by_cases hk10 : k < 10
    · rw [intDigitsSpec_eq k]; simp only [hk10, ↓reduceIte]
      exact Eval.matchE _ _ _ _ _
        (Eval.prim _ "<" _ [Val.int k, Val.int 10] _
          (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl)
            (EvalList.cons _ _ _ _ _ (Eval.int _ 10) (EvalList.nil _)))
          (by simp [evalPrim, hk10, boolVal]))
        (MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
          (Eval.con _ "Cons" _ _
            (EvalList.cons _ _ _ _ _
              (Eval.prim _ "+" _ [Val.int 48, Val.int k] _
                (EvalList.cons _ _ _ _ _ (Eval.int _ 48)
                  (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl) (EvalList.nil _))) rfl)
              (EvalList.cons _ _ _ _ _ (Eval.con _ "Nil" [] [] (EvalList.nil _)) (EvalList.nil _)))))
    · rw [intDigitsSpec_eq k]; simp only [hk10, ↓reduceIte, List.map_append]
      have hdiv_le : (Int.ediv k 10).toNat ≤ n :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (int_ediv_10_lt hk10) hk)
      refine Eval.matchE _ _ _ _ _
        (Eval.prim _ "<" _ [Val.int k, Val.int 10] _
          (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl)
            (EvalList.cons _ _ _ _ _ (Eval.int _ 10) (EvalList.nil _)))
          (by simp [evalPrim, hk10, boolVal]))
        (MatchClause.conMiss _ _ _ _ _ _ _ (fun _ heq => by injection heq with h; exact absurd h (by decide))
          (MatchClause.conHit _ _ _ _ _ _ [] _ rfl rfl
            (Eval.global _ "append" _
              [O_NEST_1.encodeList ((intDigitsSpec (Int.ediv k 10)).map Val.int),
               O_NEST_1.encodeList [Val.int (48 + Int.emod k 10)]]
              fn_append _
              (EvalList.cons _ _ _ _ _
                (Eval.global _ "int-digits" _ [Val.int (Int.ediv k 10)] fn_int_digits _
                  (EvalList.cons _ _ _ _ _
                    (Eval.prim _ "div" _ [Val.int k, Val.int 10] _
                      (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl)
                        (EvalList.cons _ _ _ _ _ (Eval.int _ 10) (EvalList.nil _))) rfl)
                    (EvalList.nil _))
                  rfl rfl (ih (Int.ediv k 10) hdiv_le))
                (EvalList.cons _ _ _ _ _
                  (Eval.con _ "Cons" _ _
                    (EvalList.cons _ _ _ _ _
                      (Eval.prim _ "+" _ [Val.int 48, Val.int (Int.emod k 10)] _
                        (EvalList.cons _ _ _ _ _ (Eval.int _ 48)
                          (EvalList.cons _ _ _ _ _
                            (Eval.prim _ "mod" _ [Val.int k, Val.int 10] _
                              (EvalList.cons _ _ _ _ _ (Eval.var _ "n" _ rfl)
                                (EvalList.cons _ _ _ _ _ (Eval.int _ 10) (EvalList.nil _))) rfl)
                            (EvalList.nil _))) rfl)
                      (EvalList.cons _ _ _ _ _ (Eval.con _ "Nil" [] [] (EvalList.nil _)) (EvalList.nil _))))
                  (EvalList.nil _)))
              rfl rfl (eval_append_list _ _))))

private theorem eval_int_digits_spec (k : Int) (ds : Val)
    (h : Eval prog [("n", Val.int k)] fn_int_digits.body (Result.val ds)) :
    ds = O_NEST_1.encodeList ((intDigitsSpec k).map Val.int) := by
  have heq := eval_det h (eval_int_digits_canon k.toNat k (Nat.le_refl _))
  injection heq

private theorem encodeList_int_eq_encodeIntList : ∀ (xs : List Int),
    O_NEST_1.encodeList (xs.map Val.int) = O_ENV_1.encodeIntList xs
  | [] => rfl
  | x :: rest => by simp [O_NEST_1.encodeList, O_ENV_1.encodeIntList, encodeList_int_eq_encodeIntList rest]

private theorem encodeList_ind_eq_nest : ∀ (xs : List Val),
    O_IND.encodeList xs = O_NEST_1.encodeList xs
  | [] => rfl
  | x :: rest => by simp [O_IND.encodeList, O_NEST_1.encodeList, encodeList_ind_eq_nest rest]

private theorem strNameAppend_isName {first : Val} {pfx : List Int} {k : Int} {ds ap : Val}
    (hfirst : IsNameModel first)
    (hds : ds = O_NEST_1.encodeList ((intDigitsSpec k).map Val.int))
    (hap : Eval prog [("xs", O_NEST_1.encodeList (pfx.map Val.int)), ("ys", ds)] fn_append.body (Result.val ap)) :
    IsNameModel (Val.con "Str" [first, ap]) := by
  rcases hfirst with ⟨nm, rfl⟩
  subst hds
  have heq := eval_det hap (eval_append_list (pfx.map Val.int) ((intDigitsSpec k).map Val.int))
  injection heq with hap_eq
  rw [hap_eq, ← List.map_append, encodeList_int_eq_encodeIntList]
  exact ⟨.str nm (pfx ++ intDigitsSpec k), rfl⟩

/-- Parameterized `O-NEST-1` semantic interface on `Lean4Lisp.Kernel.prog`.
    Instantiated once with trivial `EnvOk`/`HasType` to prove name preservation of
    `nested-translate`, and once with `EnvOkModel` + `O_IND_5_stage_sound` for the
    full nested inductive soundness theorem. -/
def nestSemModelAux (envOk : Val → Prop) (hasType : Val → Val → Val → Val → Val → Prop)
    (hST : ∀ {E us np names pctx lvl types ctors isRec isRefl ax E'},
      envOk E →
      (∃ tsL, types = O_NEST_1.encodeList tsL ∧
        ∀ t ∈ tsL, ∀ tn ty tele nidx cs, t = Val.con "TypeInfo" [tn, ty, tele, nidx, cs] → IsNameModel tn) →
      Eval prog [("env", E), ("blk", Val.con "Block" [us, np, names, pctx, lvl, types, ctors]),
                 ("is-rec", isRec), ("is-refl", isRefl), ("axioms", ax)]
        fn_stage_types.body (Result.val E') → envOk E')
    (hSC : ∀ {E us np names pctx lvl types ctors ax E'},
      envOk E →
      (∃ csL, ctors = O_NEST_1.encodeList csL ∧
        ∀ c ∈ csL, ∀ cn ty o ci ct nf lv po idx,
          c = Val.con "CtorInfo" [cn, ty, o, ci, ct, nf, lv, po, idx] → IsNameModel cn) →
      Eval prog [("env", E), ("blk", Val.con "Block" [us, np, names, pctx, lvl, types, ctors]), ("axioms", ax)]
        fn_stage_ctors.body (Result.val E') → envOk E')
    (hSR : ∀ {E gens E'},
      envOk E →
      (∃ gensL, gens = O_NEST_1.encodeList gensL ∧
        ∀ g ∈ gensL, ∀ c rts rn k us ty v ht hint ax ok,
          g = Val.con "GenRec" [c, rts] →
          c = Val.con "Constant" [rn, k, us, ty, v, ht, hint, ax, ok] → IsNameModel rn) →
      Eval prog [("env", E), ("gens", gens)] fn_stage_recs.body (Result.val E') → envOk E') :
    O_NEST_1.NestSem prog where
  IsName := IsNameModel
  EnvOk := envOk
  EnvLookup := EnvLookupModel
  HasType := hasType
  CtorParamsOk := fun E us ty p_n pctx =>
    ∃ ctx body, Eval prog
      (List.zip fn_ctor_params.params
        [Val.con "Scope" [E, us, ctx], ty, Val.int 0, p_n, Val.con "Scope" [E, us, pctx]])
      fn_ctor_params.body (Result.val body)
  BlockAxioms := fun E origs names ax =>
    Eval prog (List.zip fn_block_axioms.params [E, origs, names]) fn_block_axioms.body (Result.val ax)
  StageTypes := fun E blk isRec isRefl ax E' =>
    Eval prog [("env", E), ("blk", blk), ("is-rec", isRec), ("is-refl", isRefl), ("axioms", ax)]
      fn_stage_types.body (Result.val E')
  StageCtors := fun E blk ax E' =>
    Eval prog [("env", E), ("blk", blk), ("axioms", ax)] fn_stage_ctors.body (Result.val E')
  StageRecs := fun E gens E' =>
    Eval prog [("env", E), ("gens", gens)] fn_stage_recs.body (Result.val E')
  SelfCheckOk := fun E gens =>
    ∃ v, Eval prog [("env3", E), ("gens", gens)] fn_self_check.body (Result.val v)
  ClaimsOk := fun E blk claims gens isRec isRefl k nn =>
    ∃ v, Eval prog [("env3", E), ("blk", blk), ("claims", claims), ("gens", gens),
                    ("is-rec", isRec), ("is-refl", isRefl), ("k", k), ("nnested", Val.int nn)]
      fn_compare_claims.body (Result.val v)
  RecName := fun n rn => Eval prog [("n", n)] fn_rec_name.body (Result.val rn)
  IntDigits := fun k ds => ds = O_NEST_1.encodeList ((intDigitsSpec k).map Val.int)
  TypeNames := fun ts ns => Eval prog [("types", ts)] fn_type_names.body (Result.val ns)
  CtorNamesOfTypes := fun ts ns => Eval prog [("types", ts)] fn_ctor_names_of_types.body (Result.val ns)
  ParamsAsLevels := fun us ls => Eval prog [("us", us)] fn_params_as_levels.body (Result.val ls)
  HeadLevels := fun e ls => Eval prog [("e", e)] fn_head_levels.body (Result.val ls)
  ScopeCtx := fun sp ctx => Eval prog [("s", sp)] fn_scope_ctx.body (Result.val ctx)
  envLookupNone := envLookup_of_none
  envLookupSome := envLookup_of_some
  stageTypesEnvOk := hST
  stageCtorsEnvOk := hSC
  stageRecsEnvOk := hSR
  recKNameIsName := fun hfirst hds hap => strNameAppend_isName (pfx := [114, 101, 99, 95]) hfirst hds hap
  auxNameIsName := fun hfirst hds hap => strNameAppend_isName (pfx := [97, 117, 120, 95]) hfirst hds hap
  numNameIsName := fun {_} {i} ⟨nm, h⟩ => ⟨.num nm i, by subst h; rfl⟩
  intDigitsInj := by
    intro k1 k2 d h1 h2
    rw [h1] at h2
    exact intDigitsSpec_inj (encodeIntList_inj h2)

theorem nestProg_KCModel_aux {envOk : Val → Prop} {hasType : Val → Val → Val → Val → Val → Prop}
    {hST hSC hSR}
    (hInf : ∀ {d E us ctx e T}, lookupProg prog "infer" = some d →
      d.params.length = 2 →
      Eval prog (List.zip d.params [Val.con "Scope" [E, us, ctx], e]) d.body (Result.val T) →
      hasType E us ctx e T)
    (hSort : ∀ {d E us ctx T u}, lookupProg prog "ensure-sort" = some d →
      d.params.length = 2 →
      Eval prog (List.zip d.params [Val.con "Scope" [E, us, ctx], T]) d.body (Result.val u) →
      ∀ {e}, hasType E us ctx e T → hasType E us ctx e (Val.con "Sort" [u])) :
    O_NEST_1.NestProg prog (nestSemModelAux envOk hasType hST hSC hSR) where
  l_not := rfl
  l_int_lt_eq := rfl
  l_length := rfl
  l_member_p := rfl
  l_all_p := rfl
  l_nth := rfl
  l_take := rfl
  l_drop := rfl
  l_append := rfl
  l_zip_pairs := rfl
  l_app_head := rfl
  l_app_args := rfl
  l_apply_args := rfl
  l_fvar_range := rfl
  l_mentions_p := rfl
  l_bvars_below_p := rfl
  l_instantiate := rfl
  l_instantiate_levels := rfl
  l_open_body := rfl
  l_abstract := rfl
  l_empty_context := rfl
  l_scope_depth := rfl
  l_scope_push := rfl
  l_close_pis := rfl
  l_env_lookup := rfl
  l_lookup_kind := rfl
  l_constant_name := rfl
  l_constant_kind := rfl
  l_constant_uparams := rfl
  l_constant_type := rfl
  l_max_auxes := rfl
  l_nested_translate := rfl
  l_param_scope := rfl
  l_strip_params := rfl
  l_original_bodies := rfl
  l_original_ctor_bodies := rfl
  l_translate_types := rfl
  l_translate_ctors := rfl
  l_translate_auxes := rfl
  l_aux_ctor_bodies := rfl
  l_map_list := rfl
  l_walk := rfl
  l_walk2 := rfl
  l_occurrence := rfl
  l_block_and_aux_names := rfl
  l_aux_names := rfl
  l_find_aux := rfl
  l_aux_app := rfl
  l_make_auxes := rfl
  l_make_aux_list := rfl
  l_nest_env := rfl
  l_aux_ctors := rfl
  l_fresh_aux_name := rfl
  l_aux_ctor_names := rfl
  l_taken_names := rfl
  l_all_aux_ctor_names := rfl
  l_translated_types := rfl
  l_translated_auxes := rfl
  l_close_ctors := rfl
  l_body_pairs := rfl
  l_map2 := rfl
  l_restore_open := rfl
  l_restore_app := rfl
  l_restore_node := rfl
  l_restore_closed := rfl
  l_rec_k_name := rfl
  l_aux_of_type := rfl
  l_aux_of_ctor := rfl
  l_aux_ctor_of := rfl
  l_aux_rec_index := rfl
  l_tr_auxes := rfl
  l_tr_p := rfl
  l_tr_first := rfl
  l_tr_aux_names := rfl
  l_check_nested_fresh := rfl
  l_finish_nested := rfl
  l_original_view := rfl
  l_original_type_infos := rfl
  l_original_ctor_infos := rfl
  l_ctor_specs := rfl
  l_check_original_ctors := rfl
  l_check_bodies := rfl
  l_restore_gens := rfl
  l_restore_gen := rfl
  l_restore_rules := rfl
  inferSound := hInf
  ensureSortSound := hSort
  ctorParamsSound := by
    intro d E us ctx ty p_n pctx body hl _ h
    have h0 : lookupProg prog "ctor-params" = some fn_ctor_params := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact ⟨ctx, body, h⟩
  blockAxiomsSound := by
    intro d E origs names ax hl _ h
    have h0 : lookupProg prog "block-axioms" = some fn_block_axioms := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact h
  stageTypesSound := by
    intro d E blk isRec isRefl ax E' hl _ h
    have h0 : lookupProg prog "stage-types" = some fn_stage_types := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact h
  stageCtorsSound := by
    intro d E blk ax E' hl _ h
    have h0 : lookupProg prog "stage-ctors" = some fn_stage_ctors := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact h
  stageRecsSound := by
    intro d E gens E' hl _ h
    have h0 : lookupProg prog "stage-recs" = some fn_stage_recs := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact h
  selfCheckSound := by
    intro d E gens v hl _ h
    have h0 : lookupProg prog "self-check" = some fn_self_check := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact ⟨v, h⟩
  compareClaimsSound := by
    intro d E blk claims gens isRec isRefl k nn v hl _ h
    have h0 : lookupProg prog "compare-claims" = some fn_compare_claims := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact ⟨v, h⟩
  recNameSound := by
    intro d n rn hl _ h
    have h0 : lookupProg prog "rec-name" = some fn_rec_name := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact h
  intDigitsSound := by
    intro d k ds hl _ h
    have h0 : lookupProg prog "int-digits" = some fn_int_digits := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact eval_int_digits_spec k ds h
  typeNamesSound := by
    intro d ts ns hl _ h
    have h0 : lookupProg prog "type-names" = some fn_type_names := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact h
  ctorNamesOfTypesSound := by
    intro d ts ns hl _ h
    have h0 : lookupProg prog "ctor-names-of-types" = some fn_ctor_names_of_types := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact h
  paramsAsLevelsSound := by
    intro d us ls hl _ h
    have h0 : lookupProg prog "params-as-levels" = some fn_params_as_levels := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact h
  headLevelsSound := by
    intro d e ls hl _ h
    have h0 : lookupProg prog "head-levels" = some fn_head_levels := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact h
  scopeCtxSound := by
    intro d sp ctx hl _ h
    have h0 : lookupProg prog "scope-ctx" = some fn_scope_ctx := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact h

private theorem eval_nested_translate_names_ok_model {E us np sp origs auxes ttypes bodies : Val} {tsL tsL' : List Val}
    (hts : ∀ t ∈ tsL, ∀ tn tty cs, t = Val.con "IndType" [tn, tty, cs] →
      IsNameModel tn ∧ ∀ csL, cs = O_IND.encodeList csL → ∀ c ∈ csL, ∀ cn cty, c = Val.con "IndCtor" [cn, cty] → IsNameModel cn)
    (h : Eval prog [("env", E), ("us", us), ("p", np), ("types", O_IND.encodeList tsL)]
      fn_nested_translate.body (Result.val (Val.con "Some" [Val.con "Translation" [sp, origs, auxes, ttypes, bodies]])))
    (htt : ttypes = O_IND.encodeList tsL') :
    ∀ t ∈ tsL', ∀ tn tty cs, t = Val.con "IndType" [tn, tty, cs] →
      IsNameModel tn ∧ ∀ csL, cs = O_IND.encodeList csL → ∀ c ∈ csL, ∀ cn cty, c = Val.con "IndCtor" [cn, cty] → IsNameModel cn := by
  let hpNames := nestProg_KCModel_aux (envOk := fun _ => True) (hasType := fun _ _ _ _ _ => True)
    (hST := fun _ _ _ => trivial) (hSC := fun _ _ _ => trivial) (hSR := fun _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
  rw [encodeList_ind_eq_nest] at h htt
  have hts' : ∀ t ∈ tsL, ∀ tn tty cs, t = Val.con "IndType" [tn, tty, cs] →
      IsNameModel tn ∧ ∀ csL, cs = O_NEST_1.encodeList csL → ∀ c ∈ csL, ∀ cn cty, c = Val.con "IndCtor" [cn, cty] → IsNameModel cn := by
    intro t ht tn tty cs hteq
    refine ⟨(hts t ht tn tty cs hteq).1, fun csL hcs => ?_⟩
    rw [← encodeList_ind_eq_nest] at hcs
    exact (hts t ht tn tty cs hteq).2 csL hcs
  have hres := O_NEST_1.O_NEST_1_translate_names_ok hpNames hts' h htt
  intro t ht tn tty cs hteq
  refine ⟨(hres t ht tn tty cs hteq).1, fun csL hcs => ?_⟩
  rw [encodeList_ind_eq_nest] at hcs
  exact (hres t ht tn tty cs hteq).2 csL hcs

-- Base `IndSem` for non-nested sub-functions of `inductive.kc` (used to discharge `NestSem`)

def indSemStageWF (TT : O_CORE.TypeTheory prog) (WFVal : Val → Prop) : O_IND.IndSem prog where
  HasType := HasTypeCtxWF TT WFVal
  DefEq   := DefEqCtxWF TT WFVal
  LevelEquiv := fun a b =>
    ∀ al bl : O_LVL_2.MLevel, a = O_LVL_2.encodeLevel al → b = O_LVL_2.encodeLevel bl → ∀ V, al.eval V = bl.eval V
  LevelLeq := fun a b =>
    ∀ al bl : O_LVL_2.MLevel, a = O_LVL_2.encodeLevel al → b = O_LVL_2.encodeLevel bl → ∀ V, al.eval V ≤ bl.eval V
  LevelInst := LevelInstModel
  IsName := IsNameModel
  EnvOk := EnvOkModel
  EnvLookup := EnvLookupModel
  EnvInsert := EnvInsertModel
  UparamsOk := O_DECL_1.UParamsOk
  Closed := fun e => ∀ me : O_SUB_1_2.MExpr, e = O_SUB_1_2.encodeExpr me → O_DECL_1.ExprClosed me
  AxiomsOf := AxiomsOfModel
  NestedTranslate := fun _ _ _ types opt =>
    match opt with
    | none => True
    | some tr =>
        ∀ tsL sp origs auxes ttypes bodies tsL',
          types = O_IND.encodeList tsL →
          tr = Val.con "Translation" [sp, origs, auxes, ttypes, bodies] →
          ttypes = O_IND.encodeList tsL' →
          BlockNamesOkModel tsL → BlockNamesOkModel tsL'
  NestedFresh := fun _ _ _ _ => True
  FinishNested := fun _ _ _ _ _ _ _ _ _ => True
  levelEquivSound := fun h al bl ha hb => by subst ha; subst hb; exact level_equiv_sound_model al bl h
  levelLeqSound := fun h al bl ha hb => by subst ha; subst hb; exact level_leq_sound_model al bl h
  levelInstSound := levelInstSound_model
  envLookupNone := envLookup_of_none
  envLookupSome := envLookup_of_some
  envInsertSound := envInsertSound_model
  recNameIsName := fun ⟨nm, h⟩ => ⟨.str nm [114, 101, 99], by subst h; rfl⟩
  nestedTranslateNames := fun hts hnt htt => hnt _ _ _ _ _ _ _ rfl rfl htt hts

private theorem eval_seq_eq {a b r : Val}
    (h : Eval prog [("a", a), ("b", b)] fn_seq.body (Result.val r)) : r = b := by
  unfold fn_seq at h; dsimp only at h
  cases h with
  | var _ _ _ hl => simp [lookupEnv] at hl; exact hl.symm

theorem indProg_stage_wf {TT : O_CORE.TypeTheory prog} {WFVal : Val → Prop}
    (hcore : O_CORE.CoreProg prog TT WFVal) :
    O_IND.IndProg prog (indSemStageWF TT WFVal) where
  l_not := rfl
  l_length := rfl
  l_list_p := rfl
  l_member_p := rfl
  l_distinct_p := rfl
  l_all_p := rfl
  l_nth := rfl
  l_take := rfl
  l_drop := rfl
  l_append := rfl
  l_reverse := rfl
  l_reverse_onto := rfl
  l_position := rfl
  l_position_from := rfl
  l_zip_pairs := rfl
  l_name_p := rfl
  l_level_equiv := rfl
  l_level_lt_eq := rfl
  l_level_instantiate := rfl
  l_app_head := rfl
  l_app_args := rfl
  l_apply_args := rfl
  l_fvar_range := rfl
  l_mentions_p := rfl
  l_open_body := rfl
  l_abstract := rfl
  l_empty_context := rfl
  l_scope_env := rfl
  l_scope_ctx := rfl
  l_scope_depth := rfl
  l_scope_push := rfl
  l_scope_local := rfl
  l_local_type := rfl
  l_push_locals := rfl
  l_open_pis := rfl
  l_close_pis := rfl
  l_close_lams := rfl
  l_close_binders := rfl
  l_env_lookup := rfl
  l_env_insert := rfl
  l_lookup_kind := rfl
  l_constant_name := rfl
  l_constant_kind := rfl
  l_constant_uparams := rfl
  l_constant_type := rfl
  l_projectable_p := rfl
  l_structure_like_p := rfl
  l_ctor_num_fields := rfl
  l_inductive_prop_p := rfl
  l_check_inductive := rfl
  l_check_block := rfl
  l_rec_name := rfl
  l_map_rec_names := rfl
  l_type_names := rfl
  l_ctor_names := rfl
  l_ctor_names_of_types := rfl
  l_check_block_fresh := rfl
  l_check_num_params := rfl
  l_check_block_closed := rfl
  l_check_ctors_closed := rfl
  l_check_types := rfl
  l_check_more_types := rfl
  l_check_type := rfl
  l_open_params := rfl
  l_open_indices := rfl
  l_stage_types := rfl
  l_stage_type_list := rfl
  l_stage_ctors := rfl
  l_stage_ctor_list := rfl
  l_stage_recs := rfl
  l_with_ctors := rfl
  l_block_axioms := rfl
  l_check_ctors := rfl
  l_check_ctors_for := rfl
  l_check_type_ctors := rfl
  l_check_type_ctors_for := rfl
  l_check_ctor_list := rfl
  l_check_ctor_list_for := rfl
  l_check_ctor := rfl
  l_check_ctor_for := rfl
  l_ctor_params := rfl
  l_ctor_fields := rfl
  l_ctor_fields_for := rfl
  l_positivity := rfl
  l_nested_p := rfl
  l_block_occurrence := rfl
  l_type_nindices := rfl
  l_params_as_levels := rfl
  l_check_result := rfl
  l_block_rec_p := rfl
  l_block_reflexive_p := rfl
  l_large_elim_p := rfl
  l_fields_elim_ok_p := rfl
  l_fields_elim_ok_from_p := rfl
  l_k_like_p := rfl
  l_elim_name := rfl
  l_claimed_elim_name := rfl
  l_fresh_uparam := rfl
  l_fresh_uparam_from := rfl
  l_generate_recursors := rfl
  l_generate_recursors_for := rfl
  l_gen_recs := rfl
  l_gen_recs_for := rfl
  l_gen_rec := rfl
  l_gen_rec_for := rfl
  l_block_level := rfl
  l_block_impredicative32_p := rfl
  l_block_large32_p := rfl
  l_block_k32_p := rfl
  l_validate_flags32 := rfl
  l_ctors_of := rfl
  l_self_check := rfl
  l_rules_typed_p := rfl
  l_compare_claims := rfl
  l_claim_eq := rfl
  l_compare_types := rfl
  l_compare_type_list := rfl
  l_checks := rfl
  l_compare_ctors := rfl
  l_ctor_claim_names := rfl
  l_find_ctor_info := rfl
  l_compare_ctor_list := rfl
  l_compare_recs := rfl
  l_compare_gens := rfl
  l_rec_claims_named := rfl
  l_compare_rec := rfl
  l_compare_rules := rfl
  l_claimed_expr_eq := rfl
  seqSound := by
    intro a b r d hl _ h
    have h0 : lookupProg prog "seq" = some fn_seq := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact eval_seq_eq h
  whnfSound := by
    intro E Δ ctx e w d hl _ h Γ hctx hws hwe _; subst hctx
    have h0 : lookupProg prog "whnf" = some fn_whnf := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact O_CORE.O_RED_1_whnf_sound_wf hcore hws hwe h
  defeqSound := by
    intro E Δ ctx a b d hl _ h Γ hctx hws hwa hwb; subst hctx
    have h0 : lookupProg prog "defeq" = some fn_defeq := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact O_CORE.O_CONV_1_defeq_sound_wf hcore hws hwa hwb h
  inferSound := by
    intro E Δ ctx e T d hl _ h Γ hctx hws hwe; subst hctx
    have h0 : lookupProg prog "infer" = some fn_infer := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    rcases O_CORE.eval_to_evalN h with ⟨n, hn⟩
    refine ⟨hcore.wf_eval hcore.l_infer (by simp) (fun v hv => by
        cases hv with | head => exact hws | tail _ hv1 => cases hv1 with | head => exact hwe | tail _ h0 => cases h0) hn,
      O_CORE.O_INF_1_infer_sound_wf hcore hws hwe h⟩
  ensureSortSound := by
    intro E Δ ctx ty u d hl _ h Γ hctx hws hwty _; subst hctx
    have h0 : lookupProg prog "ensure-sort" = some fn_ensure_sort := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact O_CORE.O_CONV_1_ensure_sort_sound_wf hcore hws hwty h
  checkUparamsSound := by
    intro us r d hl _ h
    have h0 : lookupProg prog "check-uparams" = some fn_check_uparams := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact O_DECL_1.eval_check_uparams_inv declProg_KCModel h
  checkClosedSound := by
    intro e r d hl _ h me hme; subst hme
    have h0 : lookupProg prog "check-closed" = some fn_check_closed := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact O_DECL_1.eval_check_closed_inv declProg_KCModel h
  allowedAssumptionsSound := by
    intro E axs r d hl _ h
    have h0 : lookupProg prog "allowed-assumptions" = some fn_allowed_assumptions := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    exact allowedAssumptionsSound_model h
  nestedTranslateNone := fun _ _ _ => trivial
  nestedTranslateSome := by
    intro E us np types tr d hl _ h
    have h0 : lookupProg prog "nested-translate" = some fn_nested_translate := rfl
    rw [h0] at hl; injection hl with hd; subst hd
    intro tsL sp origs auxes ttypes bodies tsL' htsL htr htt hnames
    subst htsL; subst htr
    exact eval_nested_translate_names_ok_model hnames h htt
  checkNestedFreshSound := fun _ _ _ => trivial
  finishNestedSound := fun _ _ _ => trivial

/-- Semantic interface for `O-NEST-1` on `Lean4Lisp.Kernel.prog`, fully discharged
    by `O-ENV-1`, `O-CORE`, and `O-IND` (`indProg_stage`). -/
def nestSemModelWF {TT : O_CORE.TypeTheory prog} {WFVal : Val → Prop}
    (hcore : O_CORE.CoreProg prog TT WFVal) : O_NEST_1.NestSem prog :=
  nestSemModelAux EnvOkModel (HasTypeCtxWF TT WFVal)
    (fun hok hnames h => by
      rcases hnames with ⟨tsL, rfl, htsL⟩
      exact (O_IND.O_IND_5_stage_sound (indProg_stage_wf hcore)).1 hok
        ⟨tsL, (encodeList_ind_eq_nest tsL).symm, htsL⟩ h)
    (fun hok hnames h => by
      rcases hnames with ⟨csL, rfl, hcsL⟩
      exact (O_IND.O_IND_5_stage_sound (indProg_stage_wf hcore)).2.1 hok
        ⟨csL, (encodeList_ind_eq_nest csL).symm, hcsL⟩ h)
    (fun hok hnames h => by
      rcases hnames with ⟨gensL, rfl, hgensL⟩
      exact (O_IND.O_IND_5_stage_sound (indProg_stage_wf hcore)).2.2 hok
        ⟨gensL, (encodeList_ind_eq_nest gensL).symm, hgensL⟩ h)

theorem nestProg_KCModel_wf {TT : O_CORE.TypeTheory prog} {WFVal : Val → Prop}
    (hcore : O_CORE.CoreProg prog TT WFVal) :
    O_NEST_1.NestProg prog (nestSemModelWF hcore) :=
  nestProg_KCModel_aux
    (by
      intro d E us ctx e T hl _ h Γ hctx hws hwe; subst hctx
      have h0 : lookupProg prog "infer" = some fn_infer := rfl
      rw [h0] at hl; injection hl with hd; subst hd
      rcases O_CORE.eval_to_evalN h with ⟨n, hn⟩
      refine ⟨hcore.wf_eval hcore.l_infer (by simp) (fun v hv => by
          cases hv with | head => exact hws | tail _ hv1 => cases hv1 with | head => exact hwe | tail _ h0 => cases h0) hn,
        O_CORE.O_INF_1_infer_sound_wf hcore hws hwe h⟩)
    (by
      intro d E us ctx T u hl _ h e hty Γ hctx hws hwe; subst hctx
      have h0 : lookupProg prog "ensure-sort" = some fn_ensure_sort := rfl
      rw [h0] at hl; injection hl with hd; subst hd
      rcases hty Γ rfl hws hwe with ⟨hT_wf, hty_tt⟩
      rcases O_CORE.eval_to_evalN h with ⟨n, hn⟩
      have hu_wf : WFVal u := hcore.wf_eval hcore.l_ensure_sort (by simp) (fun v hv => by
        cases hv with | head => exact hws | tail _ hv1 => cases hv1 with | head => exact hT_wf | tail _ h0 => cases h0) hn
      refine ⟨hcore.wf_con "Sort" [u] (by decide) (by decide) (by decide) (fun v hv => by
          cases hv with | head => exact hu_wf | tail _ h0 => cases h0),
        TT.t_conv hty_tt (O_CORE.O_CONV_1_ensure_sort_sound_wf hcore hws hT_wf h)⟩)

/-! ### 9. Full `IndSem` and `IndProg` on `Lean4Lisp.Kernel.prog` (with `O-NEST-1` wired in) -/

/-- Declarative auxiliary-recursor freshness specification for `check-nested-fresh` (O-NEST-1, I-FRESH):
    every auxiliary recursor index `i` with `k ≤ i ≤ auxesL.length` has a fresh name `n`
    absent from both `E` and `allNamesL`. -/
def NestedFreshModel (E tr allNames : Val) (k : Int) : Prop :=
  ∀ (sp n0 ty0 cs0 rest types bodies : Val) (auxesL allNamesL : List Val),
    tr = Val.con "Translation" [sp, Val.con "Cons" [Val.con "IndType" [n0, ty0, cs0], rest],
                                O_NEST_1.encodeList auxesL, types, bodies] →
    allNames = O_NEST_1.encodeList allNamesL →
    ∀ i : Int, k ≤ i → i ≤ (auxesL.length : Int) →
      ∃ n : Val, EnvLookupModel E n none ∧ n ∉ allNamesL

/-- Full inductive semantic interface on `Lean4Lisp.Kernel.prog`, plugging in the real
    `O-NEST-1` soundness theorems (`O_NEST_1_finish_nested_sound`,
    `O_NEST_1_check_nested_fresh_sound`) for nested inductive blocks. -/
def indSemModelWF {TT : O_CORE.TypeTheory prog} {WFVal : Val → Prop}
    (hcore : O_CORE.CoreProg prog TT WFVal) : O_IND.IndSem prog where
  HasType := HasTypeCtxWF TT WFVal
  DefEq   := DefEqCtxWF TT WFVal
  LevelEquiv := fun a b =>
    ∀ al bl : O_LVL_2.MLevel, a = O_LVL_2.encodeLevel al → b = O_LVL_2.encodeLevel bl → ∀ V, al.eval V = bl.eval V
  LevelLeq := fun a b =>
    ∀ al bl : O_LVL_2.MLevel, a = O_LVL_2.encodeLevel al → b = O_LVL_2.encodeLevel bl → ∀ V, al.eval V ≤ bl.eval V
  LevelInst := LevelInstModel
  IsName := IsNameModel
  EnvOk := EnvOkModel
  EnvLookup := EnvLookupModel
  EnvInsert := EnvInsertModel
  UparamsOk := O_DECL_1.UParamsOk
  Closed := fun e => ∀ me : O_SUB_1_2.MExpr, e = O_SUB_1_2.encodeExpr me → O_DECL_1.ExprClosed me
  AxiomsOf := AxiomsOfModel
  NestedTranslate := NestedTranslateModel
  NestedFresh := NestedFreshModel
  FinishNested := fun E tr blk gens isRec isRefl k claims res =>
    ∀ sp origsL auxesL ttypes bodiesL us pv names pctx lvl typesL ctorsL gensL E5,
      EnvOkModel E →
      (∀ t ∈ origsL, ∀ tn tty cs, t = Val.con "IndType" [tn, tty, cs] →
        IsNameModel tn ∧ ∀ csL, cs = O_NEST_1.encodeList csL → ∀ c ∈ csL, ∀ cn cty, c = Val.con "IndCtor" [cn, cty] → IsNameModel cn) →
      (∀ g ∈ gensL, ∀ c rts rn k' us' ty' v ht hint ax ok,
        g = Val.con "GenRec" [c, rts] → c = Val.con "Constant" [rn, k', us', ty', v, ht, hint, ax, ok] → IsNameModel rn) →
      tr = Val.con "Translation" [sp, O_NEST_1.encodeList origsL, O_NEST_1.encodeList auxesL, ttypes, O_NEST_1.encodeList bodiesL] →
      blk = Val.con "Block" [us, pv, names, pctx, lvl, O_NEST_1.encodeList typesL, O_NEST_1.encodeList ctorsL] →
      gens = O_NEST_1.encodeList gensL →
      res = Val.con "Ok" [E5] →
      EnvOkModel E5 ∧
      ∃ oblk orefl ogensL,
        (nestSemModelWF hcore).SelfCheckOk E5 (O_NEST_1.encodeList ogensL) ∧
        (nestSemModelWF hcore).ClaimsOk E5 oblk claims (O_NEST_1.encodeList ogensL) isRec orefl k (auxesL.length : Int)
  levelEquivSound := fun h al bl ha hb => by subst ha; subst hb; exact level_equiv_sound_model al bl h
  levelLeqSound := fun h al bl ha hb => by subst ha; subst hb; exact level_leq_sound_model al bl h
  levelInstSound := levelInstSound_model
  envLookupNone := envLookup_of_none
  envLookupSome := envLookup_of_some
  envInsertSound := envInsertSound_model
  recNameIsName := fun ⟨nm, h⟩ => ⟨.str nm [114, 101, 99], by subst h; rfl⟩
  nestedTranslateNames := by
    intro E us np tsL sp origs auxes ttypes bodies tsL' hts hnt htt
    rcases hnt tsL rfl with ⟨sp', origs', auxes', ttypes', bodies', htr, _, hpres⟩
    injection htr with _ hargs
    injection hargs with _ hargs2; injection hargs2 with _ hargs3
    injection hargs3 with _ hargs4; injection hargs4 with htt_eq _
    subst htt_eq
    exact hpres tsL' htt hts

def indSemModel (TT : O_CORE.TypeTheory prog) (LT : LiteralTheory TT) : O_IND.IndSem prog :=
  indSemModelWF (coreProg_KCModel TT LT)

theorem indProg_KCModel_wf {TT : O_CORE.TypeTheory prog} {WFVal : Val → Prop}
    (hcore : O_CORE.CoreProg prog TT WFVal) :
    O_IND.IndProg prog (indSemModelWF hcore) :=
  let hp := indProg_stage_wf hcore
  { l_not := hp.l_not
    l_length := hp.l_length
    l_list_p := hp.l_list_p
    l_member_p := hp.l_member_p
    l_distinct_p := hp.l_distinct_p
    l_all_p := hp.l_all_p
    l_nth := hp.l_nth
    l_take := hp.l_take
    l_drop := hp.l_drop
    l_append := hp.l_append
    l_reverse := hp.l_reverse
    l_reverse_onto := hp.l_reverse_onto
    l_position := hp.l_position
    l_position_from := hp.l_position_from
    l_zip_pairs := hp.l_zip_pairs
    l_name_p := hp.l_name_p
    l_level_equiv := hp.l_level_equiv
    l_level_lt_eq := hp.l_level_lt_eq
    l_level_instantiate := hp.l_level_instantiate
    l_app_head := hp.l_app_head
    l_app_args := hp.l_app_args
    l_apply_args := hp.l_apply_args
    l_fvar_range := hp.l_fvar_range
    l_mentions_p := hp.l_mentions_p
    l_open_body := hp.l_open_body
    l_abstract := hp.l_abstract
    l_empty_context := hp.l_empty_context
    l_scope_env := hp.l_scope_env
    l_scope_ctx := hp.l_scope_ctx
    l_scope_depth := hp.l_scope_depth
    l_scope_push := hp.l_scope_push
    l_scope_local := hp.l_scope_local
    l_local_type := hp.l_local_type
    l_push_locals := hp.l_push_locals
    l_open_pis := hp.l_open_pis
    l_close_pis := hp.l_close_pis
    l_close_lams := hp.l_close_lams
    l_close_binders := hp.l_close_binders
    l_env_lookup := hp.l_env_lookup
    l_env_insert := hp.l_env_insert
    l_lookup_kind := hp.l_lookup_kind
    l_constant_name := hp.l_constant_name
    l_constant_kind := hp.l_constant_kind
    l_constant_uparams := hp.l_constant_uparams
    l_constant_type := hp.l_constant_type
    l_projectable_p := hp.l_projectable_p
    l_structure_like_p := hp.l_structure_like_p
    l_ctor_num_fields := hp.l_ctor_num_fields
    l_inductive_prop_p := hp.l_inductive_prop_p
    l_check_inductive := hp.l_check_inductive
    l_check_block := hp.l_check_block
    l_rec_name := hp.l_rec_name
    l_map_rec_names := hp.l_map_rec_names
    l_type_names := hp.l_type_names
    l_ctor_names := hp.l_ctor_names
    l_ctor_names_of_types := hp.l_ctor_names_of_types
    l_check_block_fresh := hp.l_check_block_fresh
    l_check_num_params := hp.l_check_num_params
    l_check_block_closed := hp.l_check_block_closed
    l_check_ctors_closed := hp.l_check_ctors_closed
    l_check_types := hp.l_check_types
    l_check_more_types := hp.l_check_more_types
    l_check_type := hp.l_check_type
    l_open_params := hp.l_open_params
    l_open_indices := hp.l_open_indices
    l_stage_types := hp.l_stage_types
    l_stage_type_list := hp.l_stage_type_list
    l_stage_ctors := hp.l_stage_ctors
    l_stage_ctor_list := hp.l_stage_ctor_list
    l_stage_recs := hp.l_stage_recs
    l_with_ctors := hp.l_with_ctors
    l_block_axioms := hp.l_block_axioms
    l_check_ctors := hp.l_check_ctors
    l_check_ctors_for := hp.l_check_ctors_for
    l_check_type_ctors := hp.l_check_type_ctors
    l_check_type_ctors_for := hp.l_check_type_ctors_for
    l_check_ctor_list := hp.l_check_ctor_list
    l_check_ctor_list_for := hp.l_check_ctor_list_for
    l_check_ctor := hp.l_check_ctor
    l_check_ctor_for := hp.l_check_ctor_for
    l_ctor_params := hp.l_ctor_params
    l_ctor_fields := hp.l_ctor_fields
    l_ctor_fields_for := hp.l_ctor_fields_for
    l_positivity := hp.l_positivity
    l_nested_p := hp.l_nested_p
    l_block_occurrence := hp.l_block_occurrence
    l_type_nindices := hp.l_type_nindices
    l_params_as_levels := hp.l_params_as_levels
    l_check_result := hp.l_check_result
    l_block_rec_p := hp.l_block_rec_p
    l_block_reflexive_p := hp.l_block_reflexive_p
    l_large_elim_p := hp.l_large_elim_p
    l_fields_elim_ok_p := hp.l_fields_elim_ok_p
    l_fields_elim_ok_from_p := hp.l_fields_elim_ok_from_p
    l_k_like_p := hp.l_k_like_p
    l_elim_name := hp.l_elim_name
    l_claimed_elim_name := hp.l_claimed_elim_name
    l_fresh_uparam := hp.l_fresh_uparam
    l_fresh_uparam_from := hp.l_fresh_uparam_from
    l_generate_recursors := hp.l_generate_recursors
    l_generate_recursors_for := hp.l_generate_recursors_for
    l_gen_recs := hp.l_gen_recs
    l_gen_recs_for := hp.l_gen_recs_for
    l_gen_rec := hp.l_gen_rec
    l_gen_rec_for := hp.l_gen_rec_for
    l_block_level := hp.l_block_level
    l_block_impredicative32_p := hp.l_block_impredicative32_p
    l_block_large32_p := hp.l_block_large32_p
    l_block_k32_p := hp.l_block_k32_p
    l_validate_flags32 := hp.l_validate_flags32
    l_ctors_of := hp.l_ctors_of
    l_self_check := hp.l_self_check
    l_rules_typed_p := hp.l_rules_typed_p
    l_compare_claims := hp.l_compare_claims
    l_claim_eq := hp.l_claim_eq
    l_compare_types := hp.l_compare_types
    l_compare_type_list := hp.l_compare_type_list
    l_checks := hp.l_checks
    l_compare_ctors := hp.l_compare_ctors
    l_ctor_claim_names := hp.l_ctor_claim_names
    l_find_ctor_info := hp.l_find_ctor_info
    l_compare_ctor_list := hp.l_compare_ctor_list
    l_compare_recs := hp.l_compare_recs
    l_compare_gens := hp.l_compare_gens
    l_rec_claims_named := hp.l_rec_claims_named
    l_compare_rec := hp.l_compare_rec
    l_compare_rules := hp.l_compare_rules
    l_claimed_expr_eq := hp.l_claimed_expr_eq
    seqSound := hp.seqSound
    whnfSound := hp.whnfSound
    defeqSound := hp.defeqSound
    inferSound := hp.inferSound
    ensureSortSound := hp.ensureSortSound
    checkUparamsSound := hp.checkUparamsSound
    checkClosedSound := hp.checkClosedSound
    allowedAssumptionsSound := hp.allowedAssumptionsSound
    nestedTranslateNone := fun _ _ _ => trivial
    nestedTranslateSome := by
      intro E us np types tr d hl _ h
      have h0 : lookupProg prog "nested-translate" = some fn_nested_translate := rfl
      rw [h0] at hl; injection hl with hd; subst hd
      intro tsL htsL; subst htsL
      have h' : Eval prog [("env", E), ("us", us), ("p", np), ("types", O_NEST_1.encodeList tsL)]
          fn_nested_translate.body (Result.val (Val.con "Some" [tr])) := by
        rw [← encodeList_ind_eq_nest tsL]; exact h
      rcases O_NEST_1.O_NEST_1_translate_sound (nestProg_KCModel_wf hcore) h' with
        ⟨_, _, _, _, sp, _, _, _, _, _, auxes, _, _, _, ttypes, bodies,
         _, _, _, _, _, _, _, haux_ne, _, _, _, _, htr_eq⟩
      refine ⟨sp, O_NEST_1.encodeList tsL, auxes, ttypes, bodies, htr_eq, haux_ne, ?_⟩
      intro tsL' htt hnames
      rw [htr_eq] at h
      exact eval_nested_translate_names_ok_model hnames h htt
    checkNestedFreshSound := by
      intro E tr allNames k r d hl _ h
      have h0 : lookupProg prog "check-nested-fresh" = some fn_check_nested_fresh := rfl
      rw [h0] at hl; injection hl with hd; subst hd
      intro sp n0 ty0 cs0 rest types bodies auxesL allNamesL htr han i hki hilen
      subst htr; subst han
      have hnf := O_NEST_1.O_NEST_1_check_nested_fresh_sound (nestProg_KCModel_wf hcore) h
      rcases hnf.2 i hki hilen with ⟨n, _, _, _, _, _, hlu, hmem⟩
      exact ⟨n, hlu, hmem⟩
    finishNestedSound := by
      intro E tr blk gens isRec isRefl k claims res d hl _ h
      have h0 : lookupProg prog "finish-nested" = some fn_finish_nested := rfl
      rw [h0] at hl; injection hl with hd; subst hd
      intro sp origsL auxesL ttypes bodiesL us pv names pctx lvl typesL ctorsL gensL E5 hok horigs_n hgens_n htr hblk hgens hres
      subst htr; subst hblk; subst hgens; subst hres
      rcases O_NEST_1.O_NEST_1_finish_nested_sound (nestProg_KCModel_wf hcore) hok horigs_n hgens_n h with
        ⟨_, oblk, _, _, _, _, orefl, _, _, _, ogensL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hok5, hsc, hcl⟩
      exact ⟨hok5, oblk, orefl, ogensL, hsc, hcl⟩ }

theorem indProg_KCModel (TT : O_CORE.TypeTheory prog) (LT : LiteralTheory TT) :
    O_IND.IndProg prog (indSemModel TT LT) :=
  indProg_KCModel_wf (coreProg_KCModel TT LT)

/-! ### 10. Top-level unified soundness theorem (`O_END_TO_END_kernel_sound`) -/

private theorem eval_var_val {p : Prog} {env : Env} {x : String} {v w : Val}
    (h : Eval p env (Expr.var x) (Result.val v)) (hl : lookupEnv env x = some w) : v = w := by
  cases h with
  | var _ _ _ hl' => rw [hl] at hl'; injection hl' with h'; exact h'.symm

/-- Helper: unpack `ensure-sort s (infer s ty) ⇓ u` into `TT.HasType E Δ Γ ty (Sort u)` via `O-CORE`. -/
private theorem ensure_sort_infer_sound (TT : O_CORE.TypeTheory prog) (LT : LiteralTheory TT)
    {E Δ : Val} {Γ : O_CORE.CtxData} {ty u : Val}
    (h : Eval prog [("s", O_CORE.mkScope E Δ Γ), ("type", ty)]
      (Expr.global "ensure-sort" [Expr.var "s", Expr.global "infer" [Expr.var "s", Expr.var "type"]])
      (Result.val u)) :
    TT.HasType E Δ Γ ty (Val.con "Sort" [u]) := by
  cases h with
  | global _ _ _ esvs esd _ hesargs heslook _ hesbody =>
    have hl1 : lookupProg prog "ensure-sort" = some fn_ensure_sort := rfl
    rw [hl1] at heslook; injection heslook with hesd; subst hesd
    cases hesargs with
    | cons _ _ _ s1 _ hs1 hrest =>
      have := eval_var_val hs1 rfl; subst this
      cases hrest with
      | cons _ _ _ tyT _ htyT hnil =>
        cases hnil
        cases htyT with
        | global _ _ _ ivs id0 _ hiargs hilook _ hibody =>
          have hl2 : lookupProg prog "infer" = some fn_infer := rfl
          rw [hl2] at hilook; injection hilook with hid0; subst hid0
          cases hiargs with
          | cons _ _ _ s2 _ hs2 hirest =>
            have := eval_var_val hs2 rfl; subst this
            cases hirest with
            | cons _ _ _ t2 _ ht2 hinil =>
              cases hinil
              have := eval_var_val ht2 rfl; subst this
              have hinf := O_CORE.O_INF_1_infer_sound (coreProg_KCModel TT LT) hibody
              have hsort := O_CORE.O_CONV_1_ensure_sort_sound (coreProg_KCModel TT LT) hesbody
              exact TT.t_conv hinf hsort

/-- Helper: unpack `check-expr s v ty ⇓ rv` into `TT.HasType E Δ Γ v ty` via `O-CORE`. -/
private theorem check_expr_call_sound (TT : O_CORE.TypeTheory prog) (LT : LiteralTheory TT)
    {E Δ : Val} {Γ : O_CORE.CtxData} {ty v rv : Val}
    (h : Eval prog [("s", O_CORE.mkScope E Δ Γ), ("type", ty), ("v", v)]
      (Expr.global "check-expr" [Expr.var "s", Expr.var "v", Expr.var "type"])
      (Result.val rv)) :
    TT.HasType E Δ Γ v ty := by
  cases h with
  | global _ _ _ cvs cd _ hcargs hclook _ hcbody =>
    have hl : lookupProg prog "check-expr" = some fn_check_expr := rfl
    rw [hl] at hclook; injection hclook with hcd; subst hcd
    cases hcargs with
    | cons _ _ _ s1 _ hs1 hr1 =>
      have := eval_var_val hs1 rfl; subst this
      cases hr1 with
      | cons _ _ _ v1 _ hv1 hr2 =>
        have := eval_var_val hv1 rfl; subst this
        cases hr2 with
        | cons _ _ _ t1 _ ht1 hnil =>
          cases hnil
          have := eval_var_val ht1 rfl; subst this
          exact (O_CORE.O_INF_1_check_expr_sound (coreProg_KCModel TT LT) hcbody).2

/-- **O-END-TO-END: Unified Kernel Soundness Theorem** over the single 516-function
    exported KC kernel AST (`Lean4Lisp.Kernel.prog`, all 15 `kernel/*.kc` files).

    Assuming ONLY the mathematical type-theory judgment axioms (`TT : TypeTheory prog`,
    `LT : LiteralTheory TT`, SPEC §4–§6) and `O-INT-1` (faithfulness of the KC evaluator):
    1. **Reader soundness (`O-READ-1`)**: Every `read-export` result satisfies `WFInputItem`
       (RD-1..13, ENC-1..4) AND the independent declarative denotational specification
       `O_READ_1.DenotesExport lines items` (M-1..M-7, exact order and exact declaration count),
       and an empty input file always aborts `(Malformed)`.
    2. **Core typechecker soundness (`O-RED-1`, `O-CONV-1`, `O-INF-1`)**: Every `whnf`,
       `defeq`, `ensure-sort`, `ensure-pi`, `infer`, and `check-expr` derivation in
       `Lean4Lisp.Kernel.prog` is sound with respect to `TT.DefEq` / `TT.HasType`.
    3. **Declaration & extension soundness (`O-DECL-1`, `O-QUOT-1`, `O-IND-1..6`,
       `O-NEST-1`, `O-ENV-1`, `O-LVL-1/2`, `O-SUB-1/2/3`, `O-LIT-1/2`)**:
       Every `check-declaration` returning `(Ok env')` on an `ENC-5` (`t.AVL`) environment
       `env = encodeEnv t m`:
       - **(a) Plain declarations (`Axiom`, `Def`, `Thm`, `Opaque`)**: satisfies D-FRESH,
         D-UPARAMS, D-CLOSED, ValidHint, `CheckKindPremises` (soundly bridged to `TT.HasType`),
         preserves ENC-5 (`t'.AVL`), tracks exact `decl-height` and `decl-axioms` (ENC-7),
         and validates `natop-valid?` (`O-LIT-2`).
       - **(b) Quotient declarations (`QuotDecl`)**: satisfies D-FRESH, canonical name/uparams/type,
         `EqShapeOk`, `QuotPrereqsOk`, `ensure-sort (infer type)`, and preserves ENC-5 (`t'.AVL`).
       - **(c) Inductive declarations (`InductiveDecl`, both non-nested and nested)**:
         satisfies I-FRESH, D-UPARAMS, I-CLOSED, positivity/recursor/claim verification,
         preserves `EnvOkModel`, and for nested blocks delegates to `O-NEST-1` with
         zero leaked auxiliary constants. -/
theorem O_END_TO_END_kernel_sound
    (TT : O_CORE.TypeTheory prog) (LT : LiteralTheory TT) :
    -- (1) Reader soundness (O-READ-1)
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
    -- (2) Core typechecker soundness (O-RED-1, O-CONV-1, O-INF-1)
    ((∀ {E Δ : Val} {Γ : O_CORE.CtxData} {e e' : Val},
        Eval prog [("s", O_CORE.mkScope E Δ Γ), ("e", e)] fn_whnf.body (Result.val e') →
        TT.DefEq E Δ Γ e e') ∧
     (∀ {E Δ : Val} {Γ : O_CORE.CtxData} {a b : Val},
        Eval prog [("s", O_CORE.mkScope E Δ Γ), ("a", a), ("b", b)] fn_defeq.body
          (Result.val (Val.con "True" [])) →
        TT.DefEq E Δ Γ a b) ∧
     (∀ {E Δ : Val} {Γ : O_CORE.CtxData} {e T : Val},
        Eval prog [("s", O_CORE.mkScope E Δ Γ), ("e", e)] fn_infer.body (Result.val T) →
        TT.HasType E Δ Γ e T)) ∧
    -- (3) Declaration & extension soundness (O-DECL-1 + O-QUOT-1 + O-IND + O-NEST-1)
    (∀ (t : O_ENV_1.MTree) (m env' : Val), t.AVL →
      -- (3a) Plain declarations: Axiom, Def, Thm, Opaque
      (∀ (k : O_DECL_1.MPlainKind) (name : O_ENV_1.MName) (us hint : Val)
         (ty : O_SUB_1_2.MExpr) (val : Option O_SUB_1_2.MExpr),
        let valV := match val with | none => Val.con "None" [] | some v => Val.con "Some" [O_SUB_1_2.encodeExpr v]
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
          (∀ Γ : O_CORE.CtxData,
            ectx = Val.con "Ctx" [Val.int Γ.depth, O_CORE.encodeValList Γ.entries] →
            match k with
            | .axiomK => ∃ u, TT.HasType (O_ENV_1.encodeEnv t m) us Γ (O_SUB_1_2.encodeExpr ty) (Val.con "Sort" [u])
            | .defK | .opaqueK =>
                (∃ u, TT.HasType (O_ENV_1.encodeEnv t m) us Γ (O_SUB_1_2.encodeExpr ty) (Val.con "Sort" [u])) ∧
                (∃ v, valV = Val.con "Some" [v] ∧ TT.HasType (O_ENV_1.encodeEnv t m) us Γ v (O_SUB_1_2.encodeExpr ty))
            | .thmK =>
                (∃ u, TT.HasType (O_ENV_1.encodeEnv t m) us Γ (O_SUB_1_2.encodeExpr ty) (Val.con "Sort" [u]) ∧
                      (∀ ul : O_LVL_2.MLevel, u = O_LVL_2.encodeLevel ul → ∀ V, ul.eval V = 0)) ∧
                (∃ v, valV = Val.con "Some" [v] ∧ TT.HasType (O_ENV_1.encodeEnv t m) us Γ v (O_SUB_1_2.encodeExpr ty)))) ∧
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
        O_IND.BlockNamesOk (indSemModel TT LT) tsL →
        Eval prog [("env", O_ENV_1.encodeEnv t m),
                   ("decl", Val.con "InductiveDecl" [us, npv, O_IND.encodeList tsL, claims])]
          fn_check_declaration.body (Result.val (Val.con "Ok" [env'])) →
        ∃ (np : Int) (allNames : List Val),
          npv = Val.int np ∧ 0 ≤ np ∧ tsL ≠ [] ∧
          (∀ n ∈ allNames, EnvLookupModel (O_ENV_1.encodeEnv t m) n none) ∧
          allNames.Nodup ∧
          O_DECL_1.UParamsOk us ∧
          (∀ tyItem ∈ tsL, ∃ tn tty csL,
            tyItem = Val.con "IndType" [tn, tty, O_IND.encodeList csL] ∧
            (∀ me : O_SUB_1_2.MExpr, tty = O_SUB_1_2.encodeExpr me → O_DECL_1.ExprClosed me) ∧
            ∀ c ∈ csL, ∃ cn cty, c = Val.con "IndCtor" [cn, cty] ∧
              (∀ me : O_SUB_1_2.MExpr, cty = O_SUB_1_2.encodeExpr me → O_DECL_1.ExprClosed me)) ∧
          (((indSemModel TT LT).NestedTranslate (O_ENV_1.encodeEnv t m) us (Val.int np) (O_IND.encodeList tsL) none ∧
            O_IND.CheckBlockOk prog (indSemModel TT LT) (O_ENV_1.encodeEnv t m) us np
              (O_IND.encodeList tsL) claims (Val.con "None" []) env') ∨
           (∃ tr sp origs auxes ttypes bodies,
            tr = Val.con "Translation" [sp, origs, auxes, ttypes, bodies] ∧
            (indSemModel TT LT).NestedTranslate (O_ENV_1.encodeEnv t m) us (Val.int np) (O_IND.encodeList tsL) (some tr) ∧
            (indSemModel TT LT).NestedFresh (O_ENV_1.encodeEnv t m) tr (O_IND.encodeList allNames) 1 ∧
            O_IND.CheckBlockOk prog (indSemModel TT LT) (O_ENV_1.encodeEnv t m) us np
              ttypes claims (Val.con "Some" [tr]) env')))) := by
  refine ⟨O_READ_1.O_READ_1_read_export_sound readProg_KCModel,
          ⟨fun h => O_CORE.O_RED_1_whnf_sound (coreProg_KCModel TT LT) h,
           fun h => O_CORE.O_CONV_1_defeq_sound (coreProg_KCModel TT LT) h,
           fun h => O_CORE.O_INF_1_infer_sound (coreProg_KCModel TT LT) h⟩,
          ?_⟩
  intro t m env' havl
  have hdecl := O_DECL_1.O_DECL_1_check_declaration_sound declProg_KCModel t m env' havl
  refine ⟨?_, ?_, ?_⟩
  · -- (3a) Plain declarations
    intro k name us hint ty val valV h
    rcases hdecl.2.2 k name us hint ty val h with
      ⟨hfresh, hup, htyc, hvalc, hhint, ⟨ectx, hprem⟩, ⟨t', hval, axval, okval, he', ht'avl, ht'l, ht'o, _, _, _⟩⟩
    refine ⟨hfresh, hup, htyc, hvalc, hhint, ⟨ectx, hprem, ?_⟩, ⟨t', hval, axval, okval, he', ht'avl, ht'l, ht'o⟩⟩
    intro Γ hctx; subst hctx
    cases k with
    | axiomK =>
      rcases hprem with ⟨u, hu⟩
      exact ⟨u, ensure_sort_infer_sound TT LT hu⟩
    | defK =>
      rcases hprem with ⟨⟨u, hu⟩, ⟨v, rv, hv, hce⟩⟩
      exact ⟨⟨u, ensure_sort_infer_sound TT LT hu⟩, ⟨v, hv, check_expr_call_sound TT LT hce⟩⟩
    | opaqueK =>
      rcases hprem with ⟨⟨u, hu⟩, ⟨v, rv, hv, hce⟩⟩
      exact ⟨⟨u, ensure_sort_infer_sound TT LT hu⟩, ⟨v, hv, check_expr_call_sound TT LT hce⟩⟩
    | thmK =>
      rcases hprem with ⟨⟨u, hu, _, hzero⟩, ⟨v, rv, hv, hce⟩⟩
      exact ⟨⟨u, ensure_sort_infer_sound TT LT hu, hzero⟩, ⟨v, hv, check_expr_call_sound TT LT hce⟩⟩
  · -- (3b) Quotient declarations
    intro name us ty q h
    have hqcall := hdecl.2.1 (O_ENV_1.encodeName name) us ty (O_QUOT_1.encodeQuotKind q) h
    cases hqcall with
    | global _ _ _ qvs qd _ hqargs hqlook _ hqbody =>
      have hl : lookupProg prog "check-quot" = some fn_check_quot := rfl
      rw [hl] at hqlook; injection hqlook with hqd; subst hqd
      cases hqargs with
      | cons _ _ _ a1 _ ha1 hr1 =>
        have ha1' := eval_var_val ha1 rfl; subst a1
        cases hr1 with
        | cons _ _ _ a2 _ ha2 hr2 =>
          have ha2' := eval_var_val ha2 rfl; subst a2
          cases hr2 with
          | cons _ _ _ a3 _ ha3 hr3 =>
            have ha3' := eval_var_val ha3 rfl; subst a3
            cases hr3 with
            | cons _ _ _ a4 _ ha4 hr4 =>
              have ha4' := eval_var_val ha4 rfl; subst a4
              cases hr4 with
              | cons _ _ _ a5 _ ha5 hnil =>
                cases hnil
                have ha5' := eval_var_val ha5 rfl; subst a5
                rcases O_QUOT_1.O_QUOT_1_check_quot_sound quotProg_KCModel rfl env_insert_sound_model
                  t m us ty env' name q havl hqbody with
                  ⟨h1, h2, h3, h4, h5, h6, _, h8⟩
                exact ⟨h1, h2, h3, h4, h5, h6, h8⟩
  · -- (3c) Inductive declarations (non-nested + nested)
    intro us npv tsL claims hnames h
    have hicall := hdecl.1 us npv (O_IND.encodeList tsL) claims h
    cases hicall with
    | global _ _ _ ivs id0 _ hiargs hilook _ hibody =>
      have hl : lookupProg prog "check-inductive" = some fn_check_inductive := rfl
      rw [hl] at hilook; injection hilook with hid0; subst hid0
      cases hiargs with
      | cons _ _ _ a1 _ ha1 hr1 =>
        have := eval_var_val ha1 rfl; subst this
        cases hr1 with
        | cons _ _ _ a2 _ ha2 hr2 =>
          have := eval_var_val ha2 rfl; subst this
          cases hr2 with
          | cons _ _ _ a3 _ ha3 hr3 =>
            have := eval_var_val ha3 rfl; subst this
            cases hr3 with
            | cons _ _ _ a4 _ ha4 hr4 =>
              have := eval_var_val ha4 rfl; subst this
              cases hr4 with
              | cons _ _ _ a5 _ ha5 hnil =>
                cases hnil
                have := eval_var_val ha5 rfl; subst this
                exact O_IND.O_IND_5_check_inductive_sound (indProg_KCModel TT LT)
                  ⟨t, m, rfl, havl⟩ hnames hibody

end Lean4Lisp.Proofs.O_END_TO_END
