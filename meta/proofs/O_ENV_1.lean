-- meta/proofs/O_ENV_1.lean -- Mechanised Lean 4 proof of obligation O-ENV-1
-- directly over the auto-exported KC AST of kernel/name.kc and kernel/env.kc.
--
-- Proves (sorry-free, checked against Lean4Lisp.Kernel.prog):
--   1. O_ENV_1_name_compare_order (kernel/name.kc, doc/proofs/O-ENV.md Theorem 1.3):
--        name-compare evaluates to the strict total order with equality `nameCmp`
--        (identity, duality/antisymmetry, transitivity).
--   2. O_ENV_1_empty_env_lookup (kernel/env.kc, Corollary 2.6(1)):
--        empty-env satisfies ENC-5 and env-lookup returns (None) for every name.
--   3. O_ENV_1_env_insert_sound (kernel/env.kc, Theorem 2.4 & Corollary 2.6(2)):
--        env-insert preserves ENC-5 (BST + HOK + AVL balance), preserves mode,
--        maps the inserted name to `some c`, and leaves all other keys unchanged.
--   4. O_ENV_1_env_insert_lookup (kernel/env.kc, Theorem 2.5 & Corollary 2.6(3)):
--        lookup-after-add returns (Some c) for the added name and the prior
--        result for every other name (immutability / non-interference).
--   5. O_ENV_1_env_insert_dup_aborts (kernel/env.kc, Theorem 2.4, ENV-2):
--        inserting an existing key into a BST environment never returns a value
--        (aborts with MatchFailure; fail-closed, no duplicate overwrite).

import KCSlice

namespace Lean4Lisp.Proofs.O_ENV_1

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.Slice

/-! ### 1. Program lookup lemmas (by reflection on `Lean4Lisp.Kernel.prog`) -/

section Lookups
set_option maxRecDepth 4096

theorem lookup_int_compare : lookupProg prog "int-compare" = some fn_int_compare := rfl
theorem lookup_codepoints_compare : lookupProg prog "codepoints-compare" = some fn_codepoints_compare := rfl
theorem lookup_name_rank : lookupProg prog "name-rank" = some fn_name_rank := rfl
theorem lookup_name_compare : lookupProg prog "name-compare" = some fn_name_compare := rfl
theorem lookup_int_max : lookupProg prog "int-max" = some fn_int_max := rfl
theorem lookup_tree_height : lookupProg prog "tree-height" = some fn_tree_height := rfl
theorem lookup_make_node : lookupProg prog "make-node" = some fn_make_node := rfl
theorem lookup_balance_factor : lookupProg prog "balance-factor" = some fn_balance_factor := rfl
theorem lookup_rotate_right : lookupProg prog "rotate-right" = some fn_rotate_right := rfl
theorem lookup_rotate_left : lookupProg prog "rotate-left" = some fn_rotate_left := rfl
theorem lookup_rebalance : lookupProg prog "rebalance" = some fn_rebalance := rfl
theorem lookup_tree_insert : lookupProg prog "tree-insert" = some fn_tree_insert := rfl
theorem lookup_tree_lookup : lookupProg prog "tree-lookup" = some fn_tree_lookup := rfl
theorem lookup_empty_env : lookupProg prog "empty-env" = some fn_empty_env := rfl
theorem lookup_env_mode : lookupProg prog "env-mode" = some fn_env_mode := rfl
theorem lookup_env_with_mode : lookupProg prog "env-with-mode" = some fn_env_with_mode := rfl
theorem lookup_env_insert : lookupProg prog "env-insert" = some fn_env_insert := rfl
theorem lookup_env_lookup : lookupProg prog "env-lookup" = some fn_env_lookup := rfl

end Lookups

/-! ### 2. Big-step `Eval` & `MatchClause` inversion helpers -/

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

private theorem evalList_4_inv {env : Env} {e1 e2 e3 e4 : Expr} {vs : List Val}
    (h : EvalList prog env [e1, e2, e3, e4] vs) :
    ∃ v1 v2 v3 v4, vs = [v1, v2, v3, v4] ∧
      Eval prog env e1 (Result.val v1) ∧
      Eval prog env e2 (Result.val v2) ∧
      Eval prog env e3 (Result.val v3) ∧
      Eval prog env e4 (Result.val v4) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rcases evalList_3_inv hrest with ⟨v2, v3, v4, rfl, h2, h3, h4⟩
  exact ⟨v1, v2, v3, v4, rfl, h1, h2, h3, h4⟩

private theorem evalList_5_inv {env : Env} {e1 e2 e3 e4 e5 : Expr} {vs : List Val}
    (h : EvalList prog env [e1, e2, e3, e4, e5] vs) :
    ∃ v1 v2 v3 v4 v5, vs = [v1, v2, v3, v4, v5] ∧
      Eval prog env e1 (Result.val v1) ∧
      Eval prog env e2 (Result.val v2) ∧
      Eval prog env e3 (Result.val v3) ∧
      Eval prog env e4 (Result.val v4) ∧
      Eval prog env e5 (Result.val v5) := by
  rcases evalList_cons_inv h with ⟨v1, rest, rfl, h1, hrest⟩
  rcases evalList_4_inv hrest with ⟨v2, v3, v4, v5, rfl, h2, h3, h4, h5⟩
  exact ⟨v1, v2, v3, v4, v5, rfl, h1, h2, h3, h4, h5⟩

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

private theorem matchClause_default_inv {env : Env} {v : Val} {body : Expr}
    {rest : List Clause} {r : Result}
    (h : MatchClause prog env v (Clause.default body :: rest) r) :
    Eval prog env body r := by
  cases h with
  | default _ _ _ _ _ hb => exact hb

/-! ### 3. Domain **D** (`MName`), `MOrd`, and strict total order (`name-compare`) -/

/-- Elements of domain **D**: ENC-1 names and extension IDs `(Ext op)`. -/
inductive MName where
  | anon : MName
  | str  : MName → List Int → MName
  | num  : MName → Int → MName
  | ext  : MName → MName
  deriving DecidableEq

/-- Ordering values `(LT) | (EQ) | (GT)`. -/
inductive MOrd where
  | lt | eq | gt
  deriving DecidableEq

def encodeIntList : List Int → Val
  | [] => Val.con "Nil" []
  | x :: xs => Val.con "Cons" [Val.int x, encodeIntList xs]

def encodeName : MName → Val
  | .anon => Val.con "Anon" []
  | .str p cs => Val.con "Str" [encodeName p, encodeIntList cs]
  | .num p k => Val.con "Num" [encodeName p, Val.int k]
  | .ext op => Val.con "Ext" [encodeName op]

def encodeOrd : MOrd → Val
  | .lt => Val.con "LT" []
  | .eq => Val.con "EQ" []
  | .gt => Val.con "GT" []

def encodeOption : Option Val → Val
  | none => Val.con "None" []
  | some v => Val.con "Some" [v]

def intCmp (a b : Int) : MOrd :=
  if a < b then .lt else if a == b then .eq else .gt

def codepointsCmp : List Int → List Int → MOrd
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match intCmp x y with
      | .eq => codepointsCmp xs ys
      | c => c

def MName.rank : MName → Int
  | .anon => 0
  | .str _ _ => 1
  | .num _ _ => 2
  | .ext _ => 3

def nameCmp : MName → MName → MOrd
  | .ext op, .ext oq => nameCmp op oq
  | .ext _, b => intCmp 3 b.rank
  | .str p cs, .str q ds =>
      match codepointsCmp cs ds with
      | .eq => nameCmp p q
      | c => c
  | .str _ _, b => intCmp 1 b.rank
  | .num p k, .num q m =>
      match intCmp k m with
      | .eq => nameCmp p q
      | c => c
  | .num _ _, b => intCmp 2 b.rank
  | .anon, b => intCmp 0 b.rank

/-! #### 3.1 Pure order laws for `intCmp`, `codepointsCmp`, `nameCmp` -/

theorem intCmp_eq_lt_iff (a b : Int) : intCmp a b = .lt ↔ a < b := by
  unfold intCmp
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    split
    · exact ⟨(fun hc => nomatch hc), fun hlt => absurd hlt h⟩
    · exact ⟨(fun hc => nomatch hc), fun hlt => absurd hlt h⟩

theorem intCmp_eq_eq_iff (a b : Int) : intCmp a b = .eq ↔ a = b := by
  unfold intCmp
  split
  · rename_i hlt
    exact ⟨(fun hc => nomatch hc), fun heq => absurd (heq ▸ hlt) (Int.lt_irrefl b)⟩
  · rename_i hnotlt
    split
    · rename_i heq
      have h' : a = b := eq_of_beq heq
      exact ⟨fun _ => h', fun _ => rfl⟩
    · rename_i hnoteq
      exact ⟨(fun hc => nomatch hc), fun heq => by subst heq; exact absurd (beq_self_eq_true a) hnoteq⟩

theorem intCmp_eq_gt_iff (a b : Int) : intCmp a b = .gt ↔ b < a := by
  unfold intCmp
  split
  · rename_i hlt
    exact ⟨(fun hc => nomatch hc), fun hgt => absurd (Int.lt_trans hlt hgt) (Int.lt_irrefl a)⟩
  · rename_i hnotlt
    split
    · rename_i heq
      have h' : a = b := eq_of_beq heq
      exact ⟨(fun hc => nomatch hc), fun hgt => absurd (h' ▸ hgt) (Int.lt_irrefl b)⟩
    · rename_i hnoteq
      have hne : a ≠ b := fun h => hnoteq (by subst h; exact beq_self_eq_true a)
      have hle : b ≤ a := Int.not_lt.mp hnotlt
      have hgt : b < a := Int.lt_iff_le_and_ne.mpr ⟨hle, Ne.symm hne⟩
      exact ⟨fun _ => hgt, fun _ => rfl⟩

theorem intCmp_dual (a b : Int) : intCmp a b = .lt ↔ intCmp b a = .gt := by
  rw [intCmp_eq_lt_iff, intCmp_eq_gt_iff]

theorem intCmp_trans {a b c : Int} (hab : intCmp a b = .lt) (hbc : intCmp b c = .lt) :
    intCmp a c = .lt := by
  rw [intCmp_eq_lt_iff] at hab hbc ⊢
  exact Int.lt_trans hab hbc

theorem codepointsCmp_eq_iff : ∀ (xs ys : List Int), codepointsCmp xs ys = .eq ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | x :: xs, y :: ys => by
      simp only [codepointsCmp]
      cases hxy : intCmp x y with
      | lt =>
        have hne : x ≠ y := fun h => by subst h; rw [(intCmp_eq_eq_iff x x).mpr rfl] at hxy; cases hxy
        exact ⟨(fun hc => nomatch hc), fun heq => by injection heq with h _; exact absurd h hne⟩
      | gt =>
        have hne : x ≠ y := fun h => by subst h; rw [(intCmp_eq_eq_iff x x).mpr rfl] at hxy; cases hxy
        exact ⟨(fun hc => nomatch hc), fun heq => by injection heq with h _; exact absurd h hne⟩
      | eq =>
        have hxy' : x = y := (intCmp_eq_eq_iff x y).mp hxy
        subst hxy'
        have ih := codepointsCmp_eq_iff xs ys
        exact ⟨fun h => congrArg (List.cons x) (ih.mp h), fun h => by injection h with _ h'; exact ih.mpr h'⟩

theorem codepointsCmp_dual : ∀ (xs ys : List Int), codepointsCmp xs ys = .lt ↔ codepointsCmp ys xs = .gt
  | [], [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | [], _ :: _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | x :: xs, y :: ys => by
      simp only [codepointsCmp]
      cases hxy : intCmp x y with
      | lt =>
        have hyx : intCmp y x = .gt := (intCmp_dual x y).mp hxy
        rw [hyx]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      | gt =>
        have hyx : intCmp y x = .lt := (intCmp_dual y x).mpr hxy
        rw [hyx]; exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      | eq =>
        have hxy' : x = y := (intCmp_eq_eq_iff x y).mp hxy
        subst hxy'
        have hyx : intCmp x x = .eq := (intCmp_eq_eq_iff x x).mpr rfl
        rw [hyx]
        exact codepointsCmp_dual xs ys

theorem codepointsCmp_trans : ∀ {xs ys zs : List Int},
    codepointsCmp xs ys = .lt → codepointsCmp ys zs = .lt → codepointsCmp xs zs = .lt
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
      simp only [codepointsCmp] at h1 h2 ⊢
      cases hxy : intCmp x y with
      | gt => rw [hxy] at h1; cases h1
      | lt =>
        cases hyz : intCmp y z with
        | gt => rw [hyz] at h2; cases h2
        | lt => rw [intCmp_trans hxy hyz]
        | eq =>
          have hyz' : y = z := (intCmp_eq_eq_iff y z).mp hyz
          subst hyz'; rw [hxy]
      | eq =>
        have hxy' : x = y := (intCmp_eq_eq_iff x y).mp hxy
        subst hxy'
        rw [hxy] at h1
        cases hyz : intCmp x z with
        | gt => rw [hyz] at h2; cases h2
        | lt => rfl
        | eq =>
          rw [hyz] at h2
          exact codepointsCmp_trans h1 h2

theorem nameCmp_eq_iff : ∀ (a b : MName), nameCmp a b = .eq ↔ a = b
  | .anon, .anon => ⟨fun _ => rfl, fun _ => rfl⟩
  | .anon, .str _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .anon, .num _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .anon, .ext _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .str _ _, .anon => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .str _ _, .num _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .str _ _, .ext _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .num _ _, .anon => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .num _ _, .str _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .num _ _, .ext _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .ext _, .anon => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .ext _, .str _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .ext _, .num _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .ext op, .ext oq => by
      simp only [nameCmp]
      have ih := nameCmp_eq_iff op oq
      exact ⟨fun h => congrArg MName.ext (ih.mp h), fun h => by injection h with h'; exact ih.mpr h'⟩
  | .str p cs, .str q ds => by
      simp only [nameCmp]
      cases hc : codepointsCmp cs ds with
      | lt =>
        have hne : cs ≠ ds := fun h => by subst h; rw [(codepointsCmp_eq_iff cs cs).mpr rfl] at hc; cases hc
        exact ⟨(fun h => nomatch h), fun heq => by injection heq with _ h'; exact absurd h' hne⟩
      | gt =>
        have hne : cs ≠ ds := fun h => by subst h; rw [(codepointsCmp_eq_iff cs cs).mpr rfl] at hc; cases hc
        exact ⟨(fun h => nomatch h), fun heq => by injection heq with _ h'; exact absurd h' hne⟩
      | eq =>
        have hcs : cs = ds := (codepointsCmp_eq_iff cs ds).mp hc
        subst hcs
        have ih := nameCmp_eq_iff p q
        exact ⟨fun h => congrArg (fun x => MName.str x cs) (ih.mp h),
               fun h => by injection h with h' _; exact ih.mpr h'⟩
  | .num p k, .num q m => by
      simp only [nameCmp]
      cases hc : intCmp k m with
      | lt =>
        have hne : k ≠ m := fun h => by subst h; rw [(intCmp_eq_eq_iff k k).mpr rfl] at hc; cases hc
        exact ⟨(fun h => nomatch h), fun heq => by injection heq with _ h'; exact absurd h' hne⟩
      | gt =>
        have hne : k ≠ m := fun h => by subst h; rw [(intCmp_eq_eq_iff k k).mpr rfl] at hc; cases hc
        exact ⟨(fun h => nomatch h), fun heq => by injection heq with _ h'; exact absurd h' hne⟩
      | eq =>
        have hkm : k = m := (intCmp_eq_eq_iff k m).mp hc
        subst hkm
        have ih := nameCmp_eq_iff p q
        exact ⟨fun h => congrArg (fun x => MName.num x k) (ih.mp h),
               fun h => by injection h with h' _; exact ih.mpr h'⟩

theorem nameCmp_dual : ∀ (a b : MName), nameCmp a b = .lt ↔ nameCmp b a = .gt
  | .anon, .anon => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .anon, .str _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .anon, .num _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .anon, .ext _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .str _ _, .anon => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .str _ _, .num _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .str _ _, .ext _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .num _ _, .anon => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .num _ _, .str _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .num _ _, .ext _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .ext _, .anon => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .ext _, .str _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .ext _, .num _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .ext op, .ext oq => nameCmp_dual op oq
  | .str p cs, .str q ds => by
      simp only [nameCmp]
      cases hc : codepointsCmp cs ds with
      | lt =>
        rw [(codepointsCmp_dual cs ds).mp hc]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      | gt =>
        rw [(codepointsCmp_dual ds cs).mpr hc]
        exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      | eq =>
        have hcs : cs = ds := (codepointsCmp_eq_iff cs ds).mp hc
        subst hcs
        rw [(codepointsCmp_eq_iff cs cs).mpr rfl]
        exact nameCmp_dual p q
  | .num p k, .num q m => by
      simp only [nameCmp]
      cases hc : intCmp k m with
      | lt =>
        rw [(intCmp_dual k m).mp hc]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      | gt =>
        rw [(intCmp_dual m k).mpr hc]
        exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      | eq =>
        have hkm : k = m := (intCmp_eq_eq_iff k m).mp hc
        subst hkm
        rw [(intCmp_eq_eq_iff k k).mpr rfl]
        exact nameCmp_dual p q

theorem nameCmp_trans {a b c : MName} :
    nameCmp a b = .lt → nameCmp b c = .lt → nameCmp a c = .lt := by
  induction a generalizing b c with
  | anon =>
    cases b <;> cases c <;> intro h1 h2 <;>
      first | exact rfl | (simp [nameCmp, intCmp, MName.rank] at h1 h2)
  | ext op ih =>
    cases b with
    | ext oq =>
      cases c with
      | ext or' => intro h1 h2; exact ih h1 h2
      | _ => intro _ h2; cases h2
    | _ => intro h1 _; cases h1
  | str p cs ih =>
    cases b with
    | anon => intro h1 _; cases h1
    | str q ds =>
      cases c with
      | anon => intro _ h2; cases h2
      | num _ _ => intro _ _; rfl
      | ext _ => intro _ _; rfl
      | str r es =>
        intro h1 h2
        simp only [nameCmp] at h1 h2 ⊢
        cases hcd : codepointsCmp cs ds with
        | gt => rw [hcd] at h1; cases h1
        | lt =>
          cases hde : codepointsCmp ds es with
          | gt => rw [hde] at h2; cases h2
          | lt => rw [codepointsCmp_trans hcd hde]
          | eq =>
            have hde' : ds = es := (codepointsCmp_eq_iff ds es).mp hde
            subst hde'; rw [hcd]
        | eq =>
          have hcd' : cs = ds := (codepointsCmp_eq_iff cs ds).mp hcd
          subst hcd'; rw [hcd] at h1
          cases hde : codepointsCmp cs es with
          | gt => rw [hde] at h2; cases h2
          | lt => rfl
          | eq =>
            rw [hde] at h2
            exact ih h1 h2
    | num _ _ =>
      cases c <;> intro _ h2 <;> first | exact rfl | cases h2
    | ext _ =>
      cases c <;> intro _ h2 <;> first | exact rfl | cases h2
  | num p k ih =>
    cases b with
    | anon => intro h1 _; cases h1
    | str _ _ => intro h1 _; cases h1
    | num q m =>
      cases c with
      | anon => intro _ h2; cases h2
      | str _ _ => intro _ h2; cases h2
      | ext _ => intro _ _; rfl
      | num r n =>
        intro h1 h2
        simp only [nameCmp] at h1 h2 ⊢
        cases hkm : intCmp k m with
        | gt => rw [hkm] at h1; cases h1
        | lt =>
          cases hmn : intCmp m n with
          | gt => rw [hmn] at h2; cases h2
          | lt => rw [intCmp_trans hkm hmn]
          | eq =>
            have hmn' : m = n := (intCmp_eq_eq_iff m n).mp hmn
            subst hmn'; rw [hkm]
        | eq =>
          have hkm' : k = m := (intCmp_eq_eq_iff k m).mp hkm
          subst hkm'; rw [hkm] at h1
          cases hmn : intCmp k n with
          | gt => rw [hmn] at h2; cases h2
          | lt => rfl
          | eq =>
            rw [hmn] at h2
            exact ih h1 h2
    | ext _ =>
      cases c <;> intro _ h2 <;> first | exact rfl | cases h2

private theorem nameCmp_refl (a : MName) : nameCmp a a = .eq :=
  (nameCmp_eq_iff a a).mpr rfl

private theorem nameCmp_irrefl (a : MName) : nameCmp a a ≠ .lt := by
  rw [nameCmp_refl]; intro h; cases h

private theorem nameCmp_ne_of_lt {a b : MName} (h : nameCmp a b = .lt) : a ≠ b := by
  intro heq; subst heq; exact nameCmp_irrefl a h

private theorem nameCmp_ne_of_gt {a b : MName} (h : nameCmp a b = .gt) : a ≠ b := by
  intro heq; subst heq; rw [nameCmp_refl] at h; cases h

/-! #### 3.2 KC evaluation inversion for `int-compare`, `codepoints-compare`, `name-rank`, `name-compare` -/

private theorem eval_int_compare_inv {a b : Int} {r : Val}
    (h : Eval prog [("a", Val.int a), ("b", Val.int b)] fn_int_compare.body (Result.val r)) :
    r = encodeOrd (intCmp a b) := by
  unfold fn_int_compare at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨v1, hv1, hm1⟩
  rcases eval_prim_inv hv1 with ⟨pvs1, hpvs1, hp1⟩
  rcases evalList_2_inv hpvs1 with ⟨pa, pb, rfl, hpa, hpb⟩
  cases eval_var_eq hpa rfl; cases eval_var_eq hpb rfl
  simp only [evalPrim] at hp1; injection hp1 with hv1'; subst hv1'
  unfold intCmp
  cases hlt : decide (a < b) with
  | true =>
    have hlt' : a < b := of_decide_eq_true hlt
    simp only [hlt', ↓reduceIte]
    rw [hlt] at hm1
    have hbody := matchClause_con_hit rfl hm1
    rcases eval_con_inv hbody with ⟨vs, hvs, hr⟩
    rw [evalList_nil_inv hvs] at hr; injection hr
  | false =>
    have hnotlt : ¬ (a < b) := of_decide_eq_false hlt
    simp only [hnotlt, ↓reduceIte]
    rw [hlt] at hm1
    have hm1' := matchClause_con_miss (by decide) hm1
    have hbody1 := matchClause_con_hit rfl hm1'
    rcases eval_matchE_inv hbody1 with ⟨v2, hv2, hm2⟩
    rcases eval_prim_inv hv2 with ⟨pvs2, hpvs2, hp2⟩
    rcases evalList_2_inv hpvs2 with ⟨pa2, pb2, rfl, hpa2, hpb2⟩
    cases eval_var_eq hpa2 rfl; cases eval_var_eq hpb2 rfl
    simp only [evalPrim] at hp2; injection hp2 with hv2'; subst hv2'
    cases heq : (a == b) with
    | true =>
      simp only [↓reduceIte]
      rw [heq] at hm2
      have hbody2 := matchClause_con_hit rfl hm2
      rcases eval_con_inv hbody2 with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [heq] at hm2
      have hm2' := matchClause_con_miss (by decide) hm2
      have hbody2 := matchClause_con_hit rfl hm2'
      rcases eval_con_inv hbody2 with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr

private theorem eval_codepoints_compare_inv : ∀ (xs ys : List Int) {r : Val},
    Eval prog [("xs", encodeIntList xs), ("ys", encodeIntList ys)]
      fn_codepoints_compare.body (Result.val r) →
    r = encodeOrd (codepointsCmp xs ys)
  | [], ys, r, h => by
      unfold fn_codepoints_compare at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩
      cases eval_var_eq hvx rfl
      have hbx := matchClause_con_hit rfl hmx
      rcases eval_matchE_inv hbx with ⟨vy, hvy, hmy⟩
      cases eval_var_eq hvy rfl
      cases ys with
      | nil =>
        have hby := matchClause_con_hit rfl hmy
        rcases eval_con_inv hby with ⟨vs, hvs, hr⟩
        rw [evalList_nil_inv hvs] at hr; injection hr
      | cons y more =>
        have hmy2 := matchClause_con_miss (by decide) hmy
        have hby := matchClause_default_inv hmy2
        rcases eval_con_inv hby with ⟨vs, hvs, hr⟩
        rw [evalList_nil_inv hvs] at hr; injection hr
  | x :: xs, ys, r, h => by
      unfold fn_codepoints_compare at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vx, hvx, hmx⟩
      cases eval_var_eq hvx rfl
      have hmx2 := matchClause_con_miss (by decide) hmx
      have hbx := matchClause_con_hit rfl hmx2
      rcases eval_matchE_inv hbx with ⟨vy, hvy, hmy⟩
      cases eval_var_eq hvy rfl
      cases ys with
      | nil =>
        have hby := matchClause_con_hit rfl hmy
        rcases eval_con_inv hby with ⟨vs, hvs, hr⟩
        rw [evalList_nil_inv hvs] at hr; injection hr
      | cons y more =>
        have hmy2 := matchClause_con_miss (by decide) hmy
        have hby := matchClause_con_hit rfl hmy2
        rcases eval_letE_inv hby with ⟨vc, hvc, hbody⟩
        rcases eval_global_inv hvc with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
        rw [lookup_int_compare] at hclook; injection hclook with hcd; subst hcd
        rcases evalList_2_inv hcvs with ⟨cx, cy, rfl, hcx, hcy⟩
        cases eval_var_eq hcx rfl; cases eval_var_eq hcy rfl
        have hcmp := eval_int_compare_inv hcbody
        subst hcmp
        rcases eval_matchE_inv hbody with ⟨vc2, hvc2, hmc⟩
        cases eval_var_eq hvc2 rfl
        simp only [codepointsCmp]
        cases hxy : intCmp x y with
        | eq =>
          rw [hxy] at hmc
          have hbe := matchClause_con_hit rfl hmc
          rcases eval_global_inv hbe with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [lookup_codepoints_compare] at hrlook; injection hrlook with hrd; subst hrd
          rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
          cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
          exact eval_codepoints_compare_inv xs more hrbody
        | lt =>
          rw [hxy] at hmc
          have hmc2 := matchClause_con_miss (by decide) hmc
          have hbd := matchClause_default_inv hmc2
          exact eval_var_eq hbd rfl
        | gt =>
          rw [hxy] at hmc
          have hmc2 := matchClause_con_miss (by decide) hmc
          have hbd := matchClause_default_inv hmc2
          exact eval_var_eq hbd rfl

private theorem eval_name_rank_inv (n : MName) {r : Val}
    (h : Eval prog [("n", encodeName n)] fn_name_rank.body (Result.val r)) :
    r = Val.int n.rank := by
  unfold fn_name_rank at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vn, hvn, hmn⟩
  cases eval_var_eq hvn rfl
  cases n with
  | anon =>
    have hb := matchClause_con_hit rfl hmn
    have hr := eval_int_inv hb; injection hr
  | str p cs =>
    have hmn := matchClause_con_miss (by decide) hmn
    have hb := matchClause_con_hit rfl hmn
    have hr := eval_int_inv hb; injection hr
  | num p k =>
    have hmn := matchClause_con_miss (by decide) hmn
    have hmn := matchClause_con_miss (by decide) hmn
    have hb := matchClause_con_hit rfl hmn
    have hr := eval_int_inv hb; injection hr
  | ext op =>
    have hmn := matchClause_con_miss (by decide) hmn
    have hmn := matchClause_con_miss (by decide) hmn
    have hmn := matchClause_con_miss (by decide) hmn
    have hb := matchClause_con_hit rfl hmn
    have hr := eval_int_inv hb; injection hr

private theorem eval_rank_compare_helper {env : Env} {k : Int} {b : MName} {r : Val}
    (hb : lookupEnv env "b" = some (encodeName b))
    (h : Eval prog env
      (Expr.global "int-compare" [Expr.int k, Expr.global "name-rank" [Expr.var "b"]])
      (Result.val r)) :
    r = encodeOrd (intCmp k b.rank) := by
  rcases eval_global_inv h with ⟨vs, d, hvs, hlook, _, hbody⟩
  rw [lookup_int_compare] at hlook; injection hlook with hd; subst hd
  rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
  have h1 := eval_int_inv hv1; injection h1 with h1'; subst h1'
  rcases eval_global_inv hv2 with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [lookup_name_rank] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_1_inv hrvs with ⟨vb, rfl, hvb⟩
  cases eval_var_eq hvb hb
  have hrk := eval_name_rank_inv b hrbody
  subst hrk
  exact eval_int_compare_inv hbody

theorem eval_name_compare_inv : ∀ (a b : MName) {r : Val},
    Eval prog [("a", encodeName a), ("b", encodeName b)]
      fn_name_compare.body (Result.val r) →
    r = encodeOrd (nameCmp a b)
  | .ext op, b, r, h => by
      unfold fn_name_compare at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨va, hva, hma⟩
      cases eval_var_eq hva rfl
      have hba := matchClause_con_hit rfl hma
      rcases eval_matchE_inv hba with ⟨vb, hvb, hmb⟩
      cases eval_var_eq hvb rfl
      cases b with
      | ext oq =>
        have hbb := matchClause_con_hit rfl hmb
        rcases eval_global_inv hbb with ⟨vs, d, hvs, hlook, _, hbody⟩
        rw [lookup_name_compare] at hlook; injection hlook with hd; subst hd
        rcases evalList_2_inv hvs with ⟨v1, v2, rfl, hv1, hv2⟩
        cases eval_var_eq hv1 rfl; cases eval_var_eq hv2 rfl
        exact eval_name_compare_inv op oq hbody
      | anon =>
        have hmb2 := matchClause_con_miss (by decide) hmb
        exact eval_rank_compare_helper rfl (matchClause_default_inv hmb2)
      | str q ds =>
        have hmb2 := matchClause_con_miss (by decide) hmb
        exact eval_rank_compare_helper rfl (matchClause_default_inv hmb2)
      | num q m =>
        have hmb2 := matchClause_con_miss (by decide) hmb
        exact eval_rank_compare_helper rfl (matchClause_default_inv hmb2)
  | .str p cs, b, r, h => by
      unfold fn_name_compare at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨va, hva, hma⟩
      cases eval_var_eq hva rfl
      have hma := matchClause_con_miss (by decide) hma
      have hba := matchClause_con_hit rfl hma
      rcases eval_matchE_inv hba with ⟨vb, hvb, hmb⟩
      cases eval_var_eq hvb rfl
      cases b with
      | str q ds =>
        have hbb := matchClause_con_hit rfl hmb
        rcases eval_letE_inv hbb with ⟨vc, hvc, hbody⟩
        rcases eval_global_inv hvc with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
        rw [lookup_codepoints_compare] at hclook; injection hclook with hcd; subst hcd
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
        have hcmp := eval_codepoints_compare_inv cs ds hcbody
        subst hcmp
        rcases eval_matchE_inv hbody with ⟨vc2, hvc2, hmc⟩
        cases eval_var_eq hvc2 rfl
        simp only [nameCmp]
        cases hcd : codepointsCmp cs ds with
        | eq =>
          rw [hcd] at hmc
          have hbe := matchClause_con_hit rfl hmc
          rcases eval_global_inv hbe with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [lookup_name_compare] at hrlook; injection hrlook with hrd; subst hrd
          rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
          cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
          exact eval_name_compare_inv p q hrbody
        | lt =>
          rw [hcd] at hmc
          have hmc2 := matchClause_con_miss (by decide) hmc
          exact eval_var_eq (matchClause_default_inv hmc2) rfl
        | gt =>
          rw [hcd] at hmc
          have hmc2 := matchClause_con_miss (by decide) hmc
          exact eval_var_eq (matchClause_default_inv hmc2) rfl
      | anon =>
        have hmb2 := matchClause_con_miss (by decide) hmb
        exact eval_rank_compare_helper rfl (matchClause_default_inv hmb2)
      | num q m =>
        have hmb2 := matchClause_con_miss (by decide) hmb
        exact eval_rank_compare_helper rfl (matchClause_default_inv hmb2)
      | ext oq =>
        have hmb2 := matchClause_con_miss (by decide) hmb
        exact eval_rank_compare_helper rfl (matchClause_default_inv hmb2)
  | .num p k, b, r, h => by
      unfold fn_name_compare at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨va, hva, hma⟩
      cases eval_var_eq hva rfl
      have hma := matchClause_con_miss (by decide) hma
      have hma := matchClause_con_miss (by decide) hma
      have hba := matchClause_con_hit rfl hma
      rcases eval_matchE_inv hba with ⟨vb, hvb, hmb⟩
      cases eval_var_eq hvb rfl
      cases b with
      | num q m =>
        have hbb := matchClause_con_hit rfl hmb
        rcases eval_letE_inv hbb with ⟨vc, hvc, hbody⟩
        rcases eval_global_inv hvc with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
        rw [lookup_int_compare] at hclook; injection hclook with hcd; subst hcd
        rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
        cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
        have hcmp := eval_int_compare_inv hcbody
        subst hcmp
        rcases eval_matchE_inv hbody with ⟨vc2, hvc2, hmc⟩
        cases eval_var_eq hvc2 rfl
        simp only [nameCmp]
        cases hkm : intCmp k m with
        | eq =>
          rw [hkm] at hmc
          have hbe := matchClause_con_hit rfl hmc
          rcases eval_global_inv hbe with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
          rw [lookup_name_compare] at hrlook; injection hrlook with hrd; subst hrd
          rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
          cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
          exact eval_name_compare_inv p q hrbody
        | lt =>
          rw [hkm] at hmc
          have hmc2 := matchClause_con_miss (by decide) hmc
          exact eval_var_eq (matchClause_default_inv hmc2) rfl
        | gt =>
          rw [hkm] at hmc
          have hmc2 := matchClause_con_miss (by decide) hmc
          exact eval_var_eq (matchClause_default_inv hmc2) rfl
      | anon =>
        have hmb2 := matchClause_con_miss (by decide) hmb
        exact eval_rank_compare_helper rfl (matchClause_default_inv hmb2)
      | str q ds =>
        have hmb2 := matchClause_con_miss (by decide) hmb
        exact eval_rank_compare_helper rfl (matchClause_default_inv hmb2)
      | ext oq =>
        have hmb2 := matchClause_con_miss (by decide) hmb
        exact eval_rank_compare_helper rfl (matchClause_default_inv hmb2)
  | .anon, b, r, h => by
      unfold fn_name_compare at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨va, hva, hma⟩
      cases eval_var_eq hva rfl
      have hma := matchClause_con_miss (by decide) hma
      have hma := matchClause_con_miss (by decide) hma
      have hma := matchClause_con_miss (by decide) hma
      have hba := matchClause_con_hit rfl hma
      exact eval_rank_compare_helper rfl hba

/-! ### 4. AVL tree representation (`MTree`), invariants (`BST`, `HOK`, `AVL`), and map semantics -/

inductive MTree where
  | leaf : MTree
  | node (h : Nat) (l : MTree) (k : MName) (v : Val) (r : MTree) : MTree

def encodeTree : MTree → Val
  | .leaf => Val.con "Leaf" []
  | .node h l k v r =>
      Val.con "Node" [Val.int (h : Int), encodeTree l, encodeName k, v, encodeTree r]

def encodeEnv (t : MTree) (m : Val) : Val :=
  Val.con "Env" [encodeTree t, m]

def MTree.height : MTree → Nat
  | .leaf => 0
  | .node _ l _ _ r => 1 + Nat.max l.height r.height

def MTree.hasKey (x : MName) : MTree → Prop
  | .leaf => False
  | .node _ l k _ r => l.hasKey x ∨ x = k ∨ r.hasKey x

def MTree.AllLt (k : MName) (t : MTree) : Prop :=
  ∀ x, t.hasKey x → nameCmp x k = .lt

def MTree.AllGt (k : MName) (t : MTree) : Prop :=
  ∀ x, t.hasKey x → nameCmp k x = .lt

def MTree.BST : MTree → Prop
  | .leaf => True
  | .node _ l k _ r => l.BST ∧ r.BST ∧ l.AllLt k ∧ r.AllGt k

def MTree.HOK : MTree → Prop
  | .leaf => True
  | .node h l _ _ r => l.HOK ∧ r.HOK ∧ h = 1 + Nat.max l.height r.height

/-- ENC-5: BST search order, accurate stored heights, and AVL balance (`|H(l) - H(r)| ≤ 1`). -/
def MTree.AVL : MTree → Prop
  | .leaf => True
  | .node h l k _ r =>
      l.AVL ∧ r.AVL ∧ l.AllLt k ∧ r.AllGt k ∧
      h = 1 + Nat.max l.height r.height ∧
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1

def MTree.lookup (x : MName) : MTree → Option Val
  | .leaf => none
  | .node _ l k v r =>
      match nameCmp x k with
      | .lt => l.lookup x
      | .eq => some v
      | .gt => r.lookup x

theorem MTree.AVL.toBST : ∀ {t : MTree}, t.AVL → t.BST
  | .leaf, _ => trivial
  | .node _ _ _ _ _, ⟨hl, hr, hlt, hgt, _, _, _⟩ => ⟨hl.toBST, hr.toBST, hlt, hgt⟩

theorem MTree.AVL.toHOK : ∀ {t : MTree}, t.AVL → t.HOK
  | .leaf, _ => trivial
  | .node _ _ _ _ _, ⟨hl, hr, _, _, hh, _, _⟩ => ⟨hl.toHOK, hr.toHOK, hh⟩

theorem MTree.lookup_isSome_iff_hasKey : ∀ {t : MTree} {x : MName},
    t.BST → ((∃ v, t.lookup x = some v) ↔ t.hasKey x)
  | .leaf, _, _ => ⟨(fun ⟨_, h⟩ => nomatch h), fun h => False.elim h⟩
  | .node _ l k v r, x, ⟨hl, hr, hlt, hgt⟩ => by
      simp only [MTree.lookup, MTree.hasKey]
      cases hcmp : nameCmp x k with
      | eq =>
        have hxk : x = k := (nameCmp_eq_iff x k).mp hcmp
        exact ⟨fun _ => Or.inr (Or.inl hxk), fun _ => ⟨v, rfl⟩⟩
      | lt =>
        have hne : x ≠ k := nameCmp_ne_of_lt hcmp
        have hnotr : ¬ r.hasKey x := fun hrx =>
          nameCmp_irrefl x (nameCmp_trans hcmp (hgt x hrx))
        have ih := MTree.lookup_isSome_iff_hasKey (x := x) hl
        exact ⟨fun h => Or.inl (ih.mp h),
               fun h => match h with
                 | Or.inl h1 => ih.mpr h1
                 | Or.inr (Or.inl h2) => absurd h2 hne
                 | Or.inr (Or.inr h3) => absurd h3 hnotr⟩
      | gt =>
        have hne : x ≠ k := nameCmp_ne_of_gt hcmp
        have hkx : nameCmp k x = .lt := (nameCmp_dual k x).mpr hcmp
        have hnotl : ¬ l.hasKey x := fun hlx =>
          nameCmp_irrefl k (nameCmp_trans hkx (hlt x hlx))
        have ih := MTree.lookup_isSome_iff_hasKey (x := x) hr
        exact ⟨fun h => Or.inr (Or.inr (ih.mp h)),
               fun h => match h with
                 | Or.inl h1 => absurd h1 hnotl
                 | Or.inr (Or.inl h2) => absurd h2 hne
                 | Or.inr (Or.inr h3) => ih.mpr h3⟩

theorem MTree.lookup_none_iff_not_hasKey {t : MTree} {x : MName} (ht : t.BST) :
    t.lookup x = none ↔ ¬ t.hasKey x := by
  have h := MTree.lookup_isSome_iff_hasKey (x := x) ht
  cases hl : t.lookup x with
  | none =>
    simp only [hl, reduceCtorEq, exists_false, false_iff] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  | some v =>
    have hk : t.hasKey x := h.mp ⟨v, hl⟩
    exact ⟨(fun hc => nomatch hc), fun hn => absurd hk hn⟩

/-- Pure smart constructor `mkNode`. -/
def mkNode (l : MTree) (k : MName) (v : Val) (r : MTree) : MTree :=
  MTree.node (1 + Nat.max l.height r.height) l k v r

private theorem mkNode_height (l : MTree) (k : MName) (v : Val) (r : MTree) :
    (mkNode l k v r).height = 1 + Nat.max l.height r.height := rfl

private theorem mkNode_hasKey (l : MTree) (k : MName) (v : Val) (r : MTree) (x : MName) :
    (mkNode l k v r).hasKey x ↔ (l.hasKey x ∨ x = k ∨ r.hasKey x) := Iff.rfl

private theorem mkNode_HOK {l r : MTree} {k : MName} {v : Val} (hl : l.HOK) (hr : r.HOK) :
    (mkNode l k v r).HOK := ⟨hl, hr, rfl⟩

/-! #### 4.1 Pure rotation lemmas (BST, lookup, keys) -/

private theorem rotate_right_lookup {a b c : MTree} {x y : MName} {vx vy : Val}
    (hxy : nameCmp x y = .lt) (q : MName) :
    (mkNode a x vx (mkNode b y vy c)).lookup q =
    (mkNode (mkNode a x vx b) y vy c).lookup q := by
  simp only [mkNode, MTree.lookup]
  cases hqx : nameCmp q x with
  | lt =>
    have hqy : nameCmp q y = .lt := nameCmp_trans hqx hxy
    simp only [hqy]
  | eq =>
    have hqx' : q = x := (nameCmp_eq_iff q x).mp hqx
    subst hqx'
    simp only [hxy]
  | gt =>
    cases hqy : nameCmp q y with
    | lt => rfl
    | eq => rfl
    | gt => rfl

private theorem rotate_left_lookup {a b c : MTree} {x y : MName} {vx vy : Val}
    (hxy : nameCmp x y = .lt) (q : MName) :
    (mkNode (mkNode a x vx b) y vy c).lookup q =
    (mkNode a x vx (mkNode b y vy c)).lookup q :=
  (rotate_right_lookup hxy q).symm

/-! #### 4.2 KC evaluation inversion for `int-max`, `tree-height`, `make-node`, `balance-factor` -/

private theorem eval_int_max_inv {a b : Nat} {r : Val}
    (h : Eval prog [("a", Val.int (a : Int)), ("b", Val.int (b : Int))] fn_int_max.body
      (Result.val r)) :
    r = Val.int ((Nat.max a b : Nat) : Int) := by
  unfold fn_int_max at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨v, hv, hm⟩
  rcases eval_prim_inv hv with ⟨pvs, hpvs, hp⟩
  rcases evalList_2_inv hpvs with ⟨pa, pb, rfl, hpa, hpb⟩
  cases eval_var_eq hpa rfl; cases eval_var_eq hpb rfl
  simp only [evalPrim] at hp; injection hp with hp'; subst hp'
  cases hlt : decide ((a : Int) < (b : Int)) with
  | true =>
    rw [hlt] at hm
    have hbody := matchClause_con_hit rfl hm
    cases eval_var_eq hbody rfl
    have hab : a < b := Int.ofNat_lt.mp (of_decide_eq_true hlt)
    congr 1; unfold Nat.max; omega
  | false =>
    rw [hlt] at hm
    have hm2 := matchClause_con_miss (by decide) hm
    have hbody := matchClause_con_hit rfl hm2
    cases eval_var_eq hbody rfl
    have hab : ¬ (a < b) := fun h => absurd (Int.ofNat_lt.mpr h) (of_decide_eq_false hlt)
    congr 1; unfold Nat.max; omega

private theorem eval_tree_height_inv {t : MTree} {r : Val} (ht : t.HOK)
    (h : Eval prog [("t", encodeTree t)] fn_tree_height.body (Result.val r)) :
    r = Val.int (t.height : Int) := by
  unfold fn_tree_height at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩
  cases eval_var_eq hvt rfl
  cases t with
  | leaf =>
    have hb := matchClause_con_hit rfl hmt
    have hr := eval_int_inv hb; injection hr
  | node nh l k v rt =>
    rcases ht with ⟨_, _, hnh⟩
    have hmt := matchClause_con_miss (by decide) hmt
    have hb := matchClause_con_hit rfl hmt
    cases eval_var_eq hb rfl
    simp only [MTree.height, hnh]

private theorem eval_make_node_inv {l r : MTree} {k : MName} {v res : Val}
    (hl : l.HOK) (hr : r.HOK)
    (h : Eval prog [("l", encodeTree l), ("k", encodeName k), ("v", v), ("r", encodeTree r)]
      fn_make_node.body (Result.val res)) :
    res = encodeTree (mkNode l k v r) := by
  unfold fn_make_node at h; dsimp only at h
  rcases eval_con_inv h with ⟨vs, hvs, hres⟩
  rcases evalList_5_inv hvs with ⟨vh, vl, vk, vv, vr, rfl, hvh, hvl, hvk, hvv, hvr⟩
  cases eval_var_eq hvl rfl; cases eval_var_eq hvk rfl
  cases eval_var_eq hvv rfl; cases eval_var_eq hvr rfl
  rcases eval_prim_inv hvh with ⟨pvs, hpvs, hp⟩
  rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
  have h1 := eval_int_inv hp1; injection h1 with h1'; subst h1'
  rcases eval_global_inv hp2 with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
  rw [lookup_int_max] at hmlook; injection hmlook with hmd; subst hmd
  rcases evalList_2_inv hmvs with ⟨m1, m2, rfl, hm1, hm2⟩
  rcases eval_global_inv hm1 with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [lookup_tree_height] at hllook; injection hllook with hld; subst hld
  rcases evalList_1_inv hlvs with ⟨vl', rfl, hvl'⟩
  cases eval_var_eq hvl' rfl
  have hlh := eval_tree_height_inv hl hlbody
  subst hlh
  rcases eval_global_inv hm2 with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [lookup_tree_height] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_1_inv hrvs with ⟨vr', rfl, hvr'⟩
  cases eval_var_eq hvr' rfl
  have hrh := eval_tree_height_inv hr hrbody
  subst hrh
  have hmax := eval_int_max_inv hmbody
  subst hmax
  simp only [evalPrim] at hp; injection hp with hp'; subst hp'
  injection hres

private theorem eval_balance_factor_inv {t : MTree} {r : Val} (ht : t.HOK)
    (h : Eval prog [("t", encodeTree t)] fn_balance_factor.body (Result.val r)) :
    match t with
    | .leaf => r = Val.int 0
    | .node _ l _ _ rt => r = Val.int ((l.height : Int) - (rt.height : Int)) := by
  unfold fn_balance_factor at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩
  cases eval_var_eq hvt rfl
  cases t with
  | leaf =>
    have hb := matchClause_con_hit rfl hmt
    have hr := eval_int_inv hb; injection hr
  | node nh l k v rt =>
    rcases ht with ⟨hl, hrt, _⟩
    have hmt := matchClause_con_miss (by decide) hmt
    have hb := matchClause_con_hit rfl hmt
    rcases eval_prim_inv hb with ⟨pvs, hpvs, hp⟩
    rcases evalList_2_inv hpvs with ⟨p1, p2, rfl, hp1, hp2⟩
    rcases eval_global_inv hp1 with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
    rw [lookup_tree_height] at hllook; injection hllook with hld; subst hld
    rcases evalList_1_inv hlvs with ⟨vl', rfl, hvl'⟩
    cases eval_var_eq hvl' rfl
    have hlh := eval_tree_height_inv hl hlbody; subst hlh
    rcases eval_global_inv hp2 with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
    rw [lookup_tree_height] at hrlook; injection hrlook with hrd; subst hrd
    rcases evalList_1_inv hrvs with ⟨vr', rfl, hvr'⟩
    cases eval_var_eq hvr' rfl
    have hrh := eval_tree_height_inv hrt hrbody; subst hrh
    simp only [evalPrim] at hp; injection hp with hp'; exact hp'.symm

/-! #### 4.3 KC evaluation inversion for `rotate-right` and `rotate-left` -/

private theorem eval_rotate_right_inv {nh nl : Nat} {a b c : MTree} {x y : MName} {vx vy res : Val}
    (ha : a.HOK) (hb : b.HOK) (hc : c.HOK)
    (h : Eval prog [("t", encodeTree (MTree.node nh (MTree.node nl a x vx b) y vy c))]
      fn_rotate_right.body (Result.val res)) :
    res = encodeTree (mkNode a x vx (mkNode b y vy c)) := by
  unfold fn_rotate_right at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩
  cases eval_var_eq hvt rfl
  have hb1 := matchClause_con_hit rfl hmt
  rcases eval_matchE_inv hb1 with ⟨vl, hvl, hml⟩
  cases eval_var_eq hvl rfl
  have hb2 := matchClause_con_hit rfl hml
  rcases eval_global_inv hb2 with ⟨vs1, d1, hvs1, hlook1, _, hbody1⟩
  rw [lookup_make_node] at hlook1; injection hlook1 with hd1; subst hd1
  rcases evalList_4_inv hvs1 with ⟨va, vx', vvx, vr', rfl, hva, hvx', hvvx, hvr'⟩
  cases eval_var_eq hva rfl; cases eval_var_eq hvx' rfl; cases eval_var_eq hvvx rfl
  rcases eval_global_inv hvr' with ⟨vs2, d2, hvs2, hlook2, _, hbody2⟩
  rw [lookup_make_node] at hlook2; injection hlook2 with hd2; subst hd2
  rcases evalList_4_inv hvs2 with ⟨vb, vy', vvy, vc, rfl, hvb, hvy', hvvy, hvc⟩
  cases eval_var_eq hvb rfl; cases eval_var_eq hvy' rfl
  cases eval_var_eq hvvy rfl; cases eval_var_eq hvc rfl
  have hinner := eval_make_node_inv hb hc hbody2
  subst hinner
  exact eval_make_node_inv ha (mkNode_HOK hb hc) hbody1

private theorem eval_rotate_left_inv {nh nr : Nat} {a b c : MTree} {x y : MName} {vx vy res : Val}
    (ha : a.HOK) (hb : b.HOK) (hc : c.HOK)
    (h : Eval prog [("t", encodeTree (MTree.node nh a x vx (MTree.node nr b y vy c)))]
      fn_rotate_left.body (Result.val res)) :
    res = encodeTree (mkNode (mkNode a x vx b) y vy c) := by
  unfold fn_rotate_left at h; dsimp only at h
  rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩
  cases eval_var_eq hvt rfl
  have hb1 := matchClause_con_hit rfl hmt
  rcases eval_matchE_inv hb1 with ⟨vr, hvr, hmr⟩
  cases eval_var_eq hvr rfl
  have hb2 := matchClause_con_hit rfl hmr
  rcases eval_global_inv hb2 with ⟨vs1, d1, hvs1, hlook1, _, hbody1⟩
  rw [lookup_make_node] at hlook1; injection hlook1 with hd1; subst hd1
  rcases evalList_4_inv hvs1 with ⟨vl', vy', vvy, vc, rfl, hvl', hvy', hvvy, hvc⟩
  cases eval_var_eq hvy' rfl; cases eval_var_eq hvvy rfl; cases eval_var_eq hvc rfl
  rcases eval_global_inv hvl' with ⟨vs2, d2, hvs2, hlook2, _, hbody2⟩
  rw [lookup_make_node] at hlook2; injection hlook2 with hd2; subst hd2
  rcases evalList_4_inv hvs2 with ⟨va, vx', vvx, vb, rfl, hva, hvx', hvvx, hvb⟩
  cases eval_var_eq hva rfl; cases eval_var_eq hvx' rfl
  cases eval_var_eq hvvx rfl; cases eval_var_eq hvb rfl
  have hinner := eval_make_node_inv ha hb hbody2
  subst hinner
  exact eval_make_node_inv (mkNode_HOK ha hb) hc hbody1

/-! #### 4.4 Soundness of `rebalance` (Lemma 2.3) -/

private theorem eval_rebalance_inv {l r : MTree} {k : MName} {v res : Val}
    (hl : l.AVL) (hr : r.AVL) (hlt : l.AllLt k) (hgt : r.AllGt k)
    (hbalL : l.height ≤ r.height + 2) (hbalR : r.height ≤ l.height + 2)
    (h : Eval prog [("l", encodeTree l), ("k", encodeName k), ("v", v), ("r", encodeTree r)]
      fn_rebalance.body (Result.val res)) :
    ∃ t' : MTree,
      res = encodeTree t' ∧
      t'.AVL ∧
      (∀ q, t'.hasKey q ↔ (l.hasKey q ∨ q = k ∨ r.hasKey q)) ∧
      (∀ q, t'.lookup q = (mkNode l k v r).lookup q) ∧
      (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 → t'.height = 1 + Nat.max l.height r.height) ∧
      Nat.max l.height r.height ≤ t'.height ∧
      t'.height ≤ Nat.max l.height r.height + 1 := by
  unfold fn_rebalance at h; dsimp only at h
  rcases eval_letE_inv h with ⟨vdiff, hvdiff, hbody⟩
  rcases eval_prim_inv hvdiff with ⟨pvs, hpvs, hp⟩
  rcases evalList_2_inv hpvs with ⟨pl, pr, rfl, hpl, hpr⟩
  rcases eval_global_inv hpl with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
  rw [lookup_tree_height] at hllook; injection hllook with hld; subst hld
  rcases evalList_1_inv hlvs with ⟨vl', rfl, hvl'⟩
  cases eval_var_eq hvl' rfl
  have hlh := eval_tree_height_inv hl.toHOK hlbody; subst hlh
  rcases eval_global_inv hpr with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
  rw [lookup_tree_height] at hrlook; injection hrlook with hrd; subst hrd
  rcases evalList_1_inv hrvs with ⟨vr', rfl, hvr'⟩
  cases eval_var_eq hvr' rfl
  have hrh := eval_tree_height_inv hr.toHOK hrbody; subst hrh
  simp only [evalPrim] at hp; injection hp with hp'; subst hp'
  rcases eval_matchE_inv hbody with ⟨vc1, hvc1, hmc1⟩
  rcases eval_prim_inv hvc1 with ⟨c1vs, hc1vs, hc1p⟩
  rcases evalList_2_inv hc1vs with ⟨c1a, c1b, rfl, hc1a, hc1b⟩
  have h1 := eval_int_inv hc1a; injection h1 with h1'; subst h1'
  cases eval_var_eq hc1b rfl
  simp only [evalPrim] at hc1p; injection hc1p with hc1p'; subst hc1p'
  cases hd1 : decide ((1 : Int) < (l.height : Int) - (r.height : Int)) with
  | true =>
    -- Left side too high: l.height = r.height + 2
    have hdiff_gt1 : (1 : Int) < (l.height : Int) - (r.height : Int) := of_decide_eq_true hd1
    have hl_eq : l.height = r.height + 2 := by omega
    rw [hd1] at hmc1
    have hbrL := matchClause_con_hit rfl hmc1
    cases l with
    | leaf => simp [MTree.height] at hl_eq
    | node hlh a x vx b =>
      rcases hl with ⟨ha, hb, hax, hbx, hhlh, hab1, hab2⟩
      have hxk : nameCmp x k = .lt := hlt x (Or.inr (Or.inl rfl))
      have hak : a.AllLt k := fun q hq => hlt q (Or.inl hq)
      have hbk : b.AllLt k := fun q hq => hlt q (Or.inr (Or.inr hq))
      rcases eval_matchE_inv hbrL with ⟨vbf, hvbf, hmbf⟩
      rcases eval_prim_inv hvbf with ⟨bfvs, hbfvs, hbfp⟩
      rcases evalList_2_inv hbfvs with ⟨bf1, bf2, rfl, hbf1, hbf2⟩
      have h0 := eval_int_inv hbf2; injection h0 with h0'; subst h0'
      rcases eval_global_inv hbf1 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
      rw [lookup_balance_factor] at hglook; injection hglook with hgd; subst hgd
      rcases evalList_1_inv hgvs with ⟨gv1, rfl, hgv1⟩
      cases eval_var_eq hgv1 rfl
      have hbf_val := eval_balance_factor_inv (t := MTree.node hlh a x vx b)
        ⟨ha.toHOK, hb.toHOK, hhlh⟩ hgbody
      dsimp only at hbf_val; subst hbf_val
      simp only [evalPrim] at hbfp; injection hbfp with hbfp'; subst hbfp'
      cases hbf_lt : decide ((a.height : Int) - (b.height : Int) < 0) with
      | true =>
        -- LR double rotation
        have hab_lt : a.height < b.height := by
          have := of_decide_eq_true hbf_lt; omega
        rw [hbf_lt] at hmbf
        have hbrLR := matchClause_con_hit rfl hmbf
        cases b with
        | leaf => simp [MTree.height] at hab_lt
        | node hbh b1 z vz b2 =>
          rcases hb with ⟨hb1, hb2, hb1z, hb2z, hhbh, hb12, hb21⟩
          have hxz : nameCmp x z = .lt := hbx z (Or.inr (Or.inl rfl))
          have hzk : nameCmp z k = .lt := hbk z (Or.inr (Or.inl rfl))
          have hxb1 : b1.AllGt x := fun q hq => hbx q (Or.inl hq)
          have hb2k : b2.AllLt k := fun q hq => hbk q (Or.inr (Or.inr hq))
          -- Unpack rotate-right (make-node (rotate-left l) k v r)
          rcases eval_global_inv hbrLR with ⟨rrvs, rrd, hrrvs, hrrlook, _, hrrbody⟩
          rw [lookup_rotate_right] at hrrlook; injection hrrlook with hrrd; subst hrrd
          rcases evalList_1_inv hrrvs with ⟨rr1, rfl, hrr1⟩
          rcases eval_global_inv hrr1 with ⟨mnvs, mnd, hmnvs, hmnlook, _, hmnbody⟩
          rw [lookup_make_node] at hmnlook; injection hmnlook with hmnd; subst hmnd
          rcases evalList_4_inv hmnvs with ⟨mn1, mn2, mn3, mn4, rfl, hmn1, hmn2, hmn3, hmn4⟩
          cases eval_var_eq hmn2 rfl; cases eval_var_eq hmn3 rfl; cases eval_var_eq hmn4 rfl
          rcases eval_global_inv hmn1 with ⟨rlvs, rld, hrlvs, hrllook, _, hrlbody⟩
          rw [lookup_rotate_left] at hrllook; injection hrllook with hrld; subst hrld
          rcases evalList_1_inv hrlvs with ⟨rl1, rfl, hrl1⟩
          cases eval_var_eq hrl1 rfl
          have hrl_res := eval_rotate_left_inv ha.toHOK hb1.toHOK hb2.toHOK hrlbody
          subst hrl_res
          have hmn_res := eval_make_node_inv
            (mkNode_HOK (mkNode_HOK ha.toHOK hb1.toHOK) hb2.toHOK) hr.toHOK hmnbody
          subst hmn_res
          have hrr_res := eval_rotate_right_inv
            (mkNode_HOK ha.toHOK hb1.toHOK) hb2.toHOK hr.toHOK hrrbody
          subst hrr_res
          refine ⟨mkNode (mkNode a x vx b1) z vz (mkNode b2 k v r), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · -- AVL
            have ha_h : a.height = r.height := by
              simp only [MTree.height, Nat.max] at hl_eq hab_lt hab2; omega
            have hb_h : (MTree.node hbh b1 z vz b2).height = r.height + 1 := by
              simp only [MTree.height, Nat.max] at hl_eq hab_lt hab2 ⊢; omega
            simp only [MTree.height] at hb_h
            have hll_avl : (mkNode a x vx b1).AVL :=
              ⟨ha, hb1, hax, hxb1, rfl, by unfold Nat.max at hb_h; omega, by unfold Nat.max at hb_h; omega⟩
            have hrr_avl : (mkNode b2 k v r).AVL :=
              ⟨hb2, hr, hb2k, hgt, rfl, by unfold Nat.max at hb_h; omega, by unfold Nat.max at hb_h; omega⟩
            have hll_lt : (mkNode a x vx b1).AllLt z := by
              intro q hq
              rcases hq with hqa | rfl | hqb1
              · exact nameCmp_trans (hax q hqa) hxz
              · exact hxz
              · exact hb1z q hqb1
            have hrr_gt : (mkNode b2 k v r).AllGt z := by
              intro q hq
              rcases hq with hqb2 | rfl | hqr
              · exact hb2z q hqb2
              · exact hzk
              · exact nameCmp_trans hzk (hgt q hqr)
            refine ⟨hll_avl, hrr_avl, hll_lt, hrr_gt, rfl, ?_, ?_⟩
            · simp only [mkNode, MTree.height]; unfold Nat.max at hb_h ⊢; omega
            · simp only [mkNode, MTree.height]; unfold Nat.max at hb_h ⊢; omega
          · -- hasKey
            intro q; simp only [mkNode, MTree.hasKey]
            constructor
            · rintro ((hqa | rfl | hqb1) | rfl | (hqb2 | rfl | hqr))
              · exact Or.inl (Or.inl hqa)
              · exact Or.inl (Or.inr (Or.inl rfl))
              · exact Or.inl (Or.inr (Or.inr (Or.inl hqb1)))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hqb2))))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr hqr)
            · rintro ((hqa | rfl | (hqb1 | rfl | hqb2)) | rfl | hqr)
              · exact Or.inl (Or.inl hqa)
              · exact Or.inl (Or.inr (Or.inl rfl))
              · exact Or.inl (Or.inr (Or.inr hqb1))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl hqb2))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr hqr)))
          · -- lookup
            intro q
            rw [rotate_right_lookup hzk q]
            simp only [mkNode, MTree.lookup]
            cases nameCmp q k with
            | lt =>
              have hrot := rotate_left_lookup (a := a) (b := b1) (c := b2) (vx := vx) (vy := vz) hxz q
              simpa only [mkNode, MTree.lookup] using hrot
            | eq => rfl
            | gt => rfl
          · intro h1 _; omega
          · -- height lower bound
            simp only [mkNode, MTree.height] at hl_eq hab_lt ⊢; unfold Nat.max at hl_eq hab_lt ⊢; omega
          · -- height upper bound
            simp only [mkNode, MTree.height] at hl_eq hab_lt ⊢; unfold Nat.max at hl_eq hab_lt ⊢; omega
      | false =>
        -- LL single rotation
        have hab_ge : b.height ≤ a.height := by
          have := of_decide_eq_false hbf_lt; omega
        rw [hbf_lt] at hmbf
        have hmbf2 := matchClause_con_miss (by decide) hmbf
        have hbrLL := matchClause_con_hit rfl hmbf2
        rcases eval_global_inv hbrLL with ⟨rrvs, rrd, hrrvs, hrrlook, _, hrrbody⟩
        rw [lookup_rotate_right] at hrrlook; injection hrrlook with hrrd; subst hrrd
        rcases evalList_1_inv hrrvs with ⟨rr1, rfl, hrr1⟩
        rcases eval_global_inv hrr1 with ⟨mnvs, mnd, hmnvs, hmnlook, _, hmnbody⟩
        rw [lookup_make_node] at hmnlook; injection hmnlook with hmnd; subst hmnd
        rcases evalList_4_inv hmnvs with ⟨mn1, mn2, mn3, mn4, rfl, hmn1, hmn2, hmn3, hmn4⟩
        cases eval_var_eq hmn1 rfl; cases eval_var_eq hmn2 rfl
        cases eval_var_eq hmn3 rfl; cases eval_var_eq hmn4 rfl
        have hmn_res := eval_make_node_inv (l := MTree.node hlh a x vx b)
          ⟨ha.toHOK, hb.toHOK, hhlh⟩ hr.toHOK hmnbody
        subst hmn_res
        have hrr_res := eval_rotate_right_inv ha.toHOK hb.toHOK hr.toHOK hrrbody
        subst hrr_res
        refine ⟨mkNode a x vx (mkNode b k v r), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- AVL
          simp only [MTree.height] at hl_eq
          have hrr_avl : (mkNode b k v r).AVL :=
            ⟨hb, hr, hbk, hgt, rfl, by unfold Nat.max at hl_eq; omega, by unfold Nat.max at hl_eq; omega⟩
          have hrr_gt : (mkNode b k v r).AllGt x := by
            intro q hq
            rcases hq with hqb | rfl | hqr
            · exact hbx q hqb
            · exact hxk
            · exact nameCmp_trans hxk (hgt q hqr)
          refine ⟨ha, hrr_avl, hax, hrr_gt, rfl, ?_, ?_⟩
          · simp only [mkNode, MTree.height]; unfold Nat.max at hl_eq ⊢; omega
          · simp only [mkNode, MTree.height]; unfold Nat.max at hl_eq ⊢; omega
        · -- hasKey
          intro q; simp only [mkNode, MTree.hasKey]
          constructor
          · rintro (hqa | rfl | (hqb | rfl | hqr))
            · exact Or.inl (Or.inl hqa)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr hqb))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hqr)
          · rintro ((hqa | rfl | hqb) | rfl | hqr)
            · exact Or.inl hqa
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl hqb))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hqr)))
        · -- lookup
          intro q
          have hrot := rotate_right_lookup (a := a) (b := b) (c := r) (vx := vx) (vy := v) hxk q
          simpa only [mkNode, MTree.lookup] using hrot
        · intro h1 _; omega
        · simp only [mkNode, MTree.height] at hl_eq ⊢; unfold Nat.max at hl_eq ⊢; omega
        · simp only [mkNode, MTree.height] at hl_eq ⊢; unfold Nat.max at hl_eq ⊢; omega
  | false =>
    have hdiff_le1 : ¬ ((1 : Int) < (l.height : Int) - (r.height : Int)) := of_decide_eq_false hd1
    rw [hd1] at hmc1
    have hmc1' := matchClause_con_miss (by decide) hmc1
    have hbrNotL := matchClause_con_hit rfl hmc1'
    rcases eval_matchE_inv hbrNotL with ⟨vc2, hvc2, hmc2⟩
    rcases eval_prim_inv hvc2 with ⟨c2vs, hc2vs, hc2p⟩
    rcases evalList_2_inv hc2vs with ⟨c2a, c2b, rfl, hc2a, hc2b⟩
    cases eval_var_eq hc2a rfl
    have hm1 := eval_int_inv hc2b; injection hm1 with hm1'; subst hm1'
    simp only [evalPrim] at hc2p; injection hc2p with hc2p'; subst hc2p'
    cases hd2 : decide ((l.height : Int) - (r.height : Int) < -1) with
    | true =>
      -- Right side too high: r.height = l.height + 2
      have hdiff_ltm1 : (l.height : Int) - (r.height : Int) < -1 := of_decide_eq_true hd2
      have hr_eq : r.height = l.height + 2 := by omega
      rw [hd2] at hmc2
      have hbrR := matchClause_con_hit rfl hmc2
      cases r with
      | leaf => simp [MTree.height] at hr_eq
      | node hrh b y vy c =>
        rcases hr with ⟨hb, hc, hby, hcy, hhrh, hbc1, hbc2⟩
        have hky : nameCmp k y = .lt := hgt y (Or.inr (Or.inl rfl))
        have hkb : b.AllGt k := fun q hq => hgt q (Or.inl hq)
        have hkc : c.AllGt k := fun q hq => hgt q (Or.inr (Or.inr hq))
        rcases eval_matchE_inv hbrR with ⟨vbf, hvbf, hmbf⟩
        rcases eval_prim_inv hvbf with ⟨bfvs, hbfvs, hbfp⟩
        rcases evalList_2_inv hbfvs with ⟨bf1, bf2, rfl, hbf1, hbf2⟩
        have h0 := eval_int_inv hbf1; injection h0 with h0'; subst h0'
        rcases eval_global_inv hbf2 with ⟨gvs, gd, hgvs, hglook, _, hgbody⟩
        rw [lookup_balance_factor] at hglook; injection hglook with hgd; subst hgd
        rcases evalList_1_inv hgvs with ⟨gv1, rfl, hgv1⟩
        cases eval_var_eq hgv1 rfl
        have hbf_val := eval_balance_factor_inv (t := MTree.node hrh b y vy c)
          ⟨hb.toHOK, hc.toHOK, hhrh⟩ hgbody
        dsimp only at hbf_val; subst hbf_val
        simp only [evalPrim] at hbfp; injection hbfp with hbfp'; subst hbfp'
        cases hbf_gt : decide ((0 : Int) < (b.height : Int) - (c.height : Int)) with
        | true =>
          -- RL double rotation
          have hbc_gt : c.height < b.height := by
            have := of_decide_eq_true hbf_gt; omega
          rw [hbf_gt] at hmbf
          have hbrRL := matchClause_con_hit rfl hmbf
          cases b with
          | leaf => simp [MTree.height] at hbc_gt
          | node hbh b1 z vz b2 =>
            rcases hb with ⟨hb1, hb2, hb1z, hb2z, hhbh, hb12, hb21⟩
            have hkz : nameCmp k z = .lt := hkb z (Or.inr (Or.inl rfl))
            have hzy : nameCmp z y = .lt := hby z (Or.inr (Or.inl rfl))
            have hkb1 : b1.AllGt k := fun q hq => hkb q (Or.inl hq)
            have hb2y : b2.AllLt y := fun q hq => hby q (Or.inr (Or.inr hq))
            -- Unpack rotate-left (make-node l k v (rotate-right r))
            rcases eval_global_inv hbrRL with ⟨rlvs, rld, hrlvs, hrllook, _, hrlbody⟩
            rw [lookup_rotate_left] at hrllook; injection hrllook with hrld; subst hrld
            rcases evalList_1_inv hrlvs with ⟨rl1, rfl, hrl1⟩
            rcases eval_global_inv hrl1 with ⟨mnvs, mnd, hmnvs, hmnlook, _, hmnbody⟩
            rw [lookup_make_node] at hmnlook; injection hmnlook with hmnd; subst hmnd
            rcases evalList_4_inv hmnvs with ⟨mn1, mn2, mn3, mn4, rfl, hmn1, hmn2, hmn3, hmn4⟩
            cases eval_var_eq hmn1 rfl; cases eval_var_eq hmn2 rfl; cases eval_var_eq hmn3 rfl
            rcases eval_global_inv hmn4 with ⟨rrvs, rrd, hrrvs, hrrlook, _, hrrbody⟩
            rw [lookup_rotate_right] at hrrlook; injection hrrlook with hrrd; subst hrrd
            rcases evalList_1_inv hrrvs with ⟨rr1, rfl, hrr1⟩
            cases eval_var_eq hrr1 rfl
            have hrr_res := eval_rotate_right_inv hb1.toHOK hb2.toHOK hc.toHOK hrrbody
            subst hrr_res
            have hmn_res := eval_make_node_inv
              hl.toHOK (mkNode_HOK hb1.toHOK (mkNode_HOK hb2.toHOK hc.toHOK)) hmnbody
            subst hmn_res
            have hrl_res := eval_rotate_left_inv
              hl.toHOK hb1.toHOK (mkNode_HOK hb2.toHOK hc.toHOK) hrlbody
            subst hrl_res
            refine ⟨mkNode (mkNode l k v b1) z vz (mkNode b2 y vy c), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · -- AVL
              have hc_h : c.height = l.height := by
                simp only [MTree.height, Nat.max] at hr_eq hbc_gt hbc1; omega
              have hb_h : (MTree.node hbh b1 z vz b2).height = l.height + 1 := by
                simp only [MTree.height, Nat.max] at hr_eq hbc_gt hbc1 ⊢; omega
              simp only [MTree.height] at hb_h
              have hll_avl : (mkNode l k v b1).AVL :=
                ⟨hl, hb1, hlt, hkb1, rfl, by unfold Nat.max at hb_h; omega, by unfold Nat.max at hb_h; omega⟩
              have hrr_avl : (mkNode b2 y vy c).AVL :=
                ⟨hb2, hc, hb2y, hcy, rfl, by unfold Nat.max at hb_h; omega, by unfold Nat.max at hb_h; omega⟩
              have hll_lt : (mkNode l k v b1).AllLt z := by
                intro q hq
                rcases hq with hql | rfl | hqb1
                · exact nameCmp_trans (hlt q hql) hkz
                · exact hkz
                · exact hb1z q hqb1
              have hrr_gt : (mkNode b2 y vy c).AllGt z := by
                intro q hq
                rcases hq with hqb2 | rfl | hqc
                · exact hb2z q hqb2
                · exact hzy
                · exact nameCmp_trans hzy (hcy q hqc)
              refine ⟨hll_avl, hrr_avl, hll_lt, hrr_gt, rfl, ?_, ?_⟩
              · simp only [mkNode, MTree.height]; unfold Nat.max at hb_h ⊢; omega
              · simp only [mkNode, MTree.height]; unfold Nat.max at hb_h ⊢; omega
            · -- hasKey
              intro q; simp only [mkNode, MTree.hasKey]
              constructor
              · rintro ((hql | rfl | hqb1) | rfl | (hqb2 | rfl | hqc))
                · exact Or.inl hql
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl (Or.inl hqb1)))
                · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
                · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr hqb2))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr hqc)))
              · rintro (hql | rfl | ((hqb1 | rfl | hqb2) | rfl | hqc))
                · exact Or.inl (Or.inl hql)
                · exact Or.inl (Or.inr (Or.inl rfl))
                · exact Or.inl (Or.inr (Or.inr hqb1))
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl hqb2))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr hqc)))
            · -- lookup
              intro q
              rw [rotate_left_lookup hkz q]
              simp only [mkNode, MTree.lookup]
              cases nameCmp q k with
              | lt => rfl
              | eq => rfl
              | gt =>
                have hrot := rotate_right_lookup (a := b1) (b := b2) (c := c) (vx := vz) (vy := vy) hzy q
                simpa only [mkNode, MTree.lookup] using hrot
            · intro _ h2; omega
            · simp only [mkNode, MTree.height] at hr_eq hbc_gt ⊢; unfold Nat.max at hr_eq hbc_gt ⊢; omega
            · simp only [mkNode, MTree.height] at hr_eq hbc_gt ⊢; unfold Nat.max at hr_eq hbc_gt ⊢; omega
        | false =>
          -- RR single rotation
          have hbc_le : b.height ≤ c.height := by
            have := of_decide_eq_false hbf_gt; omega
          rw [hbf_gt] at hmbf
          have hmbf2 := matchClause_con_miss (by decide) hmbf
          have hbrRR := matchClause_con_hit rfl hmbf2
          rcases eval_global_inv hbrRR with ⟨rlvs, rld, hrlvs, hrllook, _, hrlbody⟩
          rw [lookup_rotate_left] at hrllook; injection hrllook with hrld; subst hrld
          rcases evalList_1_inv hrlvs with ⟨rl1, rfl, hrl1⟩
          rcases eval_global_inv hrl1 with ⟨mnvs, mnd, hmnvs, hmnlook, _, hmnbody⟩
          rw [lookup_make_node] at hmnlook; injection hmnlook with hmnd; subst hmnd
          rcases evalList_4_inv hmnvs with ⟨mn1, mn2, mn3, mn4, rfl, hmn1, hmn2, hmn3, hmn4⟩
          cases eval_var_eq hmn1 rfl; cases eval_var_eq hmn2 rfl
          cases eval_var_eq hmn3 rfl; cases eval_var_eq hmn4 rfl
          have hmn_res := eval_make_node_inv (r := MTree.node hrh b y vy c)
            hl.toHOK ⟨hb.toHOK, hc.toHOK, hhrh⟩ hmnbody
          subst hmn_res
          have hrl_res := eval_rotate_left_inv hl.toHOK hb.toHOK hc.toHOK hrlbody
          subst hrl_res
          refine ⟨mkNode (mkNode l k v b) y vy c, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · -- AVL
            simp only [MTree.height] at hr_eq
            have hll_avl : (mkNode l k v b).AVL :=
              ⟨hl, hb, hlt, hkb, rfl, by unfold Nat.max at hr_eq; omega, by unfold Nat.max at hr_eq; omega⟩
            have hll_lt : (mkNode l k v b).AllLt y := by
              intro q hq
              rcases hq with hql | rfl | hqb
              · exact nameCmp_trans (hlt q hql) hky
              · exact hky
              · exact hby q hqb
            refine ⟨hll_avl, hc, hll_lt, hcy, rfl, ?_, ?_⟩
            · simp only [mkNode, MTree.height]; unfold Nat.max at hr_eq ⊢; omega
            · simp only [mkNode, MTree.height]; unfold Nat.max at hr_eq ⊢; omega
          · -- hasKey
            intro q; simp only [mkNode, MTree.hasKey]
            constructor
            · rintro ((hql | rfl | hqb) | rfl | hqc)
              · exact Or.inl hql
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl hqb))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr hqc)))
            · rintro (hql | rfl | (hqb | rfl | hqc))
              · exact Or.inl (Or.inl hql)
              · exact Or.inl (Or.inr (Or.inl rfl))
              · exact Or.inl (Or.inr (Or.inr hqb))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr hqc)
          · -- lookup
            intro q
            have hrot := rotate_left_lookup (a := l) (b := b) (c := c) (vx := v) (vy := vy) hky q
            simpa only [mkNode, MTree.lookup] using hrot
          · intro _ h2; omega
          · simp only [mkNode, MTree.height] at hr_eq ⊢; unfold Nat.max at hr_eq ⊢; omega
          · simp only [mkNode, MTree.height] at hr_eq ⊢; unfold Nat.max at hr_eq ⊢; omega
    | false =>
      -- Already balanced: diff ∈ {-1, 0, 1}
      have hdiff_gem1 : ¬ ((l.height : Int) - (r.height : Int) < -1) := of_decide_eq_false hd2
      rw [hd2] at hmc2
      have hmc2' := matchClause_con_miss (by decide) hmc2
      have hbrEq := matchClause_con_hit rfl hmc2'
      rcases eval_global_inv hbrEq with ⟨mnvs, mnd, hmnvs, hmnlook, _, hmnbody⟩
      rw [lookup_make_node] at hmnlook; injection hmnlook with hmnd; subst hmnd
      rcases evalList_4_inv hmnvs with ⟨mn1, mn2, mn3, mn4, rfl, hmn1, hmn2, hmn3, hmn4⟩
      cases eval_var_eq hmn1 rfl; cases eval_var_eq hmn2 rfl
      cases eval_var_eq hmn3 rfl; cases eval_var_eq hmn4 rfl
      have hmn_res := eval_make_node_inv hl.toHOK hr.toHOK hmnbody
      subst hmn_res
      refine ⟨mkNode l k v r, rfl, ?_, fun _ => Iff.rfl, fun _ => rfl, ?_, ?_, ?_⟩
      · exact ⟨hl, hr, hlt, hgt, rfl, by omega, by omega⟩
      · intro _ _; rfl
      · simp only [mkNode, MTree.height]; omega
      · simp only [mkNode, MTree.height]; omega

/-! #### 4.5 Soundness of `tree-insert` (Theorem 2.4) and `tree-lookup` (Theorem 2.5) -/

theorem tree_insert_sound : ∀ (t : MTree) (name : MName) (c : Val) {res : Val},
    t.AVL → ¬ t.hasKey name →
    Eval prog [("t", encodeTree t), ("name", encodeName name), ("c", c)]
      fn_tree_insert.body (Result.val res) →
    ∃ t' : MTree,
      res = encodeTree t' ∧
      t'.AVL ∧
      (∀ q, t'.hasKey q ↔ (q = name ∨ t.hasKey q)) ∧
      (∀ q, t'.lookup q = if q = name then some c else t.lookup q) ∧
      t.height ≤ t'.height ∧
      t'.height ≤ t.height + 1
  | .leaf, name, c, res, _, _, h => by
      unfold fn_tree_insert at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩
      cases eval_var_eq hvt rfl
      have hb := matchClause_con_hit rfl hmt
      rcases eval_global_inv hb with ⟨mvs, md, hmvs, hmlook, _, hmbody⟩
      rw [lookup_make_node] at hmlook; injection hmlook with hmd; subst hmd
      rcases evalList_4_inv hmvs with ⟨m1, m2, m3, m4, rfl, hm1, hm2, hm3, hm4⟩
      rcases eval_con_inv hm1 with ⟨lvs1, hlvs1, hm1'⟩
      rw [evalList_nil_inv hlvs1] at hm1'; injection hm1' with hm1''; subst hm1''
      cases eval_var_eq hm2 rfl; cases eval_var_eq hm3 rfl
      rcases eval_con_inv hm4 with ⟨lvs4, hlvs4, hm4'⟩
      rw [evalList_nil_inv hlvs4] at hm4'; injection hm4' with hm4''; subst hm4''
      have hres := eval_make_node_inv (l := .leaf) (r := .leaf) trivial trivial hmbody
      subst hres
      refine ⟨mkNode .leaf name c .leaf, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨trivial, trivial, fun _ h => False.elim h, fun _ h => False.elim h, rfl, Nat.le_succ 0, Nat.le_succ 0⟩
      · intro q; simp only [mkNode, MTree.hasKey, false_or, or_false]
      · intro q
        simp only [mkNode, MTree.lookup]
        cases hcmp : nameCmp q name with
        | eq =>
          have hq : q = name := (nameCmp_eq_iff q name).mp hcmp
          simp only [hq, ↓reduceIte]
        | lt =>
          have hne : q ≠ name := nameCmp_ne_of_lt hcmp
          simp only [hne, ↓reduceIte]
        | gt =>
          have hne : q ≠ name := nameCmp_ne_of_gt hcmp
          simp only [hne, ↓reduceIte]
      · simp [mkNode, MTree.height]
      · simp [mkNode, MTree.height]
  | .node nh l k v r, name, c, res, ⟨hl, hr, hlt, hgt, hnh, hbalL, hbalR⟩, hnotIn, h => by
      unfold fn_tree_insert at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩
      cases eval_var_eq hvt rfl
      have hmt := matchClause_con_miss (by decide) hmt
      have hb := matchClause_con_hit rfl hmt
      rcases eval_matchE_inv hb with ⟨vcmp, hvcmp, hmcmp⟩
      rcases eval_global_inv hvcmp with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
      rw [lookup_name_compare] at hclook; injection hclook with hcd; subst hcd
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
      have hcmp_val := eval_name_compare_inv name k hcbody
      subst hcmp_val
      cases hnk : nameCmp name k with
      | lt =>
        rw [hnk] at hmcmp
        have hbL := matchClause_con_hit rfl hmcmp
        rcases eval_global_inv hbL with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [lookup_rebalance] at hrlook; injection hrlook with hrd; subst hrd
        rcases evalList_4_inv hrvs with ⟨r1, r2, r3, r4, rfl, hr1, hr2, hr3, hr4⟩
        cases eval_var_eq hr2 rfl; cases eval_var_eq hr3 rfl; cases eval_var_eq hr4 rfl
        rcases eval_global_inv hr1 with ⟨ivs, id, hivs, hilook, _, hibody⟩
        rw [lookup_tree_insert] at hilook; injection hilook with hid; subst hid
        rcases evalList_3_inv hivs with ⟨i1, i2, i3, rfl, hi1, hi2, hi3⟩
        cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl; cases eval_var_eq hi3 rfl
        have hnotInL : ¬ l.hasKey name := fun h => hnotIn (Or.inl h)
        rcases tree_insert_sound l name c hl hnotInL hibody with
          ⟨l', hl'eq, hl'avl, hl'keys, hl'look, hl'h1, hl'h2⟩
        subst hl'eq
        have hl'lt : l'.AllLt k := by
          intro q hq
          rcases (hl'keys q).mp hq with rfl | hql
          · exact hnk
          · exact hlt q hql
        rcases eval_rebalance_inv hl'avl hr hl'lt hgt (by omega) (by omega) hrbody with
          ⟨t', ht'eq, ht'avl, ht'keys, ht'look, ht'heq, ht'h1, ht'h2⟩
        refine ⟨t', ht'eq, ht'avl, ?_, ?_, ?_, ?_⟩
        · intro q
          rw [ht'keys q, hl'keys q]
          simp only [MTree.hasKey]
          constructor
          · rintro ((rfl | hql) | rfl | hqr)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hql)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr hqr))
          · rintro (rfl | hql | rfl | hqr)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr hql)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hqr)
        · intro q
          rw [ht'look q]
          simp only [mkNode, MTree.lookup]
          cases hqk : nameCmp q k with
          | lt => exact hl'look q
          | eq =>
            have hq : q = k := (nameCmp_eq_iff q k).mp hqk
            have hne : q ≠ name := fun heq => nameCmp_ne_of_lt hnk (heq.symm.trans hq)
            simp only [hne, ↓reduceIte]
          | gt =>
            have hkq : nameCmp k q = .lt := (nameCmp_dual k q).mpr hqk
            have hne : q ≠ name := fun heq =>
              nameCmp_irrefl name (nameCmp_trans hnk (heq ▸ hkq))
            simp only [hne, ↓reduceIte]
        · simp only [MTree.height] at ht'heq ht'h1 ⊢
          by_cases hcase : l'.height ≤ r.height + 1
          · have heq := ht'heq hcase (by omega)
            unfold Nat.max at heq ⊢; omega
          · unfold Nat.max at ht'h1 ⊢; omega
        · simp only [MTree.height] at ht'h2 ⊢; unfold Nat.max at ht'h2 ⊢; omega
      | gt =>
        rw [hnk] at hmcmp
        have hmcmp2 := matchClause_con_miss (by decide) hmcmp
        have hbR := matchClause_con_hit rfl hmcmp2
        rcases eval_global_inv hbR with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [lookup_rebalance] at hrlook; injection hrlook with hrd; subst hrd
        rcases evalList_4_inv hrvs with ⟨r1, r2, r3, r4, rfl, hr1, hr2, hr3, hr4⟩
        cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl; cases eval_var_eq hr3 rfl
        rcases eval_global_inv hr4 with ⟨ivs, id, hivs, hilook, _, hibody⟩
        rw [lookup_tree_insert] at hilook; injection hilook with hid; subst hid
        rcases evalList_3_inv hivs with ⟨i1, i2, i3, rfl, hi1, hi2, hi3⟩
        cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl; cases eval_var_eq hi3 rfl
        have hnotInR : ¬ r.hasKey name := fun h => hnotIn (Or.inr (Or.inr h))
        rcases tree_insert_sound r name c hr hnotInR hibody with
          ⟨r', hr'eq, hr'avl, hr'keys, hr'look, hr'h1, hr'h2⟩
        subst hr'eq
        have hkn : nameCmp k name = .lt := (nameCmp_dual k name).mpr hnk
        have hr'gt : r'.AllGt k := by
          intro q hq
          rcases (hr'keys q).mp hq with rfl | hqr
          · exact hkn
          · exact hgt q hqr
        rcases eval_rebalance_inv hl hr'avl hlt hr'gt (by omega) (by omega) hrbody with
          ⟨t', ht'eq, ht'avl, ht'keys, ht'look, ht'heq, ht'h1, ht'h2⟩
        refine ⟨t', ht'eq, ht'avl, ?_, ?_, ?_, ?_⟩
        · intro q
          rw [ht'keys q, hr'keys q]
          simp only [MTree.hasKey]
          constructor
          · rintro (hql | rfl | (rfl | hqr))
            · exact Or.inr (Or.inl hql)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr hqr))
          · rintro (rfl | hql | rfl | hqr)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl hql
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr hqr))
        · intro q
          rw [ht'look q]
          simp only [mkNode, MTree.lookup]
          cases hqk : nameCmp q k with
          | lt =>
            have hne : q ≠ name := fun heq =>
              nameCmp_irrefl k (nameCmp_trans hkn (heq ▸ hqk))
            simp only [hne, ↓reduceIte]
          | eq =>
            have hq : q = k := (nameCmp_eq_iff q k).mp hqk
            have hne : q ≠ name := fun heq => nameCmp_ne_of_gt hnk (heq.symm.trans hq)
            simp only [hne, ↓reduceIte]
          | gt => exact hr'look q
        · simp only [MTree.height] at ht'heq ht'h1 ⊢
          by_cases hcase : r'.height ≤ l.height + 1
          · have heq := ht'heq (by omega) hcase
            unfold Nat.max at heq ⊢; omega
          · unfold Nat.max at ht'h1 ⊢; omega
        · simp only [MTree.height] at ht'h2 ⊢; unfold Nat.max at ht'h2 ⊢; omega
      | eq =>
        have hne : name = k := (nameCmp_eq_iff name k).mp hnk
        exact absurd (Or.inr (Or.inl hne)) hnotIn

theorem tree_insert_dup_no_val : ∀ (t : MTree) (name : MName) (c : Val),
    t.BST → t.hasKey name →
    ¬ ∃ res, Eval prog [("t", encodeTree t), ("name", encodeName name), ("c", c)]
      fn_tree_insert.body (Result.val res)
  | .leaf, _, _, _, hIn => False.elim hIn
  | .node _ l k v r, name, c, ⟨hl, hr, hlt, hgt⟩, hIn => by
      rintro ⟨res, h⟩
      unfold fn_tree_insert at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩
      cases eval_var_eq hvt rfl
      have hmt := matchClause_con_miss (by decide) hmt
      have hb := matchClause_con_hit rfl hmt
      rcases eval_matchE_inv hb with ⟨vcmp, hvcmp, hmcmp⟩
      rcases eval_global_inv hvcmp with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
      rw [lookup_name_compare] at hclook; injection hclook with hcd; subst hcd
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
      have hcmp_val := eval_name_compare_inv name k hcbody
      subst hcmp_val
      cases hnk : nameCmp name k with
      | lt =>
        rw [hnk] at hmcmp
        have hbL := matchClause_con_hit rfl hmcmp
        rcases eval_global_inv hbL with ⟨rvs, rd, hrvs, _, _, _⟩
        rcases evalList_4_inv hrvs with ⟨r1, _, _, _, rfl, hr1, _, _, _⟩
        rcases eval_global_inv hr1 with ⟨ivs, id, hivs, hilook, _, hibody⟩
        rw [lookup_tree_insert] at hilook; injection hilook with hid; subst hid
        rcases evalList_3_inv hivs with ⟨i1, i2, i3, rfl, hi1, hi2, hi3⟩
        cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl; cases eval_var_eq hi3 rfl
        have hInL : l.hasKey name := by
          rcases hIn with h1 | rfl | h3
          · exact h1
          · exact absurd hnk (nameCmp_irrefl name)
          · exact absurd (nameCmp_trans hnk (hgt name h3)) (nameCmp_irrefl name)
        exact tree_insert_dup_no_val l name c hl hInL ⟨r1, hibody⟩
      | gt =>
        rw [hnk] at hmcmp
        have hmcmp2 := matchClause_con_miss (by decide) hmcmp
        have hbR := matchClause_con_hit rfl hmcmp2
        rcases eval_global_inv hbR with ⟨rvs, rd, hrvs, _, _, _⟩
        rcases evalList_4_inv hrvs with ⟨_, _, _, r4, rfl, _, _, _, hr4⟩
        rcases eval_global_inv hr4 with ⟨ivs, id, hivs, hilook, _, hibody⟩
        rw [lookup_tree_insert] at hilook; injection hilook with hid; subst hid
        rcases evalList_3_inv hivs with ⟨i1, i2, i3, rfl, hi1, hi2, hi3⟩
        cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl; cases eval_var_eq hi3 rfl
        have hkn : nameCmp k name = .lt := (nameCmp_dual k name).mpr hnk
        have hInR : r.hasKey name := by
          rcases hIn with h1 | rfl | h3
          · exact absurd (nameCmp_trans hkn (hlt name h1)) (nameCmp_irrefl k)
          · exact absurd hkn (nameCmp_irrefl name)
          · exact h3
        exact tree_insert_dup_no_val r name c hr hInR ⟨r4, hibody⟩
      | eq =>
        rw [hnk] at hmcmp
        have hmcmp2 := matchClause_con_miss (by decide) hmcmp
        have hmcmp3 := matchClause_con_miss (by decide) hmcmp2
        have hbE := matchClause_con_hit rfl hmcmp3
        exact eval_abort_val_false hbE

theorem tree_lookup_sound : ∀ (t : MTree) (name : MName) {r : Val},
    Eval prog [("t", encodeTree t), ("name", encodeName name)]
      fn_tree_lookup.body (Result.val r) →
    r = encodeOption (t.lookup name)
  | .leaf, name, r, h => by
      unfold fn_tree_lookup at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩
      cases eval_var_eq hvt rfl
      have hb := matchClause_con_hit rfl hmt
      rcases eval_con_inv hb with ⟨vs, hvs, hr⟩
      rw [evalList_nil_inv hvs] at hr; injection hr
  | .node _ l k v rt, name, r, h => by
      unfold fn_tree_lookup at h; dsimp only at h
      rcases eval_matchE_inv h with ⟨vt, hvt, hmt⟩
      cases eval_var_eq hvt rfl
      have hmt := matchClause_con_miss (by decide) hmt
      have hb := matchClause_con_hit rfl hmt
      rcases eval_matchE_inv hb with ⟨vcmp, hvcmp, hmcmp⟩
      rcases eval_global_inv hvcmp with ⟨cvs, cd, hcvs, hclook, _, hcbody⟩
      rw [lookup_name_compare] at hclook; injection hclook with hcd; subst hcd
      rcases evalList_2_inv hcvs with ⟨c1, c2, rfl, hc1, hc2⟩
      cases eval_var_eq hc1 rfl; cases eval_var_eq hc2 rfl
      have hcmp_val := eval_name_compare_inv name k hcbody
      subst hcmp_val
      simp only [MTree.lookup]
      cases hnk : nameCmp name k with
      | lt =>
        rw [hnk] at hmcmp
        have hbL := matchClause_con_hit rfl hmcmp
        rcases eval_global_inv hbL with ⟨lvs, ld, hlvs, hllook, _, hlbody⟩
        rw [lookup_tree_lookup] at hllook; injection hllook with hld; subst hld
        rcases evalList_2_inv hlvs with ⟨l1, l2, rfl, hl1, hl2⟩
        cases eval_var_eq hl1 rfl; cases eval_var_eq hl2 rfl
        exact tree_lookup_sound l name hlbody
      | gt =>
        rw [hnk] at hmcmp
        have hmcmp2 := matchClause_con_miss (by decide) hmcmp
        have hbR := matchClause_con_hit rfl hmcmp2
        rcases eval_global_inv hbR with ⟨rvs, rd, hrvs, hrlook, _, hrbody⟩
        rw [lookup_tree_lookup] at hrlook; injection hrlook with hrd; subst hrd
        rcases evalList_2_inv hrvs with ⟨r1, r2, rfl, hr1, hr2⟩
        cases eval_var_eq hr1 rfl; cases eval_var_eq hr2 rfl
        exact tree_lookup_sound rt name hrbody
      | eq =>
        rw [hnk] at hmcmp
        have hmcmp2 := matchClause_con_miss (by decide) hmcmp
        have hmcmp3 := matchClause_con_miss (by decide) hmcmp2
        have hbE := matchClause_con_hit rfl hmcmp3
        rcases eval_con_inv hbE with ⟨svs, hsvs, hr⟩
        rcases evalList_1_inv hsvs with ⟨sv, rfl, hsv⟩
        cases eval_var_eq hsv rfl
        injection hr

/-! ### 5. Top-level O-ENV-1 theorems (exported for self-verification) -/

/-- **O-ENV-1 (Theorem 1.3):** `name-compare` computes `nameCmp`, which is a
    strict total order with equality on domain **D** (names and extension IDs). -/
theorem O_ENV_1_name_compare_order (a b c : MName) :
    (∀ r, Eval prog [("a", encodeName a), ("b", encodeName b)]
        fn_name_compare.body (Result.val r) → r = encodeOrd (nameCmp a b)) ∧
    (nameCmp a b = .eq ↔ a = b) ∧
    (nameCmp a b = .lt ↔ nameCmp b a = .gt) ∧
    (nameCmp a b = .lt → nameCmp b c = .lt → nameCmp a c = .lt) :=
  ⟨fun _ h => eval_name_compare_inv a b h,
   nameCmp_eq_iff a b,
   nameCmp_dual a b,
   nameCmp_trans⟩

/-- **O-ENV-1 (Corollary 2.6(1)):** `empty-env` constructs `(Env (Leaf) (NatValidated))`,
    and `env-lookup` on it returns `(None)` for every name. -/
theorem O_ENV_1_empty_env_lookup (env0 r : Val) (name : MName)
    (he : Eval prog [] fn_empty_env.body (Result.val env0))
    (hl : Eval prog [("env", env0), ("name", encodeName name)]
      fn_env_lookup.body (Result.val r)) :
    r = Val.con "None" [] := by
  unfold fn_empty_env at he; dsimp only at he
  rcases eval_con_inv he with ⟨evs, hevs, henv0⟩
  rcases evalList_2_inv hevs with ⟨et, em, rfl, het, hem⟩
  rcases eval_con_inv het with ⟨lvs, hlvs, het'⟩
  rw [evalList_nil_inv hlvs] at het'; injection het' with het''; subst het''
  injection henv0 with henv0'; subst henv0'
  unfold fn_env_lookup at hl; dsimp only at hl
  rcases eval_matchE_inv hl with ⟨ve, hve, hme⟩
  cases eval_var_eq hve rfl
  have hb := matchClause_con_hit rfl hme
  rcases eval_global_inv hb with ⟨tvs, td, htvs, htlook, _, htbody⟩
  rw [lookup_tree_lookup] at htlook; injection htlook with htd; subst htd
  rcases evalList_2_inv htvs with ⟨t1, t2, rfl, ht1, ht2⟩
  cases eval_var_eq ht1 rfl; cases eval_var_eq ht2 rfl
  exact tree_lookup_sound .leaf name htbody

/-- **O-ENV-1 (Theorem 2.4 & Corollary 2.6(2)):** `env-insert` on an ENC-5 environment
    with a fresh name preserves ENC-5 (`MTree.AVL`) and the trust mode, maps `name` to
    `some c`, and leaves every other key unchanged. -/
theorem O_ENV_1_env_insert_sound (t : MTree) (m c env' : Val) (name : MName)
    (havl : t.AVL) (hfresh : t.lookup name = none)
    (hins : Eval prog [("env", encodeEnv t m), ("name", encodeName name), ("c", c)]
      fn_env_insert.body (Result.val env')) :
    ∃ t' : MTree,
      env' = encodeEnv t' m ∧
      t'.AVL ∧
      t'.lookup name = some c ∧
      (∀ other, other ≠ name → t'.lookup other = t.lookup other) := by
  unfold fn_env_insert at hins; dsimp only at hins
  rcases eval_matchE_inv hins with ⟨ve, hve, hme⟩
  cases eval_var_eq hve rfl
  have hb := matchClause_con_hit rfl hme
  rcases eval_con_inv hb with ⟨cvs, hcvs, henv'⟩
  rcases evalList_2_inv hcvs with ⟨ct, cm, rfl, hct, hcm⟩
  cases eval_var_eq hcm rfl
  rcases eval_global_inv hct with ⟨ivs, id, hivs, hilook, _, hibody⟩
  rw [lookup_tree_insert] at hilook; injection hilook with hid; subst hid
  rcases evalList_3_inv hivs with ⟨i1, i2, i3, rfl, hi1, hi2, hi3⟩
  cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl; cases eval_var_eq hi3 rfl
  have hnotIn : ¬ t.hasKey name := (MTree.lookup_none_iff_not_hasKey havl.toBST).mp hfresh
  rcases tree_insert_sound t name c havl hnotIn hibody with
    ⟨t', ht'eq, ht'avl, _, ht'look, _, _⟩
  subst ht'eq
  injection henv' with henv''; subst henv''
  refine ⟨t', rfl, ht'avl, ?_, ?_⟩
  · have h := ht'look name; simp only [↓reduceIte] at h; exact h
  · intro other hne; have h := ht'look other; simp only [hne, ↓reduceIte] at h; exact h

/-- **O-ENV-1 (Theorem 2.5 & Corollary 2.6(3)):** lookup-after-add returns `(Some c)`
    for the inserted name and the prior result for every other name (non-interference). -/
theorem O_ENV_1_env_insert_lookup (t : MTree) (m c env' : Val) (name : MName)
    (havl : t.AVL) (hfresh : t.lookup name = none)
    (hins : Eval prog [("env", encodeEnv t m), ("name", encodeName name), ("c", c)]
      fn_env_insert.body (Result.val env')) :
    (∀ r, Eval prog [("env", env'), ("name", encodeName name)]
        fn_env_lookup.body (Result.val r) → r = Val.con "Some" [c]) ∧
    (∀ other r, other ≠ name →
      Eval prog [("env", env'), ("name", encodeName other)]
        fn_env_lookup.body (Result.val r) → r = encodeOption (t.lookup other)) := by
  rcases O_ENV_1_env_insert_sound t m c env' name havl hfresh hins with
    ⟨t', rfl, _, hl_same, hl_other⟩
  constructor
  · intro r hl
    unfold fn_env_lookup at hl; dsimp only at hl
    rcases eval_matchE_inv hl with ⟨ve, hve, hme⟩
    cases eval_var_eq hve rfl
    have hb := matchClause_con_hit rfl hme
    rcases eval_global_inv hb with ⟨tvs, td, htvs, htlook, _, htbody⟩
    rw [lookup_tree_lookup] at htlook; injection htlook with htd; subst htd
    rcases evalList_2_inv htvs with ⟨t1, t2, rfl, ht1, ht2⟩
    cases eval_var_eq ht1 rfl; cases eval_var_eq ht2 rfl
    have hres := tree_lookup_sound t' name htbody
    rw [hl_same] at hres; exact hres
  · intro other r hne hl
    unfold fn_env_lookup at hl; dsimp only at hl
    rcases eval_matchE_inv hl with ⟨ve, hve, hme⟩
    cases eval_var_eq hve rfl
    have hb := matchClause_con_hit rfl hme
    rcases eval_global_inv hb with ⟨tvs, td, htvs, htlook, _, htbody⟩
    rw [lookup_tree_lookup] at htlook; injection htlook with htd; subst htd
    rcases evalList_2_inv htvs with ⟨t1, t2, rfl, ht1, ht2⟩
    cases eval_var_eq ht1 rfl; cases eval_var_eq ht2 rfl
    have hres := tree_lookup_sound t' other htbody
    rw [hl_other other hne] at hres; exact hres

/-- **O-ENV-1 (Theorem 2.4, ENV-2):** inserting an existing key into a BST environment
    never produces a value (fail-closed abort; constants are never replaced). -/
theorem O_ENV_1_env_insert_dup_aborts (t : MTree) (m c v : Val) (name : MName)
    (hbst : t.BST) (hexists : t.lookup name = some v) :
    ¬ ∃ env', Eval prog [("env", encodeEnv t m), ("name", encodeName name), ("c", c)]
      fn_env_insert.body (Result.val env') := by
  rintro ⟨env', hins⟩
  unfold fn_env_insert at hins; dsimp only at hins
  rcases eval_matchE_inv hins with ⟨ve, hve, hme⟩
  cases eval_var_eq hve rfl
  have hb := matchClause_con_hit rfl hme
  rcases eval_con_inv hb with ⟨cvs, hcvs, _⟩
  rcases evalList_2_inv hcvs with ⟨ct, _, rfl, hct, _⟩
  rcases eval_global_inv hct with ⟨ivs, id, hivs, hilook, _, hibody⟩
  rw [lookup_tree_insert] at hilook; injection hilook with hid; subst hid
  rcases evalList_3_inv hivs with ⟨i1, i2, i3, rfl, hi1, hi2, hi3⟩
  cases eval_var_eq hi1 rfl; cases eval_var_eq hi2 rfl; cases eval_var_eq hi3 rfl
  have hIn : t.hasKey name := (MTree.lookup_isSome_iff_hasKey hbst).mp ⟨v, hexists⟩
  exact tree_insert_dup_no_val t name c hbst hIn ⟨ct, hibody⟩

end Lean4Lisp.Proofs.O_ENV_1
