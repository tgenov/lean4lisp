-- meta/proofs/O_SUB_3.lean -- Mechanised Lean 4 proof of obligation O-SUB-3
-- directly over the auto-exported KC AST of kernel/expr.kc and kernel/subst.kc.
--
-- Obligations proved (sorry-free, checked against Lean4Lisp.Kernel.prog):
--   1. O_SUB_3_short_circuit:
--        bvars-below? e off ⇓ True  →  instantiate-at e v off ⇓ e
--   2. O_SUB_3_instantiate_closed:
--        bvars-below? body 0 ⇓ True →  instantiate body v ⇓ body
--   3. O_SUB_3_node_identity:
--        For every well-formed Expr value e and integer off,
--        bvars-below? e off ⇓ True  →  instantiate-at-node e v off ⇓ e
--        (proved by structural induction on e, matching doc/proofs/O-SUB.md).

import KCSlice

namespace Lean4Lisp.Proofs.O_SUB_3

open KC Lean4Lisp.Kernel Lean4Lisp.Kernel.Slice

/-! ### 1. Program lookup lemmas (by reflection on the exported `prog`) -/

theorem lookup_bvars_below :
    lookupProg prog "bvars-below?" = some fn_bvars_below_p := by
  rfl

theorem lookup_instantiate_at :
    lookupProg prog "instantiate-at" = some fn_instantiate_at := by
  rfl

theorem lookup_instantiate_at_node :
    lookupProg prog "instantiate-at-node" = some fn_instantiate_at_node := by
  rfl

theorem lookup_instantiate :
    lookupProg prog "instantiate" = some fn_instantiate := by
  rfl

/-! ### 2. Direct short-circuit soundness of `instantiate-at` and `instantiate` -/

/-- Convenience abbreviation: global call `g args ⇓ r` in `Lean4Lisp.Kernel.prog`. -/
def CallEval (g : String) (args : List Val) (r : Result) : Prop :=
  ∃ d, lookupProg prog g = some d ∧ d.params.length = args.length ∧
       Eval prog (List.zip d.params args) d.body r

/-- O-SUB-3 (short-circuit): if `bvars-below? e off ⇓ True`, then
    `instantiate-at e v off ⇓ e` directly on `fn_instantiate_at`. -/
theorem O_SUB_3_short_circuit (e v off : Val)
    (hb : Eval prog [("e", e), ("off", off)] fn_bvars_below_p.body
            (Result.val (Val.con "True" []))) :
    Eval prog [("e", e), ("v", v), ("off", off)] fn_instantiate_at.body (Result.val e) := by
  unfold fn_instantiate_at
  dsimp only
  apply Eval.matchE (v := Val.con "True" [])
  · apply Eval.global (vs := [e, off]) (d := fn_bvars_below_p)
    · apply EvalList.cons
      · exact Eval.var _ _ _ rfl
      · apply EvalList.cons
        · exact Eval.var _ _ _ rfl
        · exact EvalList.nil _
    · exact lookup_bvars_below
    · rfl
    · exact hb
  · apply MatchClause.conHit (vargs := [])
    · rfl
    · rfl
    · exact Eval.var _ _ _ rfl

/-- Corollary for `instantiate` (`kernel/subst.kc`): substituting any value `v`
    into a closed expression `body` (`bvars-below? body 0 ⇓ True`) yields `body`. -/
theorem O_SUB_3_instantiate_closed (body v : Val)
    (hb : Eval prog [("e", body), ("off", Val.int 0)] fn_bvars_below_p.body
            (Result.val (Val.con "True" []))) :
    Eval prog [("body", body), ("v", v)] fn_instantiate.body (Result.val body) := by
  unfold fn_instantiate
  dsimp only
  apply Eval.global (vs := [body, v, Val.int 0]) (d := fn_instantiate_at)
  · apply EvalList.cons
    · exact Eval.var _ _ _ rfl
    · apply EvalList.cons
      · exact Eval.var _ _ _ rfl
      · apply EvalList.cons
        · exact Eval.int _ 0
        · exact EvalList.nil _
  · exact lookup_instantiate_at
  · rfl
  · exact O_SUB_3_short_circuit body v (Val.int 0) hb

/-! ### 3. Well-formed Expr encoding & inversion lemmas for `bvars-below?` -/

/-- Well-formed KC encoding of `Expr` values (`kernel/expr.kc`). -/
inductive IsExpr : Val → Prop where
  | bvar (i : Int) : IsExpr (Val.con "BVar" [Val.int i])
  | fvar (k : Val) : IsExpr (Val.con "FVar" [k])
  | sort (l : Val) : IsExpr (Val.con "Sort" [l])
  | const (c ls : Val) : IsExpr (Val.con "Const" [c, ls])
  | app (f a : Val) : IsExpr f → IsExpr a → IsExpr (Val.con "App" [f, a])
  | lam (d b : Val) : IsExpr d → IsExpr b → IsExpr (Val.con "Lam" [d, b])
  | pi (d b : Val) : IsExpr d → IsExpr b → IsExpr (Val.con "Pi" [d, b])
  | letE (t x b : Val) : IsExpr t → IsExpr x → IsExpr b → IsExpr (Val.con "Let" [t, x, b])
  | natLit (n : Val) : IsExpr (Val.con "NatLit" [n])
  | strLit (cs : Val) : IsExpr (Val.con "StrLit" [cs])
  | proj (s i x : Val) : IsExpr x → IsExpr (Val.con "Proj" [s, i, x])

/-- Helper: inverting `Eval prog env (Expr.var x) (Result.val v)` when `lookupEnv env x = some w`. -/
private theorem eval_var_eq {env : Env} {x : String} {v w : Val}
    (h : Eval prog env (Expr.var x) (Result.val v))
    (hl : lookupEnv env x = some w) : v = w := by
  cases h with
  | var _ _ _ h' =>
    rw [hl] at h'
    exact Option.some.inj h'.symm

/-- Helper: inverting `Eval prog env (Expr.int n) (Result.val v)`. -/
private theorem eval_int_eq {env : Env} {n : Int} {v : Val}
    (h : Eval prog env (Expr.int n) (Result.val v)) : v = Val.int n := by
  cases h; rfl

/-- Helper: inverting `Eval prog env (Expr.prim "+" [Expr.var "off", Expr.int 1])`. -/
private theorem eval_off_plus_one {env : Env} {off : Int} {v : Val}
    (hl : lookupEnv env "off" = some (Val.int off))
    (h : Eval prog env (Expr.prim "+" [Expr.var "off", Expr.int 1]) (Result.val v)) :
    v = Val.int (off + 1) := by
  cases h with
  | prim _ _ _ vs _ hlist hprim =>
    cases hlist with
    | cons _ _ _ v1 _ h1 hrest =>
      cases hrest with
      | cons _ _ _ v2 _ h2 hnil =>
        cases hnil
        have hv1 := eval_var_eq h1 hl
        have hv2 := eval_int_eq h2
        subst hv1; subst hv2
        simp [evalPrim] at hprim
        exact hprim.symm

/-- Helper: evaluating `(off + 1)` under any env mapping `"off"` to `Val.int off`. -/
private theorem mk_eval_off_plus_one {env : Env} {off : Int}
    (hl : lookupEnv env "off" = some (Val.int off)) :
    Eval prog env (Expr.prim "+" [Expr.var "off", Expr.int 1]) (Result.val (Val.int (off + 1))) := by
  apply Eval.prim (vs := [Val.int off, Val.int 1])
  · apply EvalList.cons
    · exact Eval.var _ _ _ hl
    · apply EvalList.cons
      · exact Eval.int _ 1
      · exact EvalList.nil _
  · rfl

/-- Helper: inverting `and`-desugared `(match a ((True) b) ((False) (False))) ⇓ True`. -/
private theorem invert_and_true {env : Env} {ea eb : Expr}
    (h : Eval prog env
      (Expr.matchE ea
        [Clause.con "True" [] eb,
         Clause.con "False" [] (Expr.con "False" [])])
      (Result.val (Val.con "True" []))) :
    Eval prog env ea (Result.val (Val.con "True" [])) ∧
    Eval prog env eb (Result.val (Val.con "True" [])) := by
  cases h with
  | matchE _ _ _ v _ ha hcl =>
    cases hcl with
    | conHit _ _ _ _ _ _ vargs _ hv _ hb =>
      cases vargs with
      | nil => exact ⟨hv ▸ ha, hb⟩
      | cons _ _ => contradiction
    | conMiss _ _ _ _ _ _ _ _ hcl2 =>
      cases hcl2 with
      | conHit _ _ _ _ _ _ vargs _ _ _ hfalse =>
        generalize hres : Result.val (Val.con "True" []) = r at hfalse
        cases hfalse
        simp at hres
      | conMiss _ _ _ _ _ _ _ _ hcl3 =>
        cases hcl3

/-- Helper: inverting a call to `bvars-below?` on two expressions. -/
private theorem invert_bvars_call {env : Env} {e1 e2 : Expr} {v1 v2 : Val}
    (h : Eval prog env (Expr.global "bvars-below?" [e1, e2]) (Result.val (Val.con "True" [])))
    (he1 : ∀ r, Eval prog env e1 (Result.val r) → r = v1)
    (he2 : ∀ r, Eval prog env e2 (Result.val r) → r = v2) :
    Eval prog [("e", v1), ("off", v2)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
  cases h with
  | global _ _ _ vs d _ hlist hlook _ hbody =>
    rw [lookup_bvars_below] at hlook
    cases hlook
    cases hlist with
    | cons _ _ _ r1 _ hr1 hrest =>
      cases hrest with
      | cons _ _ _ r2 _ hr2 hnil =>
        cases hnil
        have h1 := he1 r1 hr1
        have h2 := he2 r2 hr2
        subst h1; subst h2
        exact hbody

/-- Helper: build `Eval prog env (Expr.global "instantiate-at" [ex, Expr.var "v", eoff]) (Result.val x)`
    from `bvars-below? x off ⇓ True`. -/
private theorem mk_eval_instantiate_at {env : Env} {ex eoff : Expr} {x v off : Val}
    (hx : Eval prog env ex (Result.val x))
    (hv : lookupEnv env "v" = some v)
    (hoff : Eval prog env eoff (Result.val off))
    (hb : Eval prog [("e", x), ("off", off)] fn_bvars_below_p.body
            (Result.val (Val.con "True" []))) :
    Eval prog env (Expr.global "instantiate-at" [ex, Expr.var "v", eoff]) (Result.val x) := by
  apply Eval.global (vs := [x, v, off]) (d := fn_instantiate_at)
  · apply EvalList.cons
    · exact hx
    · apply EvalList.cons
      · exact Eval.var _ _ _ hv
      · apply EvalList.cons
        · exact hoff
        · exact EvalList.nil _
  · exact lookup_instantiate_at
  · rfl
  · exact O_SUB_3_short_circuit x v off hb

/-! ### 4. Main theorem: `O-SUB-3` structural identity for `instantiate-at-node` -/

/-- O-SUB-3 (full semantic identity, `doc/proofs/O-SUB.md`):
    For every well-formed `Expr` value `e`, every value `v`, and every integer `off`,
    if `bvars-below? e off ⇓ True` then `instantiate-at-node e v off ⇓ e`. -/
theorem O_SUB_3_node_identity (e : Val) (he : IsExpr e) (v : Val) (off : Int)
    (hb : Eval prog [("e", e), ("off", Val.int off)] fn_bvars_below_p.body
            (Result.val (Val.con "True" []))) :
    Eval prog [("e", e), ("v", v), ("off", Val.int off)] fn_instantiate_at_node.body
      (Result.val e) := by
  cases he with
  | bvar i =>
    -- Invert `bvars-below? (BVar i) off ⇓ True` to obtain `i < off`.
    have hi : i < off := by
      unfold fn_bvars_below_p at hb
      dsimp only at hb
      cases hb with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl
        subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ vargs _ hveq _ hbody =>
          cases hveq
          cases hbody with
          | prim _ _ _ vs _ hlist hprim =>
            cases hlist with
            | cons _ _ _ v1 _ h1 hrest =>
              cases hrest with
              | cons _ _ _ v2 _ h2 hnil =>
                cases hnil
                have h1' := eval_var_eq h1 rfl
                have h2' := eval_var_eq h2 rfl
                subst h1'; subst h2'
                simp [evalPrim, boolVal] at hprim
                exact hprim
        | conMiss _ _ _ _ _ _ _ hmiss _ =>
          exact absurd rfl (hmiss [Val.int i] rfl)
    have hneq : (i == off) = false := by
      simp [beq_eq_false_iff_ne]
      omega
    have hnotgt : ¬(off < i) := by omega
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "BVar" [Val.int i])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conHit (vargs := [Val.int i])
      · rfl
      · rfl
      · -- (= i off) evaluates to False
        apply Eval.matchE (v := Val.con "False" [])
        · apply Eval.prim (vs := [Val.int i, Val.int off])
          · apply EvalList.cons
            · exact Eval.var _ _ _ rfl
            · apply EvalList.cons
              · exact Eval.var _ _ _ rfl
              · exact EvalList.nil _
          · simp [evalPrim, boolVal, hneq]
        · apply MatchClause.conMiss
          · intro _ h; simp at h
          · apply MatchClause.conHit (vargs := [])
            · rfl
            · rfl
            · -- (< off i) evaluates to False
              apply Eval.matchE (v := Val.con "False" [])
              · apply Eval.prim (vs := [Val.int off, Val.int i])
                · apply EvalList.cons
                  · exact Eval.var _ _ _ rfl
                  · apply EvalList.cons
                    · exact Eval.var _ _ _ rfl
                    · exact EvalList.nil _
                · simp [evalPrim, boolVal, hnotgt]
              · apply MatchClause.conMiss
                · intro _ h; simp at h
                · apply MatchClause.conHit (vargs := [])
                  · rfl
                  · rfl
                  · exact Eval.var _ _ _ rfl
  | app f a _ _ =>
    -- Invert `bvars-below? (App f a) off ⇓ True` into sub-obligations for `f` and `a`.
    have ⟨hf, ha⟩ :
        Eval prog [("e", f), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∧
        Eval prog [("e", a), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
      unfold fn_bvars_below_p at hb
      dsimp only at hb
      cases hb with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl; subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
        | conMiss _ _ _ _ _ _ _ _ hcl2 =>
          cases hcl2 with
          | conHit _ _ _ _ _ _ vargs _ hveq _ hbody =>
            cases hveq
            have ⟨h1, h2⟩ := invert_and_true hbody
            exact ⟨invert_bvars_call h1 (fun _ h => eval_var_eq h rfl) (fun _ h => eval_var_eq h rfl),
                   invert_bvars_call h2 (fun _ h => eval_var_eq h rfl) (fun _ h => eval_var_eq h rfl)⟩
          | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [f, a] rfl)
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "App" [f, a])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss
      · intro _ h; simp at h
      · apply MatchClause.conHit (vargs := [f, a])
        · rfl
        · rfl
        · apply Eval.con
          apply EvalList.cons
          · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) hf
          · apply EvalList.cons
            · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) ha
            · exact EvalList.nil _
  | lam d b _ _ =>
    have ⟨hd, hb'⟩ :
        Eval prog [("e", d), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∧
        Eval prog [("e", b), ("off", Val.int (off + 1))] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
      unfold fn_bvars_below_p at hb
      dsimp only at hb
      cases hb with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl; subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
        | conMiss _ _ _ _ _ _ _ _ hcl2 =>
          cases hcl2 with
          | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
          | conMiss _ _ _ _ _ _ _ _ hcl3 =>
            cases hcl3 with
            | conHit _ _ _ _ _ _ vargs _ hveq _ hbody =>
              cases hveq
              have ⟨h1, h2⟩ := invert_and_true hbody
              exact ⟨invert_bvars_call h1 (fun _ h => eval_var_eq h rfl) (fun _ h => eval_var_eq h rfl),
                     invert_bvars_call h2 (fun _ h => eval_var_eq h rfl) (fun _ h => eval_off_plus_one rfl h)⟩
            | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [d, b] rfl)
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "Lam" [d, b])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [d, b])
      · rfl
      · rfl
      · apply Eval.con
        apply EvalList.cons
        · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) hd
        · apply EvalList.cons
          · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (mk_eval_off_plus_one rfl) hb'
          · exact EvalList.nil _
  | pi d b _ _ =>
    have ⟨hd, hb'⟩ :
        Eval prog [("e", d), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∧
        Eval prog [("e", b), ("off", Val.int (off + 1))] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
      unfold fn_bvars_below_p at hb
      dsimp only at hb
      cases hb with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl; subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
        | conMiss _ _ _ _ _ _ _ _ hcl2 =>
          cases hcl2 with
          | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
          | conMiss _ _ _ _ _ _ _ _ hcl3 =>
            cases hcl3 with
            | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
            | conMiss _ _ _ _ _ _ _ _ hcl4 =>
              cases hcl4 with
              | conHit _ _ _ _ _ _ vargs _ hveq _ hbody =>
                cases hveq
                have ⟨h1, h2⟩ := invert_and_true hbody
                exact ⟨invert_bvars_call h1 (fun _ h => eval_var_eq h rfl) (fun _ h => eval_var_eq h rfl),
                       invert_bvars_call h2 (fun _ h => eval_var_eq h rfl) (fun _ h => eval_off_plus_one rfl h)⟩
              | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [d, b] rfl)
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "Pi" [d, b])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [d, b])
      · rfl
      · rfl
      · apply Eval.con
        apply EvalList.cons
        · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) hd
        · apply EvalList.cons
          · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (mk_eval_off_plus_one rfl) hb'
          · exact EvalList.nil _
  | letE t x b _ _ _ =>
    have ⟨ht, hx, hb'⟩ :
        Eval prog [("e", t), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∧
        Eval prog [("e", x), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) ∧
        Eval prog [("e", b), ("off", Val.int (off + 1))] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
      unfold fn_bvars_below_p at hb
      dsimp only at hb
      cases hb with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl; subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
        | conMiss _ _ _ _ _ _ _ _ hcl2 =>
          cases hcl2 with
          | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
          | conMiss _ _ _ _ _ _ _ _ hcl3 =>
            cases hcl3 with
            | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
            | conMiss _ _ _ _ _ _ _ _ hcl4 =>
              cases hcl4 with
              | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
              | conMiss _ _ _ _ _ _ _ _ hcl5 =>
                cases hcl5 with
                | conHit _ _ _ _ _ _ vargs _ hveq _ hbody =>
                  cases hveq
                  have ⟨h1, h23⟩ := invert_and_true hbody
                  have ⟨h2, h3⟩ := invert_and_true h23
                  exact ⟨invert_bvars_call h1 (fun _ h => eval_var_eq h rfl) (fun _ h => eval_var_eq h rfl),
                         invert_bvars_call h2 (fun _ h => eval_var_eq h rfl) (fun _ h => eval_var_eq h rfl),
                         invert_bvars_call h3 (fun _ h => eval_var_eq h rfl) (fun _ h => eval_off_plus_one rfl h)⟩
                | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [t, x, b] rfl)
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "Let" [t, x, b])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [t, x, b])
      · rfl
      · rfl
      · apply Eval.con
        apply EvalList.cons
        · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) ht
        · apply EvalList.cons
          · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) hx
          · apply EvalList.cons
            · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (mk_eval_off_plus_one rfl) hb'
            · exact EvalList.nil _
  | proj s i x _ =>
    have hx :
        Eval prog [("e", x), ("off", Val.int off)] fn_bvars_below_p.body (Result.val (Val.con "True" [])) := by
      unfold fn_bvars_below_p at hb
      dsimp only at hb
      cases hb with
      | matchE _ _ _ sv _ hsv hcl =>
        have hv := eval_var_eq hsv rfl; subst hv
        cases hcl with
        | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
        | conMiss _ _ _ _ _ _ _ _ hcl2 =>
          cases hcl2 with
          | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
          | conMiss _ _ _ _ _ _ _ _ hcl3 =>
            cases hcl3 with
            | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
            | conMiss _ _ _ _ _ _ _ _ hcl4 =>
              cases hcl4 with
              | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
              | conMiss _ _ _ _ _ _ _ _ hcl5 =>
                cases hcl5 with
                | conHit _ _ _ _ _ _ _ _ hveq _ _ => simp at hveq
                | conMiss _ _ _ _ _ _ _ _ hcl6 =>
                  cases hcl6 with
                  | conHit _ _ _ _ _ _ vargs _ hveq _ hbody =>
                    cases hveq
                    exact invert_bvars_call hbody (fun _ h => eval_var_eq h rfl) (fun _ h => eval_var_eq h rfl)
                  | conMiss _ _ _ _ _ _ _ hmiss _ => exact absurd rfl (hmiss [s, i, x] rfl)
    unfold fn_instantiate_at_node
    dsimp only
    apply Eval.matchE (v := Val.con "Proj" [s, i, x])
    · exact Eval.var _ _ _ rfl
    · apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conMiss; · intro _ h; simp at h
      apply MatchClause.conHit (vargs := [s, i, x])
      · rfl
      · rfl
      · apply Eval.con
        apply EvalList.cons
        · exact Eval.var _ _ _ rfl
        · apply EvalList.cons
          · exact Eval.var _ _ _ rfl
          · apply EvalList.cons
            · exact mk_eval_instantiate_at (Eval.var _ _ _ rfl) rfl (Eval.var _ _ _ rfl) hx
            · exact EvalList.nil _
  | fvar k =>
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "FVar" [k]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.default; exact Eval.var _ _ _ rfl
  | sort l =>
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "Sort" [l]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.default; exact Eval.var _ _ _ rfl
  | const c ls =>
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "Const" [c, ls]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.default; exact Eval.var _ _ _ rfl
  | natLit n =>
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "NatLit" [n]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.default; exact Eval.var _ _ _ rfl
  | strLit cs =>
    unfold fn_instantiate_at_node; dsimp only
    apply Eval.matchE (v := Val.con "StrLit" [cs]); · exact Eval.var _ _ _ rfl
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.conMiss; · intro _ h; simp at h
    apply MatchClause.default; exact Eval.var _ _ _ rfl

end Lean4Lisp.Proofs.O_SUB_3
