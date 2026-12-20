/-
  O_INT_1.lean -- Mechanised proof of O-INT-1 (CEK Interpreter Soundness).

  Proves that the explicit-stack CEK machine corresponding to `kc/ref-rs`
  (and `kc/ref/interp.c` / `kc/ref/interp.py` / `kc/ref/interp.lisp`) is sound
  with respect to the big-step operational semantics `KC.Eval` in `KCBase.lean`:
  whenever `runCEK prog n (CEKState.eval e env []) = some (Result.val v)`,
  the big-step judgment `KC.Eval prog env e (Result.val v)` holds.
-/
import KCBase

namespace Lean4Lisp.Proofs.O_INT_1

open KC

/-- Head kind for an `Args` evaluation frame (matches `kc/ref-rs/src/main.rs`). -/
inductive ArgsHead where
  | con    (tag : String)
  | prim   (op : String)
  | global (name : String)
  | call
  | abort
  deriving Repr

/-- Explicit continuation frame (matches `Frame` in `kc/ref-rs/src/main.rs`). -/
inductive Frame where
  | args   (head : ArgsHead) (doneRev : List Val) (todo : List Expr) (env : Env)
  | letF   (x : String) (body : Expr) (env : Env)
  | matchF (clauses : List Clause) (env : Env)
  deriving Repr

/-- Explicit CEK machine state (matches `Mode` + `frames` in `kc/ref-rs/src/main.rs`). -/
inductive CEKState where
  | eval (e : Expr) (env : Env) (k : List Frame)
  | next (k : List Frame)
  | ret  (v : Val) (k : List Frame)
  | done (r : Result)
  deriving Repr

/-- Helper: apply the first matching clause in `clauses` to `v`. -/
def dispatchMatch (v : Val) (env : Env) : List Clause → Option (Expr × Env)
  | [] => none
  | Clause.default body :: _ => some (body, env)
  | Clause.con tag vars body :: rest =>
      match v with
      | Val.con vtag vargs =>
          if vtag == tag && vars.length == vargs.length then
            some (body, List.zip vars vargs ++ env)
          else dispatchMatch v env rest
      | _ => dispatchMatch v env rest

/-- Single transition step of the explicit-stack CEK machine. -/
def stepCEK (prog : Prog) : CEKState → Option CEKState
  | CEKState.done _ => none
  | CEKState.eval e env k =>
      match e with
      | Expr.int n => some (CEKState.ret (Val.int n) k)
      | Expr.var x =>
          match lookupEnv env x with
          | some v => some (CEKState.ret v k)
          | none => none
      | Expr.lam params body =>
          some (CEKState.ret (Val.closure params body env) k)
      | Expr.letE x e1 e2 =>
          some (CEKState.eval e1 env (Frame.letF x e2 env :: k))
      | Expr.matchE scrut clauses =>
          some (CEKState.eval scrut env (Frame.matchF clauses env :: k))
      | Expr.con tag args =>
          some (CEKState.next (Frame.args (ArgsHead.con tag) [] args env :: k))
      | Expr.prim op args =>
          some (CEKState.next (Frame.args (ArgsHead.prim op) [] args env :: k))
      | Expr.global g args =>
          some (CEKState.next (Frame.args (ArgsHead.global g) [] args env :: k))
      | Expr.call fn args =>
          some (CEKState.next (Frame.args ArgsHead.call [] (fn :: args) env :: k))
      | Expr.abort te pe =>
          some (CEKState.next (Frame.args ArgsHead.abort [] [te, pe] env :: k))
  | CEKState.next (Frame.args head doneRev (e :: rest) env :: k) =>
      some (CEKState.eval e env (Frame.args head doneRev rest env :: k))
  | CEKState.next (Frame.args head doneRev [] _ :: k) =>
      let vs := doneRev.reverse
      match head with
      | ArgsHead.con tag =>
          some (CEKState.ret (Val.con tag vs) k)
      | ArgsHead.prim op =>
          match evalPrim op vs with
          | Result.val v => some (CEKState.ret v k)
          | Result.abort t p => some (CEKState.done (Result.abort t p))
      | ArgsHead.global g =>
          match lookupProg prog g with
          | some d =>
              if d.params.length == vs.length then
                some (CEKState.eval d.body (List.zip d.params vs) k)
              else none
          | none => none
      | ArgsHead.call =>
          match vs with
          | Val.closure params body cenv :: argVals =>
              if params.length == argVals.length then
                some (CEKState.eval body (List.zip params argVals ++ cenv) k)
              else none
          | _ => none
      | ArgsHead.abort =>
          match vs with
          | [tv, pv] => some (CEKState.done (Result.abort tv pv))
          | _ => none
  | CEKState.next _ => none
  | CEKState.ret v [] =>
      some (CEKState.done (Result.val v))
  | CEKState.ret v (Frame.args head doneRev todo env :: k) =>
      some (CEKState.next (Frame.args head (v :: doneRev) todo env :: k))
  | CEKState.ret v (Frame.letF x body env :: k) =>
      some (CEKState.eval body ((x, v) :: env) k)
  | CEKState.ret v (Frame.matchF clauses env :: k) =>
      match dispatchMatch v env clauses with
      | some (body, env') => some (CEKState.eval body env' k)
      | none => none

/-- Fuel-bounded multi-step execution of the CEK machine. -/
def runCEK (prog : Prog) : Nat → CEKState → Option Result
  | 0, CEKState.done r => some r
  | 0, _ => none
  | _ + 1, CEKState.done r => some r
  | n + 1, s =>
      match stepCEK prog s with
      | some s' => runCEK prog n s'
      | none => none

-- =========================================================================
-- Soundness invariant connecting CEK frames to big-step `KC.Eval`
-- =========================================================================

/-- Big-step evaluation of a completed `ArgsHead` applied to evaluated arguments `vs`. -/
def HeadEval (prog : Prog) (head : ArgsHead) (vs : List Val) (r : Result) : Prop :=
  match head with
  | ArgsHead.con tag => r = Result.val (Val.con tag vs)
  | ArgsHead.prim op => evalPrim op vs = r
  | ArgsHead.global g =>
      ∃ d, lookupProg prog g = some d ∧ d.params.length = vs.length ∧
           Eval prog (List.zip d.params vs) d.body r
  | ArgsHead.call =>
      ∃ params body cenv argVals,
        vs = Val.closure params body cenv :: argVals ∧
        params.length = argVals.length ∧
        Eval prog (List.zip params argVals ++ cenv) body r
  | ArgsHead.abort =>
      ∃ tv pv, vs = [tv, pv] ∧ r = Result.abort tv pv

/-- Continuation soundness for value termination: feeding value `v` into stack `k`
    justifies the final value `vFinal`. -/
inductive KontSound (prog : Prog) (vFinal : Val) : List Frame → Val → Prop where
  | nilVal (v : Val) :
      v = vFinal →
      KontSound prog vFinal [] v
  | letVal (x : String) (body : Expr) (env : Env) (k : List Frame) (v vBody : Val) :
      Eval prog ((x, v) :: env) body (Result.val vBody) →
      KontSound prog vFinal k vBody →
      KontSound prog vFinal (Frame.letF x body env :: k) v
  | matchVal (clauses : List Clause) (env : Env) (k : List Frame) (v vM : Val) :
      MatchClause prog env v clauses (Result.val vM) →
      KontSound prog vFinal k vM →
      KontSound prog vFinal (Frame.matchF clauses env :: k) v
  | argsVal (head : ArgsHead) (doneRev : List Val) (todo : List Expr) (env : Env)
      (k : List Frame) (v : Val) (vsRest : List Val) (vHead : Val) :
      EvalList prog env todo vsRest →
      HeadEval prog head (doneRev.reverse ++ v :: vsRest) (Result.val vHead) →
      KontSound prog vFinal k vHead →
      KontSound prog vFinal (Frame.args head doneRev todo env :: k) v

/-- State soundness invariant for `CEKState` targeting final value `Result.val vFinal`. -/
def StateSound (prog : Prog) (vFinal : Val) : CEKState → Prop
  | CEKState.done r => r = Result.val vFinal
  | CEKState.ret v k => KontSound prog vFinal k v
  | CEKState.eval e env k =>
      ∃ v, Eval prog env e (Result.val v) ∧ KontSound prog vFinal k v
  | CEKState.next (Frame.args head doneRev todo env :: k) =>
      ∃ vsRest vHead,
        EvalList prog env todo vsRest ∧
        HeadEval prog head (doneRev.reverse ++ vsRest) (Result.val vHead) ∧
        KontSound prog vFinal k vHead
  | CEKState.next _ => False

/-- Helper: `dispatchMatch` finding `(body, env')` + `Eval body` yields `MatchClause`. -/
theorem dispatchMatch_sound {prog : Prog} {v : Val} {env env' : Env} {clauses : List Clause}
    {body : Expr} {r : Result}
    (hd : dispatchMatch v env clauses = some (body, env'))
    (he : Eval prog env' body r) :
    MatchClause prog env v clauses r := by
  induction clauses with
  | nil => simp [dispatchMatch] at hd
  | cons cl rest ih =>
      cases cl with
      | default b =>
          simp [dispatchMatch] at hd
          rcases hd with ⟨rfl, rfl⟩
          exact MatchClause.default env v b rest r he
      | con tag vars b =>
          cases v with
          | int n =>
              simp [dispatchMatch] at hd
              exact MatchClause.conMiss env (Val.int n) tag vars b rest r
                (fun _ h => by cases h) (ih hd)
          | closure ps bd ce =>
              simp [dispatchMatch] at hd
              exact MatchClause.conMiss env (Val.closure ps bd ce) tag vars b rest r
                (fun _ h => by cases h) (ih hd)
          | con vtag vargs =>
              simp only [dispatchMatch] at hd
              by_cases hcond : (vtag == tag && vars.length == vargs.length) = true
              · simp [hcond] at hd
                rcases hd with ⟨rfl, rfl⟩
                have htag : vtag = tag := by
                  simp [Bool.and_eq_true] at hcond
                  exact hcond.1
                have hlen : vars.length = vargs.length := by
                  simp [Bool.and_eq_true] at hcond
                  exact hcond.2
                exact MatchClause.conHit env (Val.con vtag vargs) tag vars b rest vargs r
                  (by rw [htag]) hlen he
              · simp [hcond] at hd
                refine MatchClause.conMiss env (Val.con vtag vargs) tag vars b rest r ?_ (ih hd)
                intro vargs' heq hlen
                injection heq with ht ha
                subst ht; subst ha
                simp [hlen] at hcond

/-- Helper: `EvalList` + `HeadEval` constructs the big-step `Eval` for `con/prim/global/call/abort`. -/
theorem headEval_to_eval_con {prog : Prog} {env : Env} {tag : String} {args : List Expr}
    {vs : List Val} {r : Result}
    (hl : EvalList prog env args vs) (hh : HeadEval prog (ArgsHead.con tag) vs r) :
    Eval prog env (Expr.con tag args) r := by
  simp only [HeadEval] at hh
  rw [hh]
  exact Eval.con env tag args vs hl

theorem headEval_to_eval_prim {prog : Prog} {env : Env} {op : String} {args : List Expr}
    {vs : List Val} {r : Result}
    (hl : EvalList prog env args vs) (hh : HeadEval prog (ArgsHead.prim op) vs r) :
    Eval prog env (Expr.prim op args) r :=
  Eval.prim env op args vs r hl hh

theorem headEval_to_eval_global {prog : Prog} {env : Env} {g : String} {args : List Expr}
    {vs : List Val} {r : Result}
    (hl : EvalList prog env args vs) (hh : HeadEval prog (ArgsHead.global g) vs r) :
    Eval prog env (Expr.global g args) r := by
  rcases hh with ⟨d, hlu, hlen, hbody⟩
  exact Eval.global env g args vs d r hl hlu hlen hbody

theorem headEval_to_eval_call {prog : Prog} {env : Env} {fn : Expr} {args : List Expr}
    {vs : List Val} {r : Result}
    (hl : EvalList prog env (fn :: args) vs) (hh : HeadEval prog ArgsHead.call vs r) :
    Eval prog env (Expr.call fn args) r := by
  rcases hh with ⟨params, body, cenv, argVals, hvs, hlen, hbody⟩
  rw [hvs] at hl
  cases hl with
  | cons _ _ _ _ _ hfn hargs =>
      exact Eval.call env fn args params body cenv argVals r hfn hargs hlen hbody

theorem headEval_to_eval_abort {prog : Prog} {env : Env} {te pe : Expr}
    {vs : List Val} {r : Result}
    (hl : EvalList prog env [te, pe] vs) (hh : HeadEval prog ArgsHead.abort vs r) :
    Eval prog env (Expr.abort te pe) r := by
  rcases hh with ⟨tv, pv, hvs, hr⟩
  rw [hvs] at hl
  cases hl with
  | cons _ _ _ _ _ hte hrest =>
      cases hrest with
      | cons _ _ _ _ _ hpe _ =>
          rw [hr]
          exact Eval.abort env te pe tv pv hte hpe

/-- Backward step preservation: one CEK step preserves `StateSound`. -/
theorem stepCEK_sound {prog : Prog} {vFinal : Val} {s s' : CEKState}
    (hstep : stepCEK prog s = some s') (hs' : StateSound prog vFinal s') :
    StateSound prog vFinal s := by
  cases s with
  | done r => simp [stepCEK] at hstep
  | eval e env k =>
      cases e with
      | int n =>
          simp [stepCEK] at hstep; subst hstep
          exact ⟨Val.int n, Eval.int env n, hs'⟩
      | var x =>
          simp only [stepCEK] at hstep
          cases hlu : lookupEnv env x with
          | none => simp [hlu] at hstep
          | some v =>
              simp [hlu] at hstep; subst hstep
              exact ⟨v, Eval.var env x v hlu, hs'⟩
      | lam params body =>
          simp [stepCEK] at hstep; subst hstep
          exact ⟨Val.closure params body env, Eval.lam env params body, hs'⟩
      | letE x e1 e2 =>
          simp [stepCEK] at hstep; subst hstep
          rcases hs' with ⟨v1, he1, hk1⟩
          cases hk1 with
          | letVal _ _ _ _ _ vBody he2 hk2 =>
              exact ⟨vBody, Eval.letE env x e1 e2 v1 (Result.val vBody) he1 he2, hk2⟩
      | matchE scrut clauses =>
          simp [stepCEK] at hstep; subst hstep
          rcases hs' with ⟨v1, he1, hk1⟩
          cases hk1 with
          | matchVal _ _ _ _ vM hm hk2 =>
              exact ⟨vM, Eval.matchE env scrut clauses v1 (Result.val vM) he1 hm, hk2⟩
      | con tag args =>
          simp [stepCEK] at hstep; subst hstep
          rcases hs' with ⟨vs, vH, hl, hh, hk⟩
          simp at hh
          exact ⟨vH, headEval_to_eval_con hl hh, hk⟩
      | prim op args =>
          simp [stepCEK] at hstep; subst hstep
          rcases hs' with ⟨vs, vH, hl, hh, hk⟩
          simp at hh
          exact ⟨vH, headEval_to_eval_prim hl hh, hk⟩
      | global g args =>
          simp [stepCEK] at hstep; subst hstep
          rcases hs' with ⟨vs, vH, hl, hh, hk⟩
          simp at hh
          exact ⟨vH, headEval_to_eval_global hl hh, hk⟩
      | call fn args =>
          simp [stepCEK] at hstep; subst hstep
          rcases hs' with ⟨vs, vH, hl, hh, hk⟩
          simp at hh
          exact ⟨vH, headEval_to_eval_call hl hh, hk⟩
      | abort te pe =>
          simp [stepCEK] at hstep; subst hstep
          rcases hs' with ⟨vs, vH, hl, hh, hk⟩
          simp at hh
          exact ⟨vH, headEval_to_eval_abort hl hh, hk⟩
  | next k =>
      cases k with
      | nil => simp [stepCEK] at hstep
      | cons f rest =>
          cases f with
          | letF _ _ _ => simp [stepCEK] at hstep
          | matchF _ _ => simp [stepCEK] at hstep
          | args head doneRev todo env =>
              cases todo with
              | cons e more =>
                  simp [stepCEK] at hstep; subst hstep
                  rcases hs' with ⟨v1, he1, hk1⟩
                  cases hk1 with
                  | argsVal _ _ _ _ _ _ vsRest vH hl hh hk =>
                      exact ⟨v1 :: vsRest, vH, EvalList.cons env e more v1 vsRest he1 hl, hh, hk⟩
              | nil =>
                  simp only [stepCEK] at hstep
                  cases head with
                  | con tag =>
                      simp at hstep; subst hstep
                      exact ⟨[], Val.con tag doneRev.reverse, EvalList.nil env,
                             by simp [HeadEval], hs'⟩
                  | prim op =>
                      cases hp : evalPrim op doneRev.reverse with
                      | val v =>
                          simp [hp] at hstep; subst hstep
                          exact ⟨[], v, EvalList.nil env, by simp [HeadEval, hp], hs'⟩
                      | abort t p =>
                          simp [hp] at hstep; subst hstep
                          simp [StateSound] at hs'
                  | global g =>
                      cases hlu : lookupProg prog g with
                      | none => simp [hlu] at hstep
                      | some d =>
                          simp [hlu] at hstep
                          rcases hstep with ⟨hle, rfl⟩
                          rcases hs' with ⟨vB, hB, hkB⟩
                          exact ⟨[], vB, EvalList.nil env,
                                 by simp only [HeadEval, List.append_nil]; exact ⟨d, hlu, by simpa using hle, hB⟩, hkB⟩
                  | call =>
                      cases hrev : doneRev.reverse with
                      | nil => simp [hrev] at hstep
                      | cons fv argVals =>
                          cases fv with
                          | int _ => simp [hrev] at hstep
                          | con _ _ => simp [hrev] at hstep
                          | closure params body cenv =>
                              simp [hrev] at hstep
                              rcases hstep with ⟨hle, rfl⟩
                              rcases hs' with ⟨vB, hB, hkB⟩
                              exact ⟨[], vB, EvalList.nil env,
                                     by simp only [HeadEval, List.append_nil]; exact ⟨params, body, cenv, argVals, hrev, hle, hB⟩, hkB⟩
                  | abort =>
                      cases hrev : doneRev.reverse with
                      | nil => simp [hrev] at hstep
                      | cons tv r1 =>
                          cases r1 with
                          | nil => simp [hrev] at hstep
                          | cons pv r2 =>
                              cases r2 with
                              | cons _ _ => simp [hrev] at hstep
                              | nil =>
                                  simp [hrev] at hstep; subst hstep
                                  simp [StateSound] at hs'
  | ret v k =>
      cases k with
      | nil =>
          simp [stepCEK] at hstep; subst hstep
          simp only [StateSound] at hs'
          injection hs' with hv
          exact KontSound.nilVal v hv
      | cons f rest =>
          cases f with
          | args head doneRev todo env =>
              simp [stepCEK] at hstep; subst hstep
              rcases hs' with ⟨vsRest, vH, hl, hh, hk⟩
              simp [List.reverse_cons, List.append_assoc] at hh
              exact KontSound.argsVal head doneRev todo env rest v vsRest vH hl hh hk
          | letF x body env =>
              simp [stepCEK] at hstep; subst hstep
              rcases hs' with ⟨vB, hB, hkB⟩
              exact KontSound.letVal x body env rest v vB hB hkB
          | matchF clauses env =>
              simp only [stepCEK] at hstep
              cases hd : dispatchMatch v env clauses with
              | none => simp [hd] at hstep
              | some pair =>
                  rcases pair with ⟨body, env'⟩
                  simp [hd] at hstep; subst hstep
                  rcases hs' with ⟨vB, hB, hkB⟩
                  exact KontSound.matchVal clauses env rest v vB (dispatchMatch_sound hd hB) hkB

/-- Multi-step CEK soundness: if `runCEK` terminates with `Result.val vFinal`,
    the initial state satisfies `StateSound`. -/
theorem runCEK_sound {prog : Prog} {n : Nat} {s : CEKState} {vFinal : Val}
    (hrun : runCEK prog n s = some (Result.val vFinal)) :
    StateSound prog vFinal s := by
  induction n generalizing s with
  | zero =>
      cases s with
      | done r =>
          simp [runCEK] at hrun
          exact hrun
      | eval _ _ _ => simp [runCEK] at hrun
      | next _ => simp [runCEK] at hrun
      | ret _ _ => simp [runCEK] at hrun
  | succ k ih =>
      cases s with
      | done r =>
          simp [runCEK] at hrun
          exact hrun
      | eval e env fr =>
          simp only [runCEK] at hrun
          cases hst : stepCEK prog (CEKState.eval e env fr) with
          | none => simp [hst] at hrun
          | some s' =>
              simp [hst] at hrun
              exact stepCEK_sound hst (ih hrun)
      | next fr =>
          simp only [runCEK] at hrun
          cases hst : stepCEK prog (CEKState.next fr) with
          | none => simp [hst] at hrun
          | some s' =>
              simp [hst] at hrun
              exact stepCEK_sound hst (ih hrun)
      | ret v fr =>
          simp only [runCEK] at hrun
          cases hst : stepCEK prog (CEKState.ret v fr) with
          | none => simp [hst] at hrun
          | some s' =>
              simp [hst] at hrun
              exact stepCEK_sound hst (ih hrun)

/-- **O-INT-1 (CEK Interpreter Soundness):**
    Whenever the explicit-stack CEK machine terminates with `Result.val v`
    starting from `(e, env, [])`, the big-step semantics `KC.Eval prog env e (Result.val v)` holds. -/
theorem O_INT_1_cek_sound {prog : Prog} {n : Nat} {env : Env} {e : Expr} {v : Val}
    (hrun : runCEK prog n (CEKState.eval e env []) = some (Result.val v)) :
    Eval prog env e (Result.val v) := by
  have hs := runCEK_sound hrun
  rcases hs with ⟨v', he, hk⟩
  cases hk with
  | nilVal _ hveq =>
      subst hveq
      exact he

end Lean4Lisp.Proofs.O_INT_1
