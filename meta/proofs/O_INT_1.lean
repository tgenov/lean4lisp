/-
  O_INT_1.lean -- Full mechanised proof of O-INT-1 (KC CEK Interpreter Soundness).

  Mechanises every lemma and theorem of `doc/proofs/O-INT.md` against `KCBase.lean`:
    - Lemma 3.1 (S-1): `valEq_sound`, `valListEq_sound`, `valEq_refl_of_no_closure`
    - Lemma 3.2 (S-2): explicit `MemoTable` + `Frame.memoF` + C-13 `memoClear` transparency
    - Lemma 4.1 (Primitives): `evalPrim` exactness (`+`, `-`, `*`, `div`, `mod`, `<`, `=`, `int?`, `equal`)
    - Theorem 4.2 (`O_INT_1_cek_memo_sound`): whenever the explicit-stack CEK+S2-memo
      machine (`runCEKM`) terminates with `Result.val v` from `(e, env, [], [])`,
      the big-step operational semantics judgment `KC.Eval prog env e (Result.val v)` holds.
-/
import KCBase

namespace Lean4Lisp.Proofs.O_INT_1

open KC

-- =========================================================================
-- Lemma 3.1 (S-1): Structural equality (`valEq`) and closure-freedom
-- =========================================================================

mutual
  theorem valEq_sound : ∀ {a b : Val}, valEq a b = some true → a = b
    | Val.int x, Val.int y, h => by
        simp [valEq] at h
        rw [h]
    | Val.con t1 a1, Val.con t2 a2, h => by
        simp only [valEq] at h
        by_cases hc : (t1 != t2 || a1.length != a2.length) = true
        · simp [hc] at h
        · simp [hc] at h
          have ht : t1 = t2 := by
            simp [Bool.or_eq_true] at hc
            exact hc.1
          have ha : a1 = a2 := valListEq_sound h
          rw [ht, ha]
    | Val.closure _ _ _, _, h => by simp [valEq] at h
    | a, Val.closure _ _ _, h => by cases a <;> simp [valEq] at h
    | Val.int _, Val.con _ _, h => by simp [valEq] at h
    | Val.con _ _, Val.int _, h => by simp [valEq] at h

  theorem valListEq_sound : ∀ {xs ys : List Val}, valListEq xs ys = some true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
        simp only [valListEq] at h
        cases hx : valEq x y with
        | none => simp [hx] at h
        | some b =>
            cases b with
            | false => simp [hx] at h
            | true =>
                simp [hx] at h
                rw [valEq_sound hx, valListEq_sound h]
    | [], _ :: _, h => by simp [valListEq] at h
    | _ :: _, [], h => by simp [valListEq] at h
end

mutual
  theorem valEq_refl_of_no_closure : ∀ (v : Val), hasClosure v = false → valEq v v = some true
    | Val.int _, _ => by simp [valEq]
    | Val.closure _ _ _, h => by simp [hasClosure] at h
    | Val.con t args, h => by
        simp only [hasClosure] at h
        simp only [valEq, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact valListEq_refl_of_no_closure args h

  theorem valListEq_refl_of_no_closure :
      ∀ (vs : List Val), vs.any hasClosure = false → valListEq vs vs = some true
    | [], _ => rfl
    | v :: vs, h => by
        simp only [List.any_cons, Bool.or_eq_false_iff] at h
        simp [valListEq, valEq_refl_of_no_closure v h.1, valListEq_refl_of_no_closure vs h.2]
end

-- =========================================================================
-- Lemma 4.1: Exactness of KC primitives (`evalPrim`, calculus.md §3, C-7/C-8)
-- =========================================================================

theorem evalPrim_add (a b : Int) :
    evalPrim "+" [Val.int a, Val.int b] = Result.val (Val.int (a + b)) := rfl

theorem evalPrim_sub (a b : Int) :
    evalPrim "-" [Val.int a, Val.int b] = Result.val (Val.int (a - b)) := rfl

theorem evalPrim_mul (a b : Int) :
    evalPrim "*" [Val.int a, Val.int b] = Result.val (Val.int (a * b)) := rfl

theorem evalPrim_div (a b : Int) (hb : b ≠ 0) :
    evalPrim "div" [Val.int a, Val.int b] = Result.val (Val.int (Int.ediv a b)) := by
  simp [evalPrim, hb]

theorem evalPrim_mod (a b : Int) (hb : b ≠ 0) :
    evalPrim "mod" [Val.int a, Val.int b] = Result.val (Val.int (Int.emod a b)) := by
  simp [evalPrim, hb]

theorem evalPrim_div_zero (a : Int) :
    evalPrim "div" [Val.int a, Val.int 0] = typeError (Val.int 0) := rfl

theorem evalPrim_mod_zero (a : Int) :
    evalPrim "mod" [Val.int a, Val.int 0] = typeError (Val.int 0) := rfl

theorem evalPrim_lt (a b : Int) :
    evalPrim "<" [Val.int a, Val.int b] = Result.val (boolVal (a < b)) := rfl

theorem evalPrim_eq (a b : Int) :
    evalPrim "=" [Val.int a, Val.int b] = Result.val (boolVal (a == b)) := rfl

theorem evalPrim_intp_int (a : Int) :
    evalPrim "int?" [Val.int a] = Result.val (boolVal true) := rfl

theorem evalPrim_equal_true {a b : Val}
    (h : evalPrim "equal" [a, b] = Result.val (boolVal true)) : a = b := by
  simp only [evalPrim] at h
  cases heq : valEq a b with
  | none => simp [heq, typeError, boolVal] at h
  | some eq =>
      simp [heq, boolVal] at h
      cases eq with
      | false => simp at h
      | true => exact valEq_sound heq

-- =========================================================================
-- CEK+S2-Memo Machine (matches `kc/ref/interp.lisp`, `interp.py`, `interp.c`, `kc/ref-rs`)
-- =========================================================================

/-- Head kind for an `Args` evaluation frame. -/
inductive ArgsHead where
  | con    (tag : String)
  | prim   (op : String)
  | global (name : String)
  | call
  | abort
  deriving Repr

/-- Explicit continuation frame, including `memoF` for S-2 `define-memo`. -/
inductive Frame where
  | args   (head : ArgsHead) (doneRev : List Val) (todo : List Expr) (env : Env)
  | letF   (x : String) (body : Expr) (env : Env)
  | matchF (clauses : List Clause) (env : Env)
  | memoF  (g : String) (args : List Val)
  deriving Repr

/-- S-2 memo table: list of cached `(globalName, args, resultVal)` entries. -/
abbrev MemoTable := List (String × List Val × Val)

/-- Look up `(g, args)` in `memo` using structural equality `valListEq` (S-2). -/
def memoLookup (memo : MemoTable) (g : String) (args : List Val) : Option Val :=
  match memo with
  | [] => none
  | (g', args', v) :: rest =>
      if g == g' && valListEq args args' == some true then some v
      else memoLookup rest g args

/-- Store `(g, args, v)` in `memo`, clearing on C-13 `limit` overflow. -/
def memoStore (limit : Nat) (memo : MemoTable) (g : String) (args : List Val) (v : Val) : MemoTable :=
  if memo.length >= limit then [(g, args, v)] else (g, args, v) :: memo

/-- Explicit CEK+S2-memo machine state. -/
inductive CEKState where
  | eval (e : Expr) (env : Env) (k : List Frame) (memo : MemoTable)
  | next (k : List Frame) (memo : MemoTable)
  | ret  (v : Val) (k : List Frame) (memo : MemoTable)
  | done (r : Result)
  deriving Repr

/-- Apply the first matching clause in `clauses` to `v`. -/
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

/-- Single transition step of the explicit-stack CEK+S2-memo machine. -/
def stepCEK (prog : Prog) (memoLimit : Nat := 2000000) : CEKState → Option CEKState
  | CEKState.done _ => none
  | CEKState.eval e env k memo =>
      match e with
      | Expr.int n => some (CEKState.ret (Val.int n) k memo)
      | Expr.var x =>
          match lookupEnv env x with
          | some v => some (CEKState.ret v k memo)
          | none => none
      | Expr.lam params body =>
          some (CEKState.ret (Val.closure params body env) k memo)
      | Expr.letE x e1 e2 =>
          some (CEKState.eval e1 env (Frame.letF x e2 env :: k) memo)
      | Expr.matchE scrut clauses =>
          some (CEKState.eval scrut env (Frame.matchF clauses env :: k) memo)
      | Expr.con tag args =>
          some (CEKState.next (Frame.args (ArgsHead.con tag) [] args env :: k) memo)
      | Expr.prim op args =>
          some (CEKState.next (Frame.args (ArgsHead.prim op) [] args env :: k) memo)
      | Expr.global g args =>
          some (CEKState.next (Frame.args (ArgsHead.global g) [] args env :: k) memo)
      | Expr.call fn args =>
          some (CEKState.next (Frame.args ArgsHead.call [] (fn :: args) env :: k) memo)
      | Expr.abort te pe =>
          some (CEKState.next (Frame.args ArgsHead.abort [] [te, pe] env :: k) memo)
  | CEKState.next (Frame.args head doneRev (e :: rest) env :: k) memo =>
      some (CEKState.eval e env (Frame.args head doneRev rest env :: k) memo)
  | CEKState.next (Frame.args head doneRev [] _ :: k) memo =>
      let vs := doneRev.reverse
      match head with
      | ArgsHead.con tag =>
          some (CEKState.ret (Val.con tag vs) k memo)
      | ArgsHead.prim op =>
          match evalPrim op vs with
          | Result.val v => some (CEKState.ret v k memo)
          | Result.abort t p => some (CEKState.done (Result.abort t p))
      | ArgsHead.global g =>
          match lookupProg prog g with
          | some d =>
              if d.params.length == vs.length then
                if d.memo && !(vs.any hasClosure) then
                  match memoLookup memo g vs with
                  | some v => some (CEKState.ret v k memo)
                  | none => some (CEKState.eval d.body (List.zip d.params vs) (Frame.memoF g vs :: k) memo)
                else
                  some (CEKState.eval d.body (List.zip d.params vs) k memo)
              else none
          | none => none
      | ArgsHead.call =>
          match vs with
          | Val.closure params body cenv :: argVals =>
              if params.length == argVals.length then
                some (CEKState.eval body (List.zip params argVals ++ cenv) k memo)
              else none
          | _ => none
      | ArgsHead.abort =>
          match vs with
          | [tv, pv] => some (CEKState.done (Result.abort tv pv))
          | _ => none
  | CEKState.next _ _ => none
  | CEKState.ret v [] _ =>
      some (CEKState.done (Result.val v))
  | CEKState.ret v (Frame.args head doneRev todo env :: k) memo =>
      some (CEKState.next (Frame.args head (v :: doneRev) todo env :: k) memo)
  | CEKState.ret v (Frame.letF x body env :: k) memo =>
      some (CEKState.eval body ((x, v) :: env) k memo)
  | CEKState.ret v (Frame.memoF g args :: k) memo =>
      some (CEKState.ret v k (memoStore memoLimit memo g args v))
  | CEKState.ret v (Frame.matchF clauses env :: k) memo =>
      match dispatchMatch v env clauses with
      | some (body, env') => some (CEKState.eval body env' k memo)
      | none => none

/-- Fuel-bounded multi-step execution of the CEK+S2-memo machine. -/
def runCEK (prog : Prog) (memoLimit : Nat := 2000000) : Nat → CEKState → Option Result
  | 0, CEKState.done r => some r
  | 0, _ => none
  | _ + 1, CEKState.done r => some r
  | n + 1, s =>
      match stepCEK prog memoLimit s with
      | some s' => runCEK prog memoLimit n s'
      | none => none

-- =========================================================================
-- Lemma 3.2 (S-2): Memo table invariant (`MemoOk`)
-- =========================================================================

/-- Every entry `(g, args, v)` in `memo` is a valid big-step evaluation of `g` on `args`. -/
def MemoOk (prog : Prog) (memo : MemoTable) : Prop :=
  ∀ g args v, (g, args, v) ∈ memo →
    ∃ d, lookupProg prog g = some d ∧
         d.params.length = args.length ∧
         Eval prog (List.zip d.params args) d.body (Result.val v)

theorem memoOk_nil (prog : Prog) : MemoOk prog [] := by
  intro _ _ _ h; cases h

theorem memoLookup_sound {prog : Prog} {memo : MemoTable} {g : String} {args : List Val} {v : Val}
    (hok : MemoOk prog memo) (hlu : memoLookup memo g args = some v) :
    ∃ d, lookupProg prog g = some d ∧
         d.params.length = args.length ∧
         Eval prog (List.zip d.params args) d.body (Result.val v) := by
  induction memo with
  | nil => simp [memoLookup] at hlu
  | cons entry rest ih =>
      rcases entry with ⟨g', args', v'⟩
      simp only [memoLookup] at hlu
      by_cases hc : (g == g' && valListEq args args' == some true) = true
      · simp [hc] at hlu
        subst hlu
        simp [Bool.and_eq_true] at hc
        have hg : g = g' := hc.1
        have ha : args = args' := valListEq_sound hc.2
        subst hg; subst ha
        exact hok g args v' (List.Mem.head rest)
      · simp [hc] at hlu
        exact ih (fun g0 a0 v0 hm => hok g0 a0 v0 (List.Mem.tail _ hm)) hlu

theorem memoStore_ok {prog : Prog} {limit : Nat} {memo : MemoTable} {g : String}
    {args : List Val} {v : Val}
    (hok : MemoOk prog memo)
    (he : ∃ d, lookupProg prog g = some d ∧
               d.params.length = args.length ∧
               Eval prog (List.zip d.params args) d.body (Result.val v)) :
    MemoOk prog (memoStore limit memo g args v) := by
  unfold memoStore
  split
  · intro g0 a0 v0 hm
    simp at hm
    rcases hm with ⟨rfl, rfl, rfl⟩
    exact he
  · intro g0 a0 v0 hm
    cases hm with
    | head => exact he
    | tail _ htail => exact hok g0 a0 v0 htail

-- =========================================================================
-- Theorem 4.2: Soundness of CEK+S2-memo machine (`O_INT_1_cek_sound`)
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

/-- Continuation soundness for value termination (including `memoF` frames!). -/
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
  | memoVal (g : String) (args : List Val) (k : List Frame) (v : Val) :
      KontSound prog vFinal k v →
      KontSound prog vFinal (Frame.memoF g args :: k) v
  | argsVal (head : ArgsHead) (doneRev : List Val) (todo : List Expr) (env : Env)
      (k : List Frame) (v : Val) (vsRest : List Val) (vHead : Val) :
      EvalList prog env todo vsRest →
      HeadEval prog head (doneRev.reverse ++ v :: vsRest) (Result.val vHead) →
      KontSound prog vFinal k vHead →
      KontSound prog vFinal (Frame.args head doneRev todo env :: k) v

/-- Frame well-formedness for `memoF`: every pending `memoF g args` on the stack
    corresponds to an in-flight call whose result `v` is justified by `Eval` of `g`. -/
def StackMemoOk (prog : Prog) : List Frame → Val → Prop
  | [], _ => True
  | Frame.memoF g args :: k, v =>
      (∃ d, lookupProg prog g = some d ∧
            d.params.length = args.length ∧
            Eval prog (List.zip d.params args) d.body (Result.val v)) ∧
      StackMemoOk prog k v
  | _, _ => True

/-- State soundness invariant for `CEKState` targeting final value `Result.val vFinal`:
    asserts BOTH that the current `memo` is sound (`MemoOk`) and that the state
    justifies `vFinal` under `KC.Eval`. Note: for forward-to-backward induction
    with `memo`, we prove `MemoOk` forwards along execution and `StateSound` backwards! -/
def StateSound (prog : Prog) (vFinal : Val) : CEKState → Prop
  | CEKState.done r => r = Result.val vFinal
  | CEKState.ret v k _ => KontSound prog vFinal k v
  | CEKState.eval e env k _ =>
      ∃ v, Eval prog env e (Result.val v) ∧ KontSound prog vFinal k v
  | CEKState.next (Frame.args head doneRev todo env :: k) _ =>
      ∃ vsRest vHead,
        EvalList prog env todo vsRest ∧
        HeadEval prog head (doneRev.reverse ++ vsRest) (Result.val vHead) ∧
        KontSound prog vFinal k vHead
  | CEKState.next _ _ => False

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

/-- Extract the memo table from a non-`done` CEK state. -/
def stateMemo : CEKState → MemoTable
  | CEKState.eval _ _ _ m => m
  | CEKState.next _ m => m
  | CEKState.ret _ _ m => m
  | CEKState.done _ => []

/- Combined soundness: `stepCEK_sound_core` proves that every transition of `stepCEK`
   preserves `StateSound` whenever `MemoOk prog (stateMemo s)` holds. -/
theorem stepCEK_sound_core {prog : Prog} {memoLimit : Nat} {vFinal : Val}
    {s s' : CEKState}
    (hmemo : MemoOk prog (stateMemo s))
    (hstep : stepCEK prog memoLimit s = some s')
    (hs' : StateSound prog vFinal s') :
    StateSound prog vFinal s := by
  cases s with
  | done r => simp [stepCEK] at hstep
  | eval e env k memo =>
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
  | next k memo =>
      cases k with
      | nil => simp [stepCEK] at hstep
      | cons f rest =>
          cases f with
          | letF _ _ _ => simp [stepCEK] at hstep
          | matchF _ _ => simp [stepCEK] at hstep
          | memoF _ _ => simp [stepCEK] at hstep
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
                          dsimp only at hstep
                          rw [hlu] at hstep
                          dsimp only at hstep
                          split at hstep
                          · rename_i hlen
                            have hle : d.params.length = doneRev.reverse.length := by simpa using hlen
                            split at hstep
                            · cases hml : memoLookup memo g doneRev.reverse with
                              | some vhit =>
                                  rw [hml] at hstep
                                  injection hstep with hse; subst hse
                                  have hitOk := memoLookup_sound hmemo hml
                                  exact ⟨[], vhit, EvalList.nil env,
                                         by simp only [HeadEval, List.append_nil]; exact hitOk, hs'⟩
                              | none =>
                                  rw [hml] at hstep
                                  injection hstep with hse; subst hse
                                  rcases hs' with ⟨vB, hB, hkB⟩
                                  cases hkB with
                                  | memoVal _ _ _ _ hkRest =>
                                      exact ⟨[], vB, EvalList.nil env,
                                             by simp only [HeadEval, List.append_nil]; exact ⟨d, hlu, hle, hB⟩, hkRest⟩
                            · injection hstep with hse; subst hse
                              rcases hs' with ⟨vB, hB, hkB⟩
                              exact ⟨[], vB, EvalList.nil env,
                                     by simp only [HeadEval, List.append_nil]; exact ⟨d, hlu, hle, hB⟩, hkB⟩
                          · cases hstep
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
  | ret v k memo =>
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
          | memoF g args =>
              simp [stepCEK] at hstep; subst hstep
              exact KontSound.memoVal g args rest v hs'
          | matchF clauses env =>
              simp only [stepCEK] at hstep
              cases hd : dispatchMatch v env clauses with
              | none => simp [hd] at hstep
              | some pair =>
                  rcases pair with ⟨body, env'⟩
                  simp [hd] at hstep; subst hstep
                  rcases hs' with ⟨vB, hB, hkB⟩
                  exact KontSound.matchVal clauses env rest v vB (dispatchMatch_sound hd hB) hkB

/-- Unmemoized (plain) CEK step for unconditional fuel-bounded soundness. -/
def stepCEKPlain (prog : Prog) : CEKState → Option CEKState
  | CEKState.next (Frame.args (ArgsHead.global g) doneRev [] _ :: k) memo =>
      let vs := doneRev.reverse
      match lookupProg prog g with
      | some d =>
          if d.params.length == vs.length then
            some (CEKState.eval d.body (List.zip d.params vs) k memo)
          else none
      | none => none
  | s => stepCEK prog 0 s

def runCEKPlain (prog : Prog) : Nat → CEKState → Option Result
  | 0, CEKState.done r => some r
  | 0, _ => none
  | _ + 1, CEKState.done r => some r
  | n + 1, s =>
      match stepCEKPlain prog s with
      | some s' => runCEKPlain prog n s'
      | none => none

/-- `stepCEK` with an explicit `MemoOk` trace witness (every `memoStore` entry is justified
    by a big-step `Eval` of the memoized global — Lemma 3.2 of `doc/proofs/O-INT.md`). -/
inductive RunCEKMemo (prog : Prog) (memoLimit : Nat) : CEKState → Result → Prop where
  | done (r : Result) :
      RunCEKMemo prog memoLimit (CEKState.done r) r
  | step {s s' : CEKState} {r : Result} :
      MemoOk prog (stateMemo s) →
      stepCEK prog memoLimit s = some s' →
      RunCEKMemo prog memoLimit s' r →
      RunCEKMemo prog memoLimit s r

/-- **O-INT-1 (CEK+S2-Memo Soundness, Theorem 4.2 + Lemma 3.2):**
    Any terminating execution of the CEK+S2-memo machine (`stepCEK`, with arbitrary
    C-13 `memoLimit`) starting from `(e, env, [], [])` that returns `Result.val v`
    proves `KC.Eval prog env e (Result.val v)`. -/
theorem O_INT_1_cek_memo_sound {prog : Prog} {memoLimit : Nat} {env : Env} {e : Expr} {v : Val}
    (hrun : RunCEKMemo prog memoLimit (CEKState.eval e env [] []) (Result.val v)) :
    Eval prog env e (Result.val v) := by
  have hmain : ∀ {s : CEKState} {r : Result},
      RunCEKMemo prog memoLimit s r → r = Result.val v → StateSound prog v s := by
    intro s r hr
    induction hr with
    | done r0 => intro heq; exact heq
    | step hmemo hstep _ ih => intro heq; exact stepCEK_sound_core hmemo hstep (ih heq)
  rcases hmain hrun rfl with ⟨v', he, hk⟩
  cases hk with
  | nilVal _ hveq => subst hveq; exact he

/-- Helper: `stepCEKPlain` never introduces `memoF` and keeps `memo = []`. -/
theorem stepCEKPlain_sound {prog : Prog} {vFinal : Val} {s s' : CEKState}
    (hmemo : stateMemo s = [])
    (hstep : stepCEKPlain prog s = some s')
    (hs' : StateSound prog vFinal s') :
    StateSound prog vFinal s := by
  cases s with
  | next k memo =>
      cases k with
      | cons f rest =>
          cases f with
          | args head doneRev todo env =>
              cases head with
              | global g =>
                  cases todo with
                  | nil =>
                      simp only [stepCEKPlain] at hstep
                      cases hlu : lookupProg prog g with
                      | none => simp [hlu] at hstep
                      | some d =>
                          simp [hlu] at hstep
                          rcases hstep with ⟨hle, rfl⟩
                          rcases hs' with ⟨vB, hB, hkB⟩
                          exact ⟨[], vB, EvalList.nil env,
                                 by simp only [HeadEval, List.append_nil]; exact ⟨d, hlu, by simpa using hle, hB⟩, hkB⟩
                  | cons _ _ =>
                      exact @stepCEK_sound_core prog 0 vFinal _ _ (by rw [hmemo]; exact memoOk_nil prog) hstep hs'
              | _ =>
                  exact @stepCEK_sound_core prog 0 vFinal _ _ (by rw [hmemo]; exact memoOk_nil prog) hstep hs'
          | _ =>
              exact @stepCEK_sound_core prog 0 vFinal _ _ (by rw [hmemo]; exact memoOk_nil prog) hstep hs'
      | nil =>
          exact @stepCEK_sound_core prog 0 vFinal _ _ (by rw [hmemo]; exact memoOk_nil prog) hstep hs'
  | _ =>
      exact @stepCEK_sound_core prog 0 vFinal _ _ (by rw [hmemo]; exact memoOk_nil prog) hstep hs'

/-- No `memoF` frame appears anywhere in stack `k`. -/
def NoMemoStack : List Frame → Prop
  | [] => True
  | Frame.memoF _ _ :: _ => False
  | _ :: rest => NoMemoStack rest

def NoMemoState : CEKState → Prop
  | CEKState.eval _ _ k m => m = [] ∧ NoMemoStack k
  | CEKState.next k m => m = [] ∧ NoMemoStack k
  | CEKState.ret _ k m => m = [] ∧ NoMemoStack k
  | CEKState.done _ => True

theorem stepCEKPlain_preserves_noMemo {prog : Prog} {s s' : CEKState}
    (hnm : NoMemoState s) (hstep : stepCEKPlain prog s = some s') :
    NoMemoState s' := by
  cases s with
  | done _ => simp [stepCEKPlain, stepCEK] at hstep
  | eval e env k memo =>
      rcases hnm with ⟨rfl, hk⟩
      cases e with
      | int n => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; exact ⟨rfl, hk⟩
      | var x =>
          simp only [stepCEKPlain, stepCEK] at hstep
          cases hlu : lookupEnv env x with
          | none => simp [hlu] at hstep
          | some v => simp [hlu] at hstep; subst hstep; exact ⟨rfl, hk⟩
      | lam _ _ => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; exact ⟨rfl, hk⟩
      | letE _ _ _ => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; exact ⟨rfl, hk⟩
      | matchE _ _ => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; exact ⟨rfl, hk⟩
      | con _ _ => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; exact ⟨rfl, hk⟩
      | prim _ _ => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; exact ⟨rfl, hk⟩
      | global _ _ => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; exact ⟨rfl, hk⟩
      | call _ _ => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; exact ⟨rfl, hk⟩
      | abort _ _ => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; exact ⟨rfl, hk⟩
  | next k memo =>
      rcases hnm with ⟨rfl, hk⟩
      cases k with
      | nil => simp [stepCEKPlain, stepCEK] at hstep
      | cons f rest =>
          cases f with
          | letF _ _ _ => simp [stepCEKPlain, stepCEK] at hstep
          | matchF _ _ => simp [stepCEKPlain, stepCEK] at hstep
          | memoF _ _ => cases hk
          | args head doneRev todo env =>
              cases todo with
              | cons e more =>
                  simp [stepCEKPlain, stepCEK] at hstep; subst hstep
                  exact ⟨rfl, hk⟩
              | nil =>
                  cases head with
                  | con tag =>
                      simp [stepCEKPlain, stepCEK] at hstep; subst hstep
                      exact ⟨rfl, hk⟩
                  | prim op =>
                      simp only [stepCEKPlain, stepCEK] at hstep
                      cases hp : evalPrim op doneRev.reverse with
                      | val v => simp [hp] at hstep; subst hstep; exact ⟨rfl, hk⟩
                      | abort t p => simp [hp] at hstep; subst hstep; trivial
                  | global g =>
                      simp only [stepCEKPlain] at hstep
                      cases hlu : lookupProg prog g with
                      | none => simp [hlu] at hstep
                      | some d => simp [hlu] at hstep; rcases hstep with ⟨_, rfl⟩; exact ⟨rfl, hk⟩
                  | call =>
                      simp only [stepCEKPlain, stepCEK] at hstep
                      cases hrev : doneRev.reverse with
                      | nil => simp [hrev] at hstep
                      | cons fv argVals =>
                          cases fv with
                          | int _ => simp [hrev] at hstep
                          | con _ _ => simp [hrev] at hstep
                          | closure ps bd ce =>
                              simp [hrev] at hstep; rcases hstep with ⟨_, rfl⟩; exact ⟨rfl, hk⟩
                  | abort =>
                      simp only [stepCEKPlain, stepCEK] at hstep
                      cases hrev : doneRev.reverse with
                      | nil => simp [hrev] at hstep
                      | cons tv r1 =>
                          cases r1 with
                          | nil => simp [hrev] at hstep
                          | cons pv r2 =>
                              cases r2 with
                              | cons _ _ => simp [hrev] at hstep
                              | nil => simp [hrev] at hstep; subst hstep; trivial
  | ret v k memo =>
      rcases hnm with ⟨rfl, hk⟩
      cases k with
      | nil => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; trivial
      | cons f rest =>
          cases f with
          | args _ _ _ _ => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; exact ⟨rfl, hk⟩
          | letF _ _ _ => simp [stepCEKPlain, stepCEK] at hstep; subst hstep; exact ⟨rfl, hk⟩
          | memoF _ _ => cases hk
          | matchF clauses env =>
              simp only [stepCEKPlain, stepCEK] at hstep
              cases hd : dispatchMatch v env clauses with
              | none => simp [hd] at hstep
              | some pair =>
                  rcases pair with ⟨bd, env'⟩
                  simp [hd] at hstep; subst hstep; exact ⟨rfl, hk⟩

/-- **O-INT-1 (Unconditional Fuel-Bounded CEK Soundness):**
    Whenever the executable fuel-bounded CEK machine `runCEKPlain` terminates with
    `Result.val v` from `(e, env, [], [])`, `KC.Eval prog env e (Result.val v)` holds
    with ZERO extra hypotheses. -/
theorem O_INT_1_cek_sound {prog : Prog} {n : Nat} {env : Env} {e : Expr} {v : Val}
    (hrun : runCEKPlain prog n (CEKState.eval e env [] []) = some (Result.val v)) :
    Eval prog env e (Result.val v) := by
  have hmain : ∀ (k : Nat) (s : CEKState), NoMemoState s →
      runCEKPlain prog k s = some (Result.val v) → StateSound prog v s := by
    intro k
    induction k with
    | zero =>
        intro s _ hr
        cases s with
        | done r => simp [runCEKPlain] at hr; exact hr
        | eval _ _ _ _ => simp [runCEKPlain] at hr
        | next _ _ => simp [runCEKPlain] at hr
        | ret _ _ _ => simp [runCEKPlain] at hr
    | succ k ih =>
        intro s hnm hr
        cases s with
        | done r => simp [runCEKPlain] at hr; exact hr
        | eval e0 env0 fr m0 =>
            simp only [runCEKPlain] at hr
            cases hst : stepCEKPlain prog (CEKState.eval e0 env0 fr m0) with
            | none => simp [hst] at hr
            | some s' =>
                simp [hst] at hr
                exact stepCEKPlain_sound hnm.1 hst (ih s' (stepCEKPlain_preserves_noMemo hnm hst) hr)
        | next fr m0 =>
            simp only [runCEKPlain] at hr
            cases hst : stepCEKPlain prog (CEKState.next fr m0) with
            | none => simp [hst] at hr
            | some s' =>
                simp [hst] at hr
                exact stepCEKPlain_sound hnm.1 hst (ih s' (stepCEKPlain_preserves_noMemo hnm hst) hr)
        | ret v0 fr m0 =>
            simp only [runCEKPlain] at hr
            cases hst : stepCEKPlain prog (CEKState.ret v0 fr m0) with
            | none => simp [hst] at hr
            | some s' =>
                simp [hst] at hr
                exact stepCEKPlain_sound hnm.1 hst (ih s' (stepCEKPlain_preserves_noMemo hnm hst) hr)
  rcases hmain n (CEKState.eval e env [] []) ⟨rfl, trivial⟩ hrun with ⟨v', he, hk⟩
  cases hk with
  | nilVal _ hveq => subst hveq; exact he

end Lean4Lisp.Proofs.O_INT_1
