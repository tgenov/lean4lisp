/-
  O_INT_1_Rust.lean -- Flat Index-Arena & De Bruijn Refinement Bridge (`OP-5`).

  Connects the flat `Vec`-indexed, zero-`Rc`, zero-`Box`, de Bruijn arena model
  of `kc/ref-rs/src/cek_core.rs` directly to `O_INT_1.runCEKPlain` and
  `O_INT_1_Bridge` (`DeclTT`):
    1. `CoreExpr` / `CoreClause` & `lowerExpr`: de Bruijn variable compilation
       matching `kc/ref-rs/src/io_cli.rs::check_expr`.
    2. `ArenaVal`, `ConNode`, `ClosNode`, `EnvCell`, `ArenaStore`: append-only
       flat index store matching `kc/ref-rs/src/cek_core.rs::ArenaStore`,
       including S-1 hash-consing deduplication (`mkCon`), pointer-fast-path
       structural equality (`arenaValEq`), and flat `EnvCell` chains
       (`envPush`, `envBind`, `envLookup`).
    3. `stepArenaCEK` & `runArenaCEK`: explicit-stack flat-arena CEK machine
       mutating `ArenaStore` at each allocation step.
    4. `runArenaCEK_refines_cek` & `O_INT_1_rust_arena_infer_sound`: proves
       `sorry`-free that any value returned by `runArenaCEK` denotes a semantic
       `KC.Val` accepted by `O_INT_1.runCEKPlain` (and hence `KC.Eval` and
       concrete `DeclHasType` / `DeclDefEq` on `Lean4Lisp.Kernel.prog`).
-/
import O_INT_1
import O_INT_1_Bridge

namespace Lean4Lisp.Proofs.O_INT_1_Rust

open KC
open Lean4Lisp.Kernel
open Lean4Lisp.Proofs.DeclTT
open Lean4Lisp.Proofs.O_CORE (mkScope)
open Lean4Lisp.Proofs.O_INT_1
open Lean4Lisp.Proofs.O_INT_1_Bridge

-- =========================================================================
-- 1. De Bruijn Core AST (`CoreExpr`) & Lowering (`lowerExpr`)
-- =========================================================================

mutual
  inductive CoreExpr where
    | int    (n : Int)
    | var    (idx : Nat)
    | con    (tag : String) (args : List CoreExpr)
    | global (name : String) (args : List CoreExpr)
    | prim   (op : String) (args : List CoreExpr)
    | lam    (arity : Nat) (body : CoreExpr)
    | call   (fn : CoreExpr) (args : List CoreExpr)
    | letE   (e1 : CoreExpr) (e2 : CoreExpr)
    | abort  (tag : CoreExpr) (payload : CoreExpr)
    | matchE (scrut : CoreExpr) (clauses : List CoreClause)
    deriving Repr

  inductive CoreClause where
    | con     (tag : String) (arity : Nat) (body : CoreExpr)
    | default (body : CoreExpr)
    deriving Repr
end

def findIdx : List String → String → Option Nat
  | [], _ => none
  | k :: rest, x =>
      if k == x then some 0
      else (findIdx rest x).map Nat.succ

mutual
  def lowerExpr (scope : List String) : Expr → Option CoreExpr
    | Expr.int n => some (CoreExpr.int n)
    | Expr.var x => (findIdx scope x).map CoreExpr.var
    | Expr.con tag args => (lowerExprList scope args).map (CoreExpr.con tag)
    | Expr.global g args => (lowerExprList scope args).map (CoreExpr.global g)
    | Expr.prim op args => (lowerExprList scope args).map (CoreExpr.prim op)
    | Expr.lam params body =>
        (lowerExpr (params ++ scope) body).map (CoreExpr.lam params.length)
    | Expr.call fn args =>
        match lowerExpr scope fn, lowerExprList scope args with
        | some cf, some cas => some (CoreExpr.call cf cas)
        | _, _ => none
    | Expr.letE x e1 e2 =>
        match lowerExpr scope e1, lowerExpr (x :: scope) e2 with
        | some c1, some c2 => some (CoreExpr.letE c1 c2)
        | _, _ => none
    | Expr.abort e1 e2 =>
        match lowerExpr scope e1, lowerExpr scope e2 with
        | some c1, some c2 => some (CoreExpr.abort c1 c2)
        | _, _ => none
    | Expr.matchE scr cls =>
        match lowerExpr scope scr, lowerClauseList scope cls with
        | some cs, some ccs => some (CoreExpr.matchE cs ccs)
        | _, _ => none

  def lowerExprList (scope : List String) : List Expr → Option (List CoreExpr)
    | [] => some []
    | e :: es =>
        match lowerExpr scope e, lowerExprList scope es with
        | some ce, some ces => some (ce :: ces)
        | _, _ => none

  def lowerClauseList (scope : List String) : List Clause → Option (List CoreClause)
    | [] => some []
    | Clause.default body :: rest =>
        match lowerExpr scope body, lowerClauseList scope rest with
        | some cb, some crest => some (CoreClause.default cb :: crest)
        | _, _ => none
    | Clause.con tag vars body :: rest =>
        match lowerExpr (vars ++ scope) body, lowerClauseList scope rest with
        | some cb, some crest => some (CoreClause.con tag vars.length cb :: crest)
        | _, _ => none
end

structure CoreGlobalDef where
  arity : Nat
  body  : CoreExpr
  memo  : Bool := false
  deriving Repr

abbrev CoreProg := String → Option CoreGlobalDef

/-- Every global in `cprog` is the exact `lowerExpr` compilation of a global in `prog`. -/
def ProgLowered (prog : Prog) (cprog : CoreProg) : Prop :=
  ∀ g cg, cprog g = some cg →
    ∃ d, lookupProg prog g = some d ∧
         cg.arity = d.params.length ∧
         cg.memo = d.memo ∧
         lowerExpr d.params d.body = some cg.body

-- =========================================================================
-- 2. Flat Index-Arena Value Store (`ArenaVal`, `ArenaStore`, S-1 `mkCon`)
-- =========================================================================

inductive ArenaVal where
  | int  (n : Int)
  | con  (id : Nat)
  | clos (id : Nat)
  deriving Repr, DecidableEq

structure ConNode where
  tag        : String
  fields     : List ArenaVal
  hasClosure : Bool
  deriving Repr, DecidableEq

structure ClosNode where
  arity : Nat
  body  : CoreExpr
  env   : Option Nat
  deriving Repr

structure EnvCell where
  val  : ArenaVal
  next : Option Nat
  deriving Repr

structure ArenaStore where
  cons     : List ConNode := []
  closures : List ClosNode := []
  envs     : List EnvCell := []
  deriving Repr

def arenaHasClosure (s : ArenaStore) : ArenaVal → Bool
  | ArenaVal.int _ => false
  | ArenaVal.clos _ => true
  | ArenaVal.con cid =>
      match s.cons[cid]? with
      | some n => n.hasClosure
      | none => true

def findCon : List ConNode → Nat → String → List ArenaVal → Option Nat
  | [], _, _, _ => none
  | n :: rest, idx, tag, fields =>
      if !n.hasClosure && n.tag == tag && n.fields == fields then some idx
      else findCon rest (idx + 1) tag fields

/-- S-1 hash-consing constructor allocation (mirrors `ArenaStore::mk_con` in `cek_core.rs`). -/
def mkCon (s : ArenaStore) (tag : String) (fields : List ArenaVal) : ArenaStore × ArenaVal :=
  let hc := fields.any (arenaHasClosure s)
  if !hc then
    match findCon s.cons 0 tag fields with
    | some cid => (s, ArenaVal.con cid)
    | none =>
        let cid := s.cons.length
        ({ s with cons := s.cons ++ [{ tag := tag, fields := fields, hasClosure := false }] },
         ArenaVal.con cid)
  else
    let cid := s.cons.length
    ({ s with cons := s.cons ++ [{ tag := tag, fields := fields, hasClosure := true }] },
     ArenaVal.con cid)

def mkBool (s : ArenaStore) (b : Bool) : ArenaStore × ArenaVal :=
  mkCon s (if b then "True" else "False") []

def mkList (s : ArenaStore) : List ArenaVal → ArenaStore × ArenaVal
  | [] => mkCon s "Nil" []
  | v :: vs =>
      let (s1, tail) := mkList s vs
      mkCon s1 "Cons" [v, tail]

def mkClos (s : ArenaStore) (arity : Nat) (body : CoreExpr) (env : Option Nat) :
    ArenaStore × ArenaVal :=
  let cid := s.closures.length
  ({ s with closures := s.closures ++ [{ arity := arity, body := body, env := env }] },
   ArenaVal.clos cid)

def envPush (s : ArenaStore) (v : ArenaVal) (next : Option Nat) : ArenaStore × Option Nat :=
  let eid := s.envs.length
  ({ s with envs := s.envs ++ [{ val := v, next := next }] }, some eid)

/-- Right-to-left binding matching `ArenaStore::env_bind` in `cek_core.rs`. -/
def envBind (s : ArenaStore) : List ArenaVal → Option Nat → ArenaStore × Option Nat
  | [], eid => (s, eid)
  | v :: vs, eid =>
      let (s1, eid1) := envBind s vs eid
      envPush s1 v eid1

def envLookup (s : ArenaStore) : Option Nat → Nat → Option ArenaVal
  | none, _ => none
  | some eid, 0 =>
      match s.envs[eid]? with
      | some cell => some cell.val
      | none => none
  | some eid, idx + 1 =>
      match s.envs[eid]? with
      | some cell => envLookup s cell.next idx
      | none => none

mutual
  def arenaValEq (fuel : Nat) (s : ArenaStore) (a b : ArenaVal) : Option Bool :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
        match a, b with
        | ArenaVal.clos _, _ => none
        | _, ArenaVal.clos _ => none
        | ArenaVal.int x, ArenaVal.int y => some (x == y)
        | ArenaVal.con ix, ArenaVal.con iy =>
            if !arenaHasClosure s (ArenaVal.con ix) && ix == iy then some true
            else
              match s.cons[ix]?, s.cons[iy]? with
              | some nx, some ny =>
                  if nx.hasClosure || ny.hasClosure then none
                  else if nx.tag != ny.tag || nx.fields.length != ny.fields.length then some false
                  else arenaValListEq fuel' s nx.fields ny.fields
              | _, _ => none
        | _, _ => some false

  def arenaValListEq (fuel : Nat) (s : ArenaStore) :
      List ArenaVal → List ArenaVal → Option Bool
    | [], [] => some true
    | x :: xs, y :: ys =>
        match arenaValEq fuel s x y with
        | some true => arenaValListEq fuel s xs ys
        | other => other
    | _, _ => some false
end

inductive ArenaResult where
  | val   (v : ArenaVal)
  | abort (tag : ArenaVal) (payload : ArenaVal)
  deriving Repr, DecidableEq

def arenaTypeError (s : ArenaStore) (payload : ArenaVal) : ArenaStore × ArenaResult :=
  let (s1, t) := mkCon s "TypeError" []
  (s1, ArenaResult.abort t payload)

def arenaEvalPrim (s : ArenaStore) (op : String) (args : List ArenaVal) :
    Option (ArenaStore × ArenaResult) :=
  match op, args with
  | "+", [ArenaVal.int a, ArenaVal.int b] => some (s, ArenaResult.val (ArenaVal.int (a + b)))
  | "-", [ArenaVal.int a, ArenaVal.int b] => some (s, ArenaResult.val (ArenaVal.int (a - b)))
  | "*", [ArenaVal.int a, ArenaVal.int b] => some (s, ArenaResult.val (ArenaVal.int (a * b)))
  | "div", [ArenaVal.int a, ArenaVal.int b] =>
      if b == 0 then some (arenaTypeError s (ArenaVal.int 0))
      else some (s, ArenaResult.val (ArenaVal.int (Int.ediv a b)))
  | "mod", [ArenaVal.int a, ArenaVal.int b] =>
      if b == 0 then some (arenaTypeError s (ArenaVal.int 0))
      else some (s, ArenaResult.val (ArenaVal.int (Int.emod a b)))
  | "<", [ArenaVal.int a, ArenaVal.int b] =>
      let (s1, bv) := mkBool s (a < b)
      some (s1, ArenaResult.val bv)
  | "=", [ArenaVal.int a, ArenaVal.int b] =>
      let (s1, bv) := mkBool s (a == b)
      some (s1, ArenaResult.val bv)
  | "int?", [ArenaVal.int _] =>
      let (s1, bv) := mkBool s true
      some (s1, ArenaResult.val bv)
  | "int?", [_] =>
      let (s1, bv) := mkBool s false
      some (s1, ArenaResult.val bv)
  | "equal", [a, b] =>
      if arenaHasClosure s a || arenaHasClosure s b then
        some (arenaTypeError s a)
      else
        match arenaValEq (s.cons.length + 1) s a b with
        | some eq =>
            let (s1, bv) := mkBool s eq
            some (s1, ArenaResult.val bv)
        | none => none
  | _, _ =>
      let (s1, nilV) := mkCon s "Nil" []
      some (arenaTypeError s1 nilV)

-- =========================================================================
-- 3. Arena Denotation Relation & Append-Only Monotonicity (`StoreExt`)
-- =========================================================================

def StoreExt (s1 s2 : ArenaStore) : Prop :=
  (∀ (i : Nat) (n : ConNode), s1.cons[i]? = some n → s2.cons[i]? = some n) ∧
  (∀ (i : Nat) (c : ClosNode), s1.closures[i]? = some c → s2.closures[i]? = some c) ∧
  (∀ (i : Nat) (e : EnvCell), s1.envs[i]? = some e → s2.envs[i]? = some e)

theorem storeExt_refl (s : ArenaStore) : StoreExt s s :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem storeExt_trans {s1 s2 s3 : ArenaStore}
    (h12 : StoreExt s1 s2) (h23 : StoreExt s2 s3) : StoreExt s1 s3 :=
  ⟨fun i n h => h23.1 i n (h12.1 i n h),
   fun i c h => h23.2.1 i c (h12.2.1 i c h),
   fun i e h => h23.2.2 i e (h12.2.2 i e h)⟩

private theorem getElem?_append_singleton_old {α : Type} (xs : List α) (x : α)
    {i : Nat} {v : α} (h : xs[i]? = some v) : (xs ++ [x])[i]? = some v := by
  if hlt : i < xs.length then
    rw [List.getElem?_append_left hlt]
    exact h
  else
    have hnone : xs[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
    rw [hnone] at h
    cases h

private theorem getElem?_append_singleton_new {α : Type} (xs : List α) (x : α) :
    (xs ++ [x])[xs.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

mutual
  inductive DenotesVal (s : ArenaStore) : ArenaVal → Val → Prop where
    | int (n : Int) :
        DenotesVal s (ArenaVal.int n) (Val.int n)
    | con (cid : Nat) (node : ConNode) (vs : List Val) :
        s.cons[cid]? = some node →
        DenotesValList s node.fields vs →
        node.hasClosure = vs.any hasClosure →
        DenotesVal s (ArenaVal.con cid) (Val.con node.tag vs)
    | clos (cid : Nat) (cnode : ClosNode) (params : List String) (body : Expr)
           (scope : List String) (env : Env) :
        s.closures[cid]? = some cnode →
        cnode.arity = params.length →
        lowerExpr (params ++ scope) body = some cnode.body →
        DenotesEnvChain s cnode.env scope env →
        DenotesVal s (ArenaVal.clos cid) (Val.closure params body env)

  inductive DenotesValList (s : ArenaStore) : List ArenaVal → List Val → Prop where
    | nil : DenotesValList s [] []
    | cons {av : ArenaVal} {v : Val} {avs : List ArenaVal} {vs : List Val} :
        DenotesVal s av v →
        DenotesValList s avs vs →
        DenotesValList s (av :: avs) (v :: vs)

  inductive DenotesEnvChain (s : ArenaStore) : Option Nat → List String → Env → Prop where
    | nil : DenotesEnvChain s none [] []
    | cons {eid : Nat} {cell : EnvCell} {x : String} {v : Val}
           {scope : List String} {env : Env} :
        s.envs[eid]? = some cell →
        DenotesVal s cell.val v →
        DenotesEnvChain s cell.next scope env →
        DenotesEnvChain s (some eid) (x :: scope) ((x, v) :: env)
end

mutual
  theorem denotesVal_mono {s1 s2 : ArenaStore} (hext : StoreExt s1 s2) :
      ∀ {av : ArenaVal} {v : Val}, DenotesVal s1 av v → DenotesVal s2 av v
    | _, _, DenotesVal.int n => DenotesVal.int n
    | _, _, DenotesVal.con cid node vs hlu hfs hhc =>
        DenotesVal.con cid node vs (hext.1 cid node hlu)
          (denotesValList_mono hext hfs) hhc
    | _, _, DenotesVal.clos cid cnode ps body scope env hlu har hlow henv =>
        DenotesVal.clos cid cnode ps body scope env (hext.2.1 cid cnode hlu)
          har hlow (denotesEnvChain_mono hext henv)

  theorem denotesValList_mono {s1 s2 : ArenaStore} (hext : StoreExt s1 s2) :
      ∀ {avs : List ArenaVal} {vs : List Val},
        DenotesValList s1 avs vs → DenotesValList s2 avs vs
    | _, _, DenotesValList.nil => DenotesValList.nil
    | _, _, DenotesValList.cons h1 h2 =>
        DenotesValList.cons (denotesVal_mono hext h1) (denotesValList_mono hext h2)

  theorem denotesEnvChain_mono {s1 s2 : ArenaStore} (hext : StoreExt s1 s2) :
      ∀ {eid : Option Nat} {scope : List String} {env : Env},
        DenotesEnvChain s1 eid scope env → DenotesEnvChain s2 eid scope env
    | _, _, _, DenotesEnvChain.nil => DenotesEnvChain.nil
    | _, _, _, DenotesEnvChain.cons hlu hv hrest =>
        DenotesEnvChain.cons (hext.2.2 _ _ hlu)
          (denotesVal_mono hext hv) (denotesEnvChain_mono hext hrest)
end

theorem denotesValList_length {s : ArenaStore} :
    ∀ {avs : List ArenaVal} {vs : List Val},
      DenotesValList s avs vs → avs.length = vs.length
  | _, _, DenotesValList.nil => rfl
  | _, _, DenotesValList.cons _ hrest => congrArg Nat.succ (denotesValList_length hrest)

theorem denotesVal_hasClosure {s : ArenaStore} :
    ∀ {av : ArenaVal} {v : Val}, DenotesVal s av v → arenaHasClosure s av = hasClosure v
  | _, _, DenotesVal.int _ => by simp [arenaHasClosure, hasClosure]
  | _, _, DenotesVal.clos _ _ _ _ _ _ _ _ _ _ => by simp [arenaHasClosure, hasClosure]
  | _, _, DenotesVal.con cid node vs hlu _ hhc => by
      simp [arenaHasClosure, hasClosure, hlu, hhc]

theorem denotesValList_any_hasClosure {s : ArenaStore} :
    ∀ {avs : List ArenaVal} {vs : List Val},
      DenotesValList s avs vs →
      avs.any (arenaHasClosure s) = vs.any hasClosure
  | _, _, DenotesValList.nil => rfl
  | _, _, DenotesValList.cons hv hrest => by
      simp [List.any_cons, denotesVal_hasClosure hv, denotesValList_any_hasClosure hrest]

private theorem findCon_sound :
    ∀ (xs : List ConNode) (base : Nat) (tag : String) (fields : List ArenaVal) (cid : Nat)
      (full : List ConNode),
      (∀ j n, xs[j]? = some n → full[base + j]? = some n) →
      findCon xs base tag fields = some cid →
      ∃ node, full[cid]? = some node ∧
              node.hasClosure = false ∧ node.tag = tag ∧ node.fields = fields
  | [], _, _, _, _, _, _, h => by simp [findCon] at h
  | n :: rest, base, tag, fields, cid, full, hsub, h => by
      simp only [findCon] at h
      by_cases hc : (!n.hasClosure && n.tag == tag && n.fields == fields) = true
      · simp [hc] at h; subst h
        have h0 : full[base + 0]? = some n := hsub 0 n rfl
        rw [Nat.add_zero] at h0
        simp [Bool.and_eq_true] at hc
        exact ⟨n, h0, hc.1.1, hc.1.2, hc.2⟩
      · simp [hc] at h
        refine findCon_sound rest (base + 1) tag fields cid full ?_ h
        intro j m hm
        have h1 : full[base + (j + 1)]? = some m := hsub (j + 1) m hm
        have hcomm : base + (j + 1) = base + 1 + j := by omega
        rw [hcomm] at h1
        exact h1

/-- **S-1 Hash-Consing Soundness (`mkCon`):**
    Both when reusing an existing arena slot and when appending a fresh `ConNode`,
    `mkCon` monotonically extends `ArenaStore` and denotes `Val.con tag vs`. -/
theorem mkCon_sound {s : ArenaStore} {tag : String} {fields : List ArenaVal} {vs : List Val}
    (hfs : DenotesValList s fields vs) :
    let (s', av) := mkCon s tag fields
    StoreExt s s' ∧ DenotesVal s' av (Val.con tag vs) := by
  have hhc_eq : fields.any (arenaHasClosure s) = vs.any hasClosure :=
    denotesValList_any_hasClosure hfs
  unfold mkCon
  by_cases hno : (!fields.any (arenaHasClosure s)) = true
  · simp only [hno, ↓reduceIte]
    have hvs_no : vs.any hasClosure = false := by
      rw [← hhc_eq]; simpa using hno
    cases hf : findCon s.cons 0 tag fields with
    | some cid =>
        dsimp only
        rcases findCon_sound s.cons 0 tag fields cid s.cons
          (fun j n h => by simpa using h) hf with ⟨node, hlu, hnhc, hntag, hnf⟩
        refine ⟨storeExt_refl s, ?_⟩
        rw [← hntag]
        refine DenotesVal.con cid node vs hlu ?_ ?_
        · rw [hnf]; exact hfs
        · rw [hnhc, hvs_no]
    | none =>
        dsimp only
        let node : ConNode := { tag := tag, fields := fields, hasClosure := false }
        let s' : ArenaStore := { s with cons := s.cons ++ [node] }
        have hext : StoreExt s s' :=
          ⟨fun i n h => getElem?_append_singleton_old s.cons node h,
           fun _ _ h => h, fun _ _ h => h⟩
        refine ⟨hext, ?_⟩
        exact DenotesVal.con s.cons.length node vs
          (getElem?_append_singleton_new s.cons node)
          (denotesValList_mono hext hfs)
          hvs_no.symm
  · simp only [hno, Bool.false_eq_true, ↓reduceIte]
    have hvs_yes : vs.any hasClosure = true := by
      rw [← hhc_eq]
      cases hb : fields.any (arenaHasClosure s) with
      | false => simp [hb] at hno
      | true => rfl
    let node : ConNode := { tag := tag, fields := fields, hasClosure := true }
    let s' : ArenaStore := { s with cons := s.cons ++ [node] }
    have hext : StoreExt s s' :=
      ⟨fun i n h => getElem?_append_singleton_old s.cons node h,
       fun _ _ h => h, fun _ _ h => h⟩
    refine ⟨hext, ?_⟩
    exact DenotesVal.con s.cons.length node vs
      (getElem?_append_singleton_new s.cons node)
      (denotesValList_mono hext hfs)
      hvs_yes.symm

theorem mkBool_sound (s : ArenaStore) (b : Bool) :
    let (s', av) := mkBool s b
    StoreExt s s' ∧ DenotesVal s' av (boolVal b) :=
  mkCon_sound (vs := []) DenotesValList.nil

theorem mkClos_sound {s : ArenaStore} {params : List String} {body : Expr} {cbody : CoreExpr}
    {eid : Option Nat} {scope : List String} {env : Env}
    (hlow : lowerExpr (params ++ scope) body = some cbody)
    (henv : DenotesEnvChain s eid scope env) :
    let (s', av) := mkClos s params.length cbody eid
    StoreExt s s' ∧ DenotesVal s' av (Val.closure params body env) := by
  unfold mkClos; dsimp only
  let cnode : ClosNode := { arity := params.length, body := cbody, env := eid }
  let s' : ArenaStore := { s with closures := s.closures ++ [cnode] }
  have hext : StoreExt s s' :=
    ⟨fun _ _ h => h,
     fun i c h => getElem?_append_singleton_old s.closures cnode h,
     fun _ _ h => h⟩
  exact ⟨hext, DenotesVal.clos s.closures.length cnode params body scope env
    (getElem?_append_singleton_new s.closures cnode) rfl hlow (denotesEnvChain_mono hext henv)⟩

theorem envPush_sound {s : ArenaStore} {av : ArenaVal} {v : Val}
    {eid : Option Nat} {x : String} {scope : List String} {env : Env}
    (hv : DenotesVal s av v) (henv : DenotesEnvChain s eid scope env) :
    let (s', eid') := envPush s av eid
    StoreExt s s' ∧ DenotesEnvChain s' eid' (x :: scope) ((x, v) :: env) := by
  unfold envPush; dsimp only
  let cell : EnvCell := { val := av, next := eid }
  let s' : ArenaStore := { s with envs := s.envs ++ [cell] }
  have hext : StoreExt s s' :=
    ⟨fun _ _ h => h, fun _ _ h => h,
     fun i e h => getElem?_append_singleton_old s.envs cell h⟩
  exact ⟨hext, DenotesEnvChain.cons (getElem?_append_singleton_new s.envs cell)
    (denotesVal_mono hext hv) (denotesEnvChain_mono hext henv)⟩

theorem envBind_sound :
    ∀ {s : ArenaStore} {params : List String} {avs : List ArenaVal} {vs : List Val}
      {eid : Option Nat} {scope : List String} {env : Env},
      params.length = vs.length →
      DenotesValList s avs vs →
      DenotesEnvChain s eid scope env →
      let (s', eid') := envBind s avs eid
      StoreExt s s' ∧ DenotesEnvChain s' eid' (params ++ scope) (List.zip params vs ++ env)
  | s, [], _, _, eid, scope, env, hlen, DenotesValList.nil, henv => by
      exact ⟨storeExt_refl s, henv⟩
  | _, _ :: _, _, _, _, _, _, hlen, DenotesValList.nil, _ => by simp at hlen
  | _, [], _, _, _, _, _, hlen, DenotesValList.cons _ _, _ => by simp at hlen
  | s, p :: ps, _, _, eid, scope, env, hlen, DenotesValList.cons hv hrest, henv => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      unfold envBind
      rcases h1 : envBind s _ eid with ⟨s1, eid1⟩
      have ih := envBind_sound (params := ps) hlen hrest henv
      rw [h1] at ih
      rcases ih with ⟨hext1, henv1⟩
      have hp_step := envPush_sound (x := p) (denotesVal_mono hext1 hv) henv1
      rcases hp_step with ⟨hext2, henv2⟩
      exact ⟨storeExt_trans hext1 hext2, henv2⟩

theorem envLookup_findIdx_sound {s : ArenaStore} :
    ∀ {eid : Option Nat} {scope : List String} {env : Env} {x : String} {idx : Nat},
      DenotesEnvChain s eid scope env →
      findIdx scope x = some idx →
      ∃ av v, envLookup s eid idx = some av ∧ lookupEnv env x = some v ∧ DenotesVal s av v
  | _, _, _, _, _, DenotesEnvChain.nil, hf => by simp [findIdx] at hf
  | _, k :: restScope, (_, v0) :: restEnv, x, idx,
    DenotesEnvChain.cons (eid := eid0) (cell := cell) hlu hv hrest, hf => by
      simp only [findIdx] at hf
      by_cases hkx : (k == x) = true
      · simp [hkx] at hf; subst hf
        simp [envLookup, lookupEnv, hlu, hkx]
        exact hv
      · simp [hkx] at hf
        rcases hf with ⟨idx', hfi, rfl⟩
        rcases envLookup_findIdx_sound hrest hfi with ⟨av, v, hlu_a, hlu_e, hdv⟩
        simp [envLookup, lookupEnv, hlu, hkx, hlu_a, hlu_e]
        exact hdv

-- =========================================================================
-- 4. Closure-Free Equality Exactness (`arenaValEq_sound`)
-- =========================================================================

private theorem denotesVal_int_inv_symm {s : ArenaStore} {a : Int} {v : Val}
    (h : DenotesVal s (ArenaVal.int a) v) : v = Val.int a := by
  generalize heq : ArenaVal.int a = av at h
  cases h with
  | int n => injection heq with hn; subst hn; rfl
  | con _ _ _ _ _ _ => cases heq
  | clos _ _ _ _ _ _ _ _ _ _ => cases heq

mutual
  theorem denotesVal_noClosure_unique {s : ArenaStore} :
      ∀ {av : ArenaVal} {v1 v2 : Val},
        hasClosure v1 = false →
        DenotesVal s av v1 → DenotesVal s av v2 → v1 = v2 := by
    intro av v1 v2 hnc h1 h2
    cases h1 with
    | int n =>
        exact (denotesVal_int_inv_symm h2).symm
    | clos _ _ _ _ _ _ _ _ _ _ =>
        simp [hasClosure] at hnc
    | con cid n1 vs1 hlu1 hfs1 _ =>
        generalize heq : ArenaVal.con cid = av0 at h2
        cases h2 with
        | int _ => cases heq
        | clos _ _ _ _ _ _ _ _ _ _ => cases heq
        | con cid2 n2 vs2 hlu2 hfs2 _ =>
            injection heq with hcid; subst hcid
            rw [hlu1] at hlu2; injection hlu2 with hn; subst hn
            simp only [hasClosure] at hnc
            rw [denotesValList_noClosure_unique hnc hfs1 hfs2]

  theorem denotesValList_noClosure_unique {s : ArenaStore} :
      ∀ {avs : List ArenaVal} {vs1 vs2 : List Val},
        vs1.any hasClosure = false →
        DenotesValList s avs vs1 → DenotesValList s avs vs2 → vs1 = vs2 := by
    intro avs vs1 vs2 hnc h1 h2
    cases h1 with
    | nil =>
        generalize heq : ([] : List ArenaVal) = avs0 at h2
        cases h2 with
        | nil => rfl
        | cons _ _ => cases heq
    | cons hv1 hr1 =>
        rename_i av0 v0 avs0 vs0
        generalize heq : av0 :: avs0 = avs1 at h2
        cases h2 with
        | nil => cases heq
        | cons hv2 hr2 =>
            injection heq with hav havs; subst hav; subst havs
            simp only [List.any_cons, Bool.or_eq_false_iff] at hnc
            rw [denotesVal_noClosure_unique hnc.1 hv1 hv2,
                denotesValList_noClosure_unique hnc.2 hr1 hr2]
end

mutual
  theorem arenaValEq_matches_valEq :
      ∀ {s : ArenaStore} {fuel : Nat} {a b : ArenaVal} {va vb : Val} {eq : Bool},
        DenotesVal s a va → DenotesVal s b vb →
        arenaValEq fuel s a b = some eq →
        valEq va vb = some eq
    | _, 0, _, _, _, _, _, _, _, h => by simp [arenaValEq] at h
    | s, fuel' + 1, _, _, _, _, eq, ha, hb, h => by
        cases ha with
        | clos _ _ _ _ _ _ _ _ _ _ => simp [arenaValEq] at h
        | int x =>
            cases hb with
            | clos _ _ _ _ _ _ _ _ _ _ => simp [arenaValEq] at h
            | int y => simp [arenaValEq, valEq] at h ⊢; exact h
            | con _ _ _ _ _ _ => simp [arenaValEq, valEq] at h ⊢; exact h
        | con ix nx vsx hlux hfsx hhcx =>
            cases hb with
            | clos _ _ _ _ _ _ _ _ _ _ => simp [arenaValEq] at h
            | int _ => simp [arenaValEq, valEq] at h ⊢; exact h
            | con iy ny vsy hluy hfsy hhcy =>
                simp only [arenaValEq] at h
                by_cases hfast : (!arenaHasClosure s (ArenaVal.con ix) && ix == iy) = true
                · simp [hfast] at h; subst h
                  simp [Bool.and_eq_true] at hfast
                  rcases hfast with ⟨hncx, hixiy⟩
                  subst hixiy
                  have hd1 : DenotesVal s (ArenaVal.con ix) (Val.con nx.tag vsx) :=
                    DenotesVal.con ix nx vsx hlux hfsx hhcx
                  have hd2 : DenotesVal s (ArenaVal.con ix) (Val.con ny.tag vsy) :=
                    DenotesVal.con ix ny vsy hluy hfsy hhcy
                  have hvnc : hasClosure (Val.con nx.tag vsx) = false := by
                    rw [← denotesVal_hasClosure hd1]
                    exact hncx
                  have heqv := denotesVal_noClosure_unique hvnc hd1 hd2
                  rw [← heqv]
                  exact valEq_refl_of_no_closure _ hvnc
                · simp only [hfast, Bool.false_eq_true, ↓reduceIte, hlux, hluy] at h
                  by_cases hhc_or : (nx.hasClosure || ny.hasClosure) = true
                  · simp [hhc_or] at h
                  · simp only [hhc_or, Bool.false_eq_true, ↓reduceIte] at h
                    have hlenx := denotesValList_length hfsx
                    have hleny := denotesValList_length hfsy
                    by_cases hmis : (nx.tag != ny.tag || nx.fields.length != ny.fields.length) = true
                    · simp [hmis] at h; subst h
                      have hmis' : (nx.tag != ny.tag || vsx.length != vsy.length) = true := by
                        rw [← hlenx, ← hleny]; exact hmis
                      simp [valEq, hmis']
                    · simp only [hmis, Bool.false_eq_true, ↓reduceIte] at h
                      have hmis' : (nx.tag != ny.tag || vsx.length != vsy.length) = false := by
                        rw [← hlenx, ← hleny]
                        cases hb0 : (nx.tag != ny.tag || nx.fields.length != ny.fields.length) with
                        | false => rfl
                        | true => simp [hb0] at hmis
                      simp only [valEq, hmis', Bool.false_eq_true, ↓reduceIte]
                      exact arenaValListEq_matches_valListEq hfsx hfsy h

  theorem arenaValListEq_matches_valListEq :
      ∀ {s : ArenaStore} {fuel : Nat} {as bs : List ArenaVal} {vas vbs : List Val} {eq : Bool},
        DenotesValList s as vas → DenotesValList s bs vbs →
        arenaValListEq fuel s as bs = some eq →
        valListEq vas vbs = some eq
    | _, _, _, _, _, _, eq, DenotesValList.nil, DenotesValList.nil, h => by
        simp [arenaValListEq, valListEq] at h ⊢; exact h
    | _, _, _, _, _, _, eq, DenotesValList.nil, DenotesValList.cons _ _, h => by
        simp [arenaValListEq, valListEq] at h ⊢; exact h
    | _, _, _, _, _, _, eq, DenotesValList.cons _ _, DenotesValList.nil, h => by
        simp [arenaValListEq, valListEq] at h ⊢; exact h
    | s, fuel, x :: xs, y :: ys, vx :: vxs, vy :: vys, eq,
      DenotesValList.cons ha hra, DenotesValList.cons hb hrb, h => by
        simp only [arenaValListEq] at h
        cases h1 : arenaValEq fuel s x y with
        | none => simp [h1] at h
        | some b1 =>
            have hv1 := arenaValEq_matches_valEq ha hb h1
            cases b1 with
            | false =>
                simp [h1] at h; subst h
                simp [valListEq, hv1]
            | true =>
                simp [h1] at h
                have hrec := arenaValListEq_matches_valListEq hra hrb h
                simp [valListEq, hv1, hrec]
end

private theorem denotesVal_int_inv {s : ArenaStore} {a : Int} {v : Val}
    (h : DenotesVal s (ArenaVal.int a) v) : v = Val.int a := by
  generalize heq : ArenaVal.int a = av at h
  cases h with
  | int n => injection heq with hn; subst hn; rfl
  | con _ _ _ _ _ _ => cases heq
  | clos _ _ _ _ _ _ _ _ _ _ => cases heq

theorem arenaEvalPrim_val_sound {s s' : ArenaStore} {op : String}
    {avs : List ArenaVal} {vs : List Val} {av : ArenaVal}
    (hargs : DenotesValList s avs vs)
    (hp : arenaEvalPrim s op avs = some (s', ArenaResult.val av)) :
    ∃ v, StoreExt s s' ∧ DenotesVal s' av v ∧ evalPrim op vs = Result.val v := by
  unfold arenaEvalPrim at hp
  split at hp
  · rename_i a b
    cases hargs with
    | cons h1 hr1 =>
        cases hr1 with
        | cons h2 hr2 =>
            cases hr2
            rw [denotesVal_int_inv h1, denotesVal_int_inv h2]
            injection hp with hp'; rcases hp' with ⟨rfl, rfl⟩
            exact ⟨Val.int (a + b), storeExt_refl s, DenotesVal.int _, rfl⟩
  · rename_i a b
    cases hargs with
    | cons h1 hr1 =>
        cases hr1 with
        | cons h2 hr2 =>
            cases hr2
            rw [denotesVal_int_inv h1, denotesVal_int_inv h2]
            injection hp with hp'; rcases hp' with ⟨rfl, rfl⟩
            exact ⟨Val.int (a - b), storeExt_refl s, DenotesVal.int _, rfl⟩
  · rename_i a b
    cases hargs with
    | cons h1 hr1 =>
        cases hr1 with
        | cons h2 hr2 =>
            cases hr2
            rw [denotesVal_int_inv h1, denotesVal_int_inv h2]
            injection hp with hp'; rcases hp' with ⟨rfl, rfl⟩
            exact ⟨Val.int (a * b), storeExt_refl s, DenotesVal.int _, rfl⟩
  · rename_i a b
    cases hargs with
    | cons h1 hr1 =>
        cases hr1 with
        | cons h2 hr2 =>
            cases hr2
            rw [denotesVal_int_inv h1, denotesVal_int_inv h2]
            by_cases hb0 : (b == 0) = true
            · simp [hb0, arenaTypeError] at hp
            · simp [hb0] at hp
              rcases hp with ⟨rfl, rfl⟩
              exact ⟨Val.int (Int.ediv a b), storeExt_refl s, DenotesVal.int _, by simp [evalPrim, hb0]⟩
  · rename_i a b
    cases hargs with
    | cons h1 hr1 =>
        cases hr1 with
        | cons h2 hr2 =>
            cases hr2
            rw [denotesVal_int_inv h1, denotesVal_int_inv h2]
            by_cases hb0 : (b == 0) = true
            · simp [hb0, arenaTypeError] at hp
            · simp [hb0] at hp
              rcases hp with ⟨rfl, rfl⟩
              exact ⟨Val.int (Int.emod a b), storeExt_refl s, DenotesVal.int _, by simp [evalPrim, hb0]⟩
  · rename_i a b
    cases hargs with
    | cons h1 hr1 =>
        cases hr1 with
        | cons h2 hr2 =>
            cases hr2
            rw [denotesVal_int_inv h1, denotesVal_int_inv h2]
            rcases hmb : mkBool s (a < b) with ⟨s1, bv⟩
            rw [hmb] at hp; injection hp with hp'; rcases hp' with ⟨rfl, rfl⟩
            have hbs := mkBool_sound s (a < b); rw [hmb] at hbs
            exact ⟨boolVal (a < b), hbs.1, hbs.2, rfl⟩
  · rename_i a b
    cases hargs with
    | cons h1 hr1 =>
        cases hr1 with
        | cons h2 hr2 =>
            cases hr2
            rw [denotesVal_int_inv h1, denotesVal_int_inv h2]
            rcases hmb : mkBool s (a == b) with ⟨s1, bv⟩
            rw [hmb] at hp; injection hp with hp'; rcases hp' with ⟨rfl, rfl⟩
            have hbs := mkBool_sound s (a == b); rw [hmb] at hbs
            exact ⟨boolVal (a == b), hbs.1, hbs.2, rfl⟩
  · cases hargs with
    | cons h1 hr1 =>
        cases hr1
        rw [denotesVal_int_inv h1]
        rcases hmb : mkBool s true with ⟨s1, bv⟩
        rw [hmb] at hp; injection hp with hp'; rcases hp' with ⟨rfl, rfl⟩
        have hbs := mkBool_sound s true; rw [hmb] at hbs
        exact ⟨boolVal true, hbs.1, hbs.2, rfl⟩
  · rename_i x hnot
    cases hargs with
    | cons h1 hr1 =>
        cases hr1
        rcases hmb : mkBool s false with ⟨s1, bv⟩
        rw [hmb] at hp; injection hp with hp'; rcases hp' with ⟨rfl, rfl⟩
        have hbs := mkBool_sound s false; rw [hmb] at hbs
        cases h1 with
        | int n => exact absurd rfl (hnot n)
        | con _ _ _ _ _ _ => exact ⟨boolVal false, hbs.1, hbs.2, rfl⟩
        | clos _ _ _ _ _ _ _ _ _ _ => exact ⟨boolVal false, hbs.1, hbs.2, rfl⟩
  · rename_i a b
    cases hargs with
    | cons h1 hr1 =>
        cases hr1 with
        | cons h2 hr2 =>
            cases hr2
            by_cases hhc : (arenaHasClosure s a || arenaHasClosure s b) = true
            · simp [hhc, arenaTypeError] at hp
            · simp only [hhc, Bool.false_eq_true, ↓reduceIte] at hp
              cases heq : arenaValEq (s.cons.length + 1) s a b with
              | none => simp [heq] at hp
              | some eq =>
                  simp only [heq] at hp
                  rcases hmb : mkBool s eq with ⟨s1, bv⟩
                  rw [hmb] at hp; injection hp with hp'; injection hp' with hs hr
                  subst hs; injection hr with hav; subst hav
                  have hbs := mkBool_sound s eq; rw [hmb] at hbs
                  have hveq := arenaValEq_matches_valEq h1 h2 heq
                  exact ⟨boolVal eq, hbs.1, hbs.2, by simp [evalPrim, hveq]⟩
  · simp [arenaTypeError] at hp

-- =========================================================================
-- 5. Flat-Arena Explicit-Stack CEK Machine & Simulation Proof
-- =========================================================================

inductive ArenaFrame where
  | args   (head : ArgsHead) (doneRev : List ArenaVal) (todo : List CoreExpr) (env : Option Nat)
  | letF   (body : CoreExpr) (env : Option Nat)
  | matchF (clauses : List CoreClause) (env : Option Nat)
  deriving Repr

inductive ArenaState where
  | eval (e : CoreExpr) (env : Option Nat) (k : List ArenaFrame)
  | next (k : List ArenaFrame)
  | ret  (v : ArenaVal) (k : List ArenaFrame)
  | done (r : ArenaResult)
  deriving Repr

def dispatchArenaMatch (s : ArenaStore) (v : ArenaVal) (env : Option Nat) :
    List CoreClause → Option (ArenaStore × CoreExpr × Option Nat)
  | [] => none
  | CoreClause.default body :: _ => some (s, body, env)
  | CoreClause.con tag arity body :: rest =>
      match v with
      | ArenaVal.con cid =>
          match s.cons[cid]? with
          | some node =>
              if node.tag == tag && arity == node.fields.length then
                let (s', env') := envBind s node.fields env
                some (s', body, env')
              else dispatchArenaMatch s v env rest
          | none => none
      | _ => dispatchArenaMatch s v env rest

def stepArenaCEK (cprog : CoreProg) (s : ArenaStore) :
    ArenaState → Option (ArenaStore × ArenaState)
  | ArenaState.done _ => none
  | ArenaState.eval ce env k =>
      match ce with
      | CoreExpr.int n => some (s, ArenaState.ret (ArenaVal.int n) k)
      | CoreExpr.var idx =>
          match envLookup s env idx with
          | some v => some (s, ArenaState.ret v k)
          | none => none
      | CoreExpr.lam arity body =>
          let (s', cv) := mkClos s arity body env
          some (s', ArenaState.ret cv k)
      | CoreExpr.letE e1 e2 =>
          some (s, ArenaState.eval e1 env (ArenaFrame.letF e2 env :: k))
      | CoreExpr.matchE scr cls =>
          some (s, ArenaState.eval scr env (ArenaFrame.matchF cls env :: k))
      | CoreExpr.con tag args =>
          some (s, ArenaState.next (ArenaFrame.args (ArgsHead.con tag) [] args env :: k))
      | CoreExpr.prim op args =>
          some (s, ArenaState.next (ArenaFrame.args (ArgsHead.prim op) [] args env :: k))
      | CoreExpr.global g args =>
          some (s, ArenaState.next (ArenaFrame.args (ArgsHead.global g) [] args env :: k))
      | CoreExpr.call fn args =>
          some (s, ArenaState.next (ArenaFrame.args ArgsHead.call [] (fn :: args) env :: k))
      | CoreExpr.abort e1 e2 =>
          some (s, ArenaState.next (ArenaFrame.args ArgsHead.abort [] [e1, e2] env :: k))
  | ArenaState.next (ArenaFrame.args head doneRev (ce :: rest) env :: k) =>
      some (s, ArenaState.eval ce env (ArenaFrame.args head doneRev rest env :: k))
  | ArenaState.next (ArenaFrame.args head doneRev [] _ :: k) =>
      let avs := doneRev.reverse
      match head with
      | ArgsHead.con tag =>
          let (s', cv) := mkCon s tag avs
          some (s', ArenaState.ret cv k)
      | ArgsHead.prim op =>
          match arenaEvalPrim s op avs with
          | some (s', ArenaResult.val v) => some (s', ArenaState.ret v k)
          | some (s', ArenaResult.abort t p) => some (s', ArenaState.done (ArenaResult.abort t p))
          | none => none
      | ArgsHead.global g =>
          match cprog g with
          | some cg =>
              if cg.arity == avs.length then
                let (s', env') := envBind s avs none
                some (s', ArenaState.eval cg.body env' k)
              else none
          | none => none
      | ArgsHead.call =>
          match avs with
          | ArenaVal.clos cid :: argVals =>
              match s.closures[cid]? with
              | some cnode =>
                  if cnode.arity == argVals.length then
                    let (s', env') := envBind s argVals cnode.env
                    some (s', ArenaState.eval cnode.body env' k)
                  else none
              | none => none
          | _ => none
      | ArgsHead.abort =>
          match avs with
          | [tv, pv] => some (s, ArenaState.done (ArenaResult.abort tv pv))
          | _ => none
  | ArenaState.next _ => none
  | ArenaState.ret v [] =>
      some (s, ArenaState.done (ArenaResult.val v))
  | ArenaState.ret v (ArenaFrame.args head doneRev todo env :: k) =>
      some (s, ArenaState.next (ArenaFrame.args head (v :: doneRev) todo env :: k))
  | ArenaState.ret v (ArenaFrame.letF body env :: k) =>
      let (s', env') := envPush s v env
      some (s', ArenaState.eval body env' k)
  | ArenaState.ret v (ArenaFrame.matchF cls env :: k) =>
      match dispatchArenaMatch s v env cls with
      | some (s', body, env') => some (s', ArenaState.eval body env' k)
      | none => none

def runArenaCEK (cprog : CoreProg) :
    Nat → ArenaStore → ArenaState → Option (ArenaStore × ArenaResult)
  | 0, s, ArenaState.done r => some (s, r)
  | 0, _, _ => none
  | _ + 1, s, ArenaState.done r => some (s, r)
  | n + 1, s, st =>
      match stepArenaCEK cprog s st with
      | some (s', st') => runArenaCEK cprog n s' st'
      | none => none

-- Frame and State simulation invariants

inductive FrameSim (s : ArenaStore) : ArenaFrame → Frame → Prop where
  | args {head : ArgsHead} {adone : List ArenaVal} {done : List Val}
         {ctodo : List CoreExpr} {todo : List Expr}
         {aeid : Option Nat} {scope : List String} {env : Env} :
      DenotesValList s adone done →
      lowerExprList scope todo = some ctodo →
      DenotesEnvChain s aeid scope env →
      FrameSim s (ArenaFrame.args head adone ctodo aeid)
                 (Frame.args head done todo env)
  | letF {x : String} {cbody : CoreExpr} {body : Expr}
         {aeid : Option Nat} {scope : List String} {env : Env} :
      lowerExpr (x :: scope) body = some cbody →
      DenotesEnvChain s aeid scope env →
      FrameSim s (ArenaFrame.letF cbody aeid) (Frame.letF x body env)
  | matchF {ccls : List CoreClause} {cls : List Clause}
           {aeid : Option Nat} {scope : List String} {env : Env} :
      lowerClauseList scope cls = some ccls →
      DenotesEnvChain s aeid scope env →
      FrameSim s (ArenaFrame.matchF ccls aeid) (Frame.matchF cls env)

inductive KontSim (s : ArenaStore) : List ArenaFrame → List Frame → Prop where
  | nil : KontSim s [] []
  | cons {af : ArenaFrame} {f : Frame} {ak : List ArenaFrame} {k : List Frame} :
      FrameSim s af f → KontSim s ak k → KontSim s (af :: ak) (f :: k)

theorem frameSim_mono {s1 s2 : ArenaStore} (hext : StoreExt s1 s2) :
    ∀ {af : ArenaFrame} {f : Frame}, FrameSim s1 af f → FrameSim s2 af f
  | _, _, FrameSim.args hd ht he =>
      FrameSim.args (denotesValList_mono hext hd) ht (denotesEnvChain_mono hext he)
  | _, _, FrameSim.letF hb he =>
      FrameSim.letF hb (denotesEnvChain_mono hext he)
  | _, _, FrameSim.matchF hc he =>
      FrameSim.matchF hc (denotesEnvChain_mono hext he)

theorem kontSim_mono {s1 s2 : ArenaStore} (hext : StoreExt s1 s2) :
    ∀ {ak : List ArenaFrame} {k : List Frame}, KontSim s1 ak k → KontSim s2 ak k
  | _, _, KontSim.nil => KontSim.nil
  | _, _, KontSim.cons hf hk =>
      KontSim.cons (frameSim_mono hext hf) (kontSim_mono hext hk)

private theorem denotesValList_append {s : ArenaStore} :
    ∀ {as1 as2 : List ArenaVal} {vs1 vs2 : List Val},
      DenotesValList s as1 vs1 → DenotesValList s as2 vs2 →
      DenotesValList s (as1 ++ as2) (vs1 ++ vs2)
  | _, _, _, _, DenotesValList.nil, h2 => h2
  | _, _, _, _, DenotesValList.cons h hr, h2 =>
      DenotesValList.cons h (denotesValList_append hr h2)

private theorem denotesValList_reverse {s : ArenaStore} :
    ∀ {avs : List ArenaVal} {vs : List Val},
      DenotesValList s avs vs → DenotesValList s avs.reverse vs.reverse
  | _, _, DenotesValList.nil => DenotesValList.nil
  | _, _, DenotesValList.cons hv hr => by
      simp only [List.reverse_cons]
      exact denotesValList_append (denotesValList_reverse hr)
        (DenotesValList.cons hv DenotesValList.nil)

inductive StateSim (s : ArenaStore) : ArenaState → CEKState → Prop where
  | eval {ce : CoreExpr} {e : Expr} {aeid : Option Nat}
         {scope : List String} {env : Env} {ak : List ArenaFrame} {k : List Frame} :
      lowerExpr scope e = some ce →
      DenotesEnvChain s aeid scope env →
      KontSim s ak k →
      StateSim s (ArenaState.eval ce aeid ak) (CEKState.eval e env k [])
  | next {ak : List ArenaFrame} {k : List Frame} :
      KontSim s ak k →
      StateSim s (ArenaState.next ak) (CEKState.next k [])
  | ret {av : ArenaVal} {v : Val} {ak : List ArenaFrame} {k : List Frame} :
      DenotesVal s av v →
      KontSim s ak k →
      StateSim s (ArenaState.ret av ak) (CEKState.ret v k [])
  | doneVal {av : ArenaVal} {v : Val} :
      DenotesVal s av v →
      StateSim s (ArenaState.done (ArenaResult.val av)) (CEKState.done (Result.val v))
  | doneAbort {atag apay : ArenaVal} {t p : Val} :
      StateSim s (ArenaState.done (ArenaResult.abort atag apay))
               (CEKState.done (Result.abort t p))

private theorem dispatchArenaMatch_sound {s : ArenaStore} :
    ∀ {cls : List Clause} {ccls : List CoreClause}
      {av : ArenaVal} {v : Val} {aeid : Option Nat} {scope : List String} {env : Env}
      {s' : ArenaStore} {cbody : CoreExpr} {aeid' : Option Nat},
      lowerClauseList scope cls = some ccls →
      DenotesVal s av v →
      DenotesEnvChain s aeid scope env →
      dispatchArenaMatch s av aeid ccls = some (s', cbody, aeid') →
      ∃ body scope' env',
        StoreExt s s' ∧
        dispatchMatch v env cls = some (body, env') ∧
        lowerExpr scope' body = some cbody ∧
        DenotesEnvChain s' aeid' scope' env'
  | [], _, _, _, _, _, _, _, _, _, hlow, _, _, hd => by
      simp [lowerClauseList] at hlow; subst hlow; simp [dispatchArenaMatch] at hd
  | Clause.default body :: rest, _, av, v, aeid, scope, env, s', cbody, aeid', hlow, _, henv, hd => by
      simp only [lowerClauseList] at hlow
      cases h1 : lowerExpr scope body <;> cases h2 : lowerClauseList scope rest <;>
        simp [h1, h2] at hlow
      subst hlow
      simp [dispatchArenaMatch] at hd
      rcases hd with ⟨rfl, rfl, rfl⟩
      exact ⟨body, scope, env, storeExt_refl s, rfl, h1, henv⟩
  | Clause.con tag vars body :: rest, _, av, v, aeid, scope, env, s', cbody, aeid', hlow, hdv, henv, hd => by
      simp only [lowerClauseList] at hlow
      cases h1 : lowerExpr (vars ++ scope) body <;> cases h2 : lowerClauseList scope rest <;>
        simp [h1, h2] at hlow
      subst hlow
      cases hdv with
      | int _ =>
          simp only [dispatchArenaMatch, dispatchMatch] at hd ⊢
          exact dispatchArenaMatch_sound h2 (DenotesVal.int _) henv hd
      | clos _ _ _ _ _ _ hclu har hcl henvc =>
          simp only [dispatchArenaMatch, dispatchMatch] at hd ⊢
          exact dispatchArenaMatch_sound h2 (DenotesVal.clos _ _ _ _ _ _ hclu har hcl henvc) henv hd
      | con cid node vs hlu hfs hhc =>
          simp only [dispatchArenaMatch, hlu] at hd
          have hlen := denotesValList_length hfs
          by_cases hhit : (node.tag == tag && vars.length == node.fields.length) = true
          · simp only [hhit, ↓reduceIte] at hd
            rcases heb : envBind s node.fields aeid with ⟨s1, eid1⟩
            rw [heb] at hd; injection hd with hd'; rcases hd' with ⟨rfl, rfl, rfl⟩
            have hhit' : (node.tag == tag && vars.length == vs.length) = true := by
              rw [← hlen]; exact hhit
            simp only [Bool.and_eq_true, beq_iff_eq] at hhit
            have hbs := envBind_sound (params := vars) (hhit.2.trans hlen) hfs henv
            rw [heb] at hbs
            exact ⟨body, vars ++ scope, List.zip vars vs ++ env, hbs.1,
              by simp [dispatchMatch, hhit'], h1, hbs.2⟩
          · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hd
            have hhit' : (node.tag == tag && vars.length == vs.length) = false := by
              rw [← hlen]
              cases hb : (node.tag == tag && vars.length == node.fields.length) with
              | false => rfl
              | true => simp [hb] at hhit
            simp only [dispatchMatch, hhit', Bool.false_eq_true, ↓reduceIte]
            exact dispatchArenaMatch_sound h2 (DenotesVal.con cid node vs hlu hfs hhc) henv hd

/-- Single-step forward simulation: any non-aborting trajectory of `stepArenaCEK`
    either transitions to a `StateSim`-related `stepCEKPlain` state or finishes
    in `ArenaResult.abort` (which can never reach `ArenaResult.val`). -/
theorem stepArenaCEK_sim {prog : Prog} {cprog : CoreProg} (hprog : ProgLowered prog cprog)
    {s s' : ArenaStore} {ast ast' : ArenaState} {cst : CEKState}
    (hsim : StateSim s ast cst)
    (hstep : stepArenaCEK cprog s ast = some (s', ast')) :
    (∃ t p, ast' = ArenaState.done (ArenaResult.abort t p)) ∨
    (∃ cst', StoreExt s s' ∧ stepCEKPlain prog cst = some cst' ∧ StateSim s' ast' cst') := by
  cases hsim with
  | doneVal _ => simp [stepArenaCEK] at hstep
  | doneAbort => simp [stepArenaCEK] at hstep
  | eval hlow henv hk =>
      rename_i ce e aeid scope env ak k
      cases e with
      | int n =>
          simp [lowerExpr] at hlow; subst hlow
          simp [stepArenaCEK] at hstep; rcases hstep with ⟨rfl, rfl⟩
          exact Or.inr ⟨CEKState.ret (Val.int n) k [], storeExt_refl s, rfl,
            StateSim.ret (DenotesVal.int n) hk⟩
      | var x =>
          simp only [lowerExpr] at hlow
          cases hfi : findIdx scope x with
          | none => simp [hfi] at hlow
          | some idx =>
              simp [hfi] at hlow; subst hlow
              rcases envLookup_findIdx_sound henv hfi with ⟨av, v, hlu_a, hlu_e, hdv⟩
              simp [stepArenaCEK, hlu_a] at hstep; rcases hstep with ⟨rfl, rfl⟩
              exact Or.inr ⟨CEKState.ret v k [], storeExt_refl s,
                by simp [stepCEKPlain, stepCEK, hlu_e], StateSim.ret hdv hk⟩
      | lam ps body =>
          simp only [lowerExpr] at hlow
          cases hb : lowerExpr (ps ++ scope) body with
          | none => simp [hb] at hlow
          | some cb =>
              simp [hb] at hlow; subst hlow
              rcases hmc : mkClos s ps.length cb aeid with ⟨s1, cv⟩
              simp [stepArenaCEK, hmc] at hstep; rcases hstep with ⟨rfl, rfl⟩
              have hcs := mkClos_sound hb henv; rw [hmc] at hcs
              exact Or.inr ⟨CEKState.ret (Val.closure ps body env) k [], hcs.1, rfl,
                StateSim.ret hcs.2 (kontSim_mono hcs.1 hk)⟩
      | letE x e1 e2 =>
          simp only [lowerExpr] at hlow
          cases h1 : lowerExpr scope e1 <;> cases h2 : lowerExpr (x :: scope) e2 <;>
            simp [h1, h2] at hlow
          subst hlow
          simp [stepArenaCEK] at hstep; rcases hstep with ⟨rfl, rfl⟩
          exact Or.inr ⟨CEKState.eval e1 env (Frame.letF x e2 env :: k) [], storeExt_refl s, rfl,
            StateSim.eval h1 henv (KontSim.cons (FrameSim.letF h2 henv) hk)⟩
      | matchE scr cls =>
          simp only [lowerExpr] at hlow
          cases h1 : lowerExpr scope scr <;> cases h2 : lowerClauseList scope cls <;>
            simp [h1, h2] at hlow
          subst hlow
          simp [stepArenaCEK] at hstep; rcases hstep with ⟨rfl, rfl⟩
          exact Or.inr ⟨CEKState.eval scr env (Frame.matchF cls env :: k) [], storeExt_refl s, rfl,
            StateSim.eval h1 henv (KontSim.cons (FrameSim.matchF h2 henv) hk)⟩
      | con tag args =>
          simp only [lowerExpr] at hlow
          cases ha : lowerExprList scope args with
          | none => simp [ha] at hlow
          | some cas =>
              simp [ha] at hlow; subst hlow
              simp [stepArenaCEK] at hstep; rcases hstep with ⟨rfl, rfl⟩
              exact Or.inr ⟨CEKState.next (Frame.args (ArgsHead.con tag) [] args env :: k) [],
                storeExt_refl s, rfl,
                StateSim.next (KontSim.cons (FrameSim.args DenotesValList.nil ha henv) hk)⟩
      | prim op args =>
          simp only [lowerExpr] at hlow
          cases ha : lowerExprList scope args with
          | none => simp [ha] at hlow
          | some cas =>
              simp [ha] at hlow; subst hlow
              simp [stepArenaCEK] at hstep; rcases hstep with ⟨rfl, rfl⟩
              exact Or.inr ⟨CEKState.next (Frame.args (ArgsHead.prim op) [] args env :: k) [],
                storeExt_refl s, rfl,
                StateSim.next (KontSim.cons (FrameSim.args DenotesValList.nil ha henv) hk)⟩
      | global g args =>
          simp only [lowerExpr] at hlow
          cases ha : lowerExprList scope args with
          | none => simp [ha] at hlow
          | some cas =>
              simp [ha] at hlow; subst hlow
              simp [stepArenaCEK] at hstep; rcases hstep with ⟨rfl, rfl⟩
              exact Or.inr ⟨CEKState.next (Frame.args (ArgsHead.global g) [] args env :: k) [],
                storeExt_refl s, rfl,
                StateSim.next (KontSim.cons (FrameSim.args DenotesValList.nil ha henv) hk)⟩
      | call fn args =>
          simp only [lowerExpr] at hlow
          cases hf : lowerExpr scope fn with
          | none => simp [hf] at hlow
          | some cf =>
              cases ha : lowerExprList scope args with
              | none => simp [hf, ha] at hlow
              | some cas =>
                  simp [hf, ha] at hlow; subst hlow
                  simp [stepArenaCEK] at hstep; rcases hstep with ⟨rfl, rfl⟩
                  have hfa : lowerExprList scope (fn :: args) = some (cf :: cas) := by
                    simp [lowerExprList, hf, ha]
                  exact Or.inr ⟨CEKState.next (Frame.args ArgsHead.call [] (fn :: args) env :: k) [],
                    storeExt_refl s, rfl,
                    StateSim.next (KontSim.cons (FrameSim.args DenotesValList.nil hfa henv) hk)⟩
      | abort e1 e2 =>
          simp only [lowerExpr] at hlow
          cases h1 : lowerExpr scope e1 with
          | none => simp [h1] at hlow
          | some c1 =>
              cases h2 : lowerExpr scope e2 with
              | none => simp [h1, h2] at hlow
              | some c2 =>
                  simp [h1, h2] at hlow; subst hlow
                  simp [stepArenaCEK] at hstep; rcases hstep with ⟨rfl, rfl⟩
                  have h12 : lowerExprList scope [e1, e2] = some [c1, c2] := by
                    simp [lowerExprList, h1, h2]
                  exact Or.inr ⟨CEKState.next (Frame.args ArgsHead.abort [] [e1, e2] env :: k) [],
                    storeExt_refl s, rfl,
                    StateSim.next (KontSim.cons (FrameSim.args DenotesValList.nil h12 henv) hk)⟩
  | next hk =>
      cases hk with
      | nil => simp [stepArenaCEK] at hstep
      | cons hf hkrest =>
          cases hf with
          | letF _ _ => simp [stepArenaCEK] at hstep
          | matchF _ _ => simp [stepArenaCEK] at hstep
          | args hdone htodo henv =>
              rename_i akrest krest head adone done ctodo todo aeid scope env
              cases todo with
              | cons e0 restTodo =>
                  unfold lowerExprList at htodo
                  cases he0 : lowerExpr scope e0 with
                  | none => simp [he0] at htodo
                  | some ce0 =>
                      cases hrt : lowerExprList scope restTodo with
                      | none => simp [he0, hrt] at htodo
                      | some crt =>
                          simp [he0, hrt] at htodo; subst htodo
                          simp [stepArenaCEK] at hstep; rcases hstep with ⟨rfl, rfl⟩
                          exact Or.inr ⟨CEKState.eval e0 env (Frame.args head done restTodo env :: krest) [],
                            storeExt_refl s, by cases head <;> rfl,
                            StateSim.eval he0 henv (KontSim.cons (FrameSim.args hdone hrt henv) hkrest)⟩
              | nil =>
                  unfold lowerExprList at htodo
                  injection htodo with hct; subst hct
                  have hrev := denotesValList_reverse hdone
                  have hlen := denotesValList_length hrev
                  cases head with
                  | con tag =>
                      rcases hmc : mkCon s tag adone.reverse with ⟨s1, cv⟩
                      simp [stepArenaCEK, hmc] at hstep; rcases hstep with ⟨rfl, rfl⟩
                      have hcs := mkCon_sound (tag := tag) hrev; rw [hmc] at hcs
                      exact Or.inr ⟨CEKState.ret (Val.con tag done.reverse) krest [], hcs.1, rfl,
                        StateSim.ret hcs.2 (kontSim_mono hcs.1 hkrest)⟩
                  | prim op =>
                      simp only [stepArenaCEK] at hstep
                      cases hp : arenaEvalPrim s op adone.reverse with
                      | none => simp [hp] at hstep
                      | some pair =>
                          rcases pair with ⟨s1, ar⟩
                          cases ar with
                          | abort t p =>
                              simp [hp] at hstep; rcases hstep with ⟨rfl, rfl⟩
                              exact Or.inl ⟨t, p, rfl⟩
                          | val av =>
                              simp [hp] at hstep; rcases hstep with ⟨rfl, rfl⟩
                              rcases arenaEvalPrim_val_sound hrev hp with ⟨v, hext, hdv, hep⟩
                              exact Or.inr ⟨CEKState.ret v krest [], hext,
                                by simp [stepCEKPlain, stepCEK, hep],
                                StateSim.ret hdv (kontSim_mono hext hkrest)⟩
                  | global g =>
                      dsimp only [stepArenaCEK] at hstep
                      cases hcg : cprog g with
                      | none => rw [hcg] at hstep; cases hstep
                      | some cg =>
                          rw [hcg] at hstep; dsimp only at hstep
                          rcases hprog g cg hcg with ⟨d, hlu, har, _, hlowd⟩
                          by_cases har_ok : (cg.arity == adone.reverse.length) = true
                          · simp only [har_ok, ↓reduceIte] at hstep
                            rcases heb : envBind s adone.reverse none with ⟨s1, eid1⟩
                            rw [heb] at hstep; injection hstep with hstep'
                            rcases hstep' with ⟨rfl, rfl⟩
                            have har_d : (d.params.length == done.reverse.length) = true := by
                              rw [← hlen, ← har]; exact har_ok
                            simp only [beq_iff_eq] at har_d
                            have hbs := envBind_sound (params := d.params) (scope := []) (env := [])
                              har_d hrev DenotesEnvChain.nil
                            rw [heb] at hbs
                            simp only [List.append_nil] at hbs
                            exact Or.inr ⟨CEKState.eval d.body (List.zip d.params done.reverse) krest [],
                              hbs.1, by simp [stepCEKPlain, hlu, har_d],
                              StateSim.eval (by simpa using hlowd) hbs.2 (kontSim_mono hbs.1 hkrest)⟩
                          · simp only [har_ok, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
                  | call =>
                      dsimp only [stepArenaCEK] at hstep
                      generalize had : adone.reverse = avs at hstep hrev
                      generalize hvd : done.reverse = dvs at hrev
                      cases hrev with
                      | nil => simp at hstep
                      | cons hfv hargVals =>
                          cases hfv with
                          | int _ => simp at hstep
                          | con _ _ _ _ _ _ => simp at hstep
                          | clos cid cnode ps body cscope cenv hclu har hlowb henvc =>
                              rename_i aargs dargs
                              simp only [hclu] at hstep
                              have hlen_args := denotesValList_length hargVals
                              by_cases har_ok : (cnode.arity == aargs.length) = true
                              · simp only [har_ok, ↓reduceIte] at hstep
                                rcases heb : envBind s aargs cnode.env with ⟨s1, eid1⟩
                                rw [heb] at hstep; injection hstep with hstep'
                                rcases hstep' with ⟨rfl, rfl⟩
                                have har_ps : (ps.length == dargs.length) = true := by
                                  rw [← hlen_args, ← har]; exact har_ok
                                simp only [beq_iff_eq] at har_ps
                                have hbs := envBind_sound (params := ps) har_ps hargVals henvc
                                rw [heb] at hbs
                                exact Or.inr ⟨CEKState.eval body (List.zip ps dargs ++ cenv) krest [],
                                  hbs.1, by simp [stepCEKPlain, stepCEK, hvd, har_ps],
                                  StateSim.eval hlowb hbs.2 (kontSim_mono hbs.1 hkrest)⟩
                              · simp [har_ok] at hstep
                  | abort =>
                      dsimp only [stepArenaCEK] at hstep
                      generalize had : adone.reverse = avs at hstep hrev
                      generalize hvd : done.reverse = dvs at hrev
                      cases hrev with
                      | nil => simp at hstep
                      | cons h1 hr1 =>
                          cases hr1 with
                          | nil => simp at hstep
                          | cons h2 hr2 =>
                              cases hr2 with
                              | cons _ _ => simp at hstep
                              | nil =>
                                  simp at hstep; rcases hstep with ⟨rfl, rfl⟩
                                  exact Or.inl ⟨_, _, rfl⟩
  | ret hdv hk =>
      rename_i av0 v0 ak0 k0
      cases hk with
      | nil =>
          simp [stepArenaCEK] at hstep; rcases hstep with ⟨rfl, rfl⟩
          exact Or.inr ⟨CEKState.done (Result.val v0), storeExt_refl s, rfl, StateSim.doneVal hdv⟩
      | cons hf hkrest =>
          rename_i af0 f0 akrest krest
          cases hf with
          | args hdone htodo henv =>
              simp [stepArenaCEK] at hstep; rcases hstep with ⟨rfl, rfl⟩
              exact Or.inr ⟨CEKState.next (Frame.args _ (v0 :: _) _ _ :: krest) [],
                storeExt_refl s, rfl,
                StateSim.next (KontSim.cons (FrameSim.args (DenotesValList.cons hdv hdone) htodo henv) hkrest)⟩
          | letF hlowb henv =>
              rename_i x cbody body aeid scope env
              rcases hep : envPush s av0 aeid with ⟨s1, eid1⟩
              dsimp only [stepArenaCEK] at hstep
              rw [hep] at hstep; injection hstep with hstep'; rcases hstep' with ⟨rfl, rfl⟩
              have hps := envPush_sound (x := x) hdv henv; rw [hep] at hps
              exact Or.inr ⟨CEKState.eval body ((x, v0) :: env) krest [],
                hps.1, rfl, StateSim.eval hlowb hps.2 (kontSim_mono hps.1 hkrest)⟩
          | matchF hlowc henv =>
              rename_i ccls cls aeid scope env
              dsimp only [stepArenaCEK] at hstep
              cases hd : dispatchArenaMatch s av0 aeid ccls with
              | none => rw [hd] at hstep; cases hstep
              | some triple =>
                  rcases triple with ⟨s1, cb, eid1⟩
                  rw [hd] at hstep; injection hstep with hstep'; rcases hstep' with ⟨rfl, rfl⟩
                  rcases dispatchArenaMatch_sound hlowc hdv henv hd with
                    ⟨body, scope', env', hext, hdm, hlowb, henv'⟩
                  exact Or.inr ⟨CEKState.eval body env' krest [],
                    hext, by simp [stepCEKPlain, stepCEK, hdm],
                    StateSim.eval hlowb henv' (kontSim_mono hext hkrest)⟩

/-- **Multi-step Flat-Arena CEK Refinement (`runArenaCEK_refines_cek`):**
    Whenever the flat index-arena de Bruijn machine `runArenaCEK` terminates with
    `ArenaResult.val av`, `runCEKPlain` terminates in the same step budget with
    `Result.val v` for a semantic value `v` denoted by `av` in `sFinal`. -/
theorem runArenaCEK_refines_cek {prog : Prog} {cprog : CoreProg} (hprog : ProgLowered prog cprog) :
    ∀ (n : Nat) {s sFinal : ArenaStore} {ast : ArenaState} {cst : CEKState} {av : ArenaVal},
      StateSim s ast cst →
      runArenaCEK cprog n s ast = some (sFinal, ArenaResult.val av) →
      ∃ v, StoreExt s sFinal ∧ DenotesVal sFinal av v ∧ runCEKPlain prog n cst = some (Result.val v)
  | 0, s, sFinal, ast, cst, av, hsim, hrun => by
      cases hsim with
      | doneVal hdv =>
          simp [runArenaCEK] at hrun; rcases hrun with ⟨rfl, rfl⟩
          exact ⟨_, storeExt_refl s, hdv, rfl⟩
      | doneAbort => simp [runArenaCEK] at hrun
      | eval _ _ _ => simp [runArenaCEK] at hrun
      | next _ => simp [runArenaCEK] at hrun
      | ret _ _ => simp [runArenaCEK] at hrun
  | n + 1, s, sFinal, ast, cst, av, hsim, hrun => by
      cases ast with
      | done ar =>
          cases hsim with
          | doneVal hdv =>
              simp [runArenaCEK] at hrun; rcases hrun with ⟨rfl, rfl⟩
              exact ⟨_, storeExt_refl s, hdv, rfl⟩
          | doneAbort => simp [runArenaCEK] at hrun
      | eval ce aeid ak =>
          simp only [runArenaCEK] at hrun
          cases hst : stepArenaCEK cprog s (ArenaState.eval ce aeid ak) with
          | none => simp [hst] at hrun
          | some pair =>
              rcases pair with ⟨s1, ast1⟩
              simp only [hst] at hrun
              rcases stepArenaCEK_sim hprog hsim hst with ⟨t, p, hab⟩ | ⟨cst1, hext1, hcst, hsim1⟩
              · subst hab; cases n <;> simp [runArenaCEK] at hrun
              · rcases runArenaCEK_refines_cek hprog n hsim1 hrun with ⟨v, hext2, hdv, hcrun⟩
                cases hsim with
                | eval _ _ _ =>
                    exact ⟨v, storeExt_trans hext1 hext2, hdv, by simp [runCEKPlain, hcst, hcrun]⟩
      | next ak =>
          simp only [runArenaCEK] at hrun
          cases hst : stepArenaCEK cprog s (ArenaState.next ak) with
          | none => simp [hst] at hrun
          | some pair =>
              rcases pair with ⟨s1, ast1⟩
              simp only [hst] at hrun
              rcases stepArenaCEK_sim hprog hsim hst with ⟨t, p, hab⟩ | ⟨cst1, hext1, hcst, hsim1⟩
              · subst hab; cases n <;> simp [runArenaCEK] at hrun
              · rcases runArenaCEK_refines_cek hprog n hsim1 hrun with ⟨v, hext2, hdv, hcrun⟩
                cases hsim with
                | next _ =>
                    exact ⟨v, storeExt_trans hext1 hext2, hdv, by simp [runCEKPlain, hcst, hcrun]⟩
      | ret av0 ak =>
          simp only [runArenaCEK] at hrun
          cases hst : stepArenaCEK cprog s (ArenaState.ret av0 ak) with
          | none => simp [hst] at hrun
          | some pair =>
              rcases pair with ⟨s1, ast1⟩
              simp only [hst] at hrun
              rcases stepArenaCEK_sim hprog hsim hst with ⟨t, p, hab⟩ | ⟨cst1, hext1, hcst, hsim1⟩
              · subst hab; cases n <;> simp [runArenaCEK] at hrun
              · rcases runArenaCEK_refines_cek hprog n hsim1 hrun with ⟨v, hext2, hdv, hcrun⟩
                cases hsim with
                | ret _ _ =>
                    exact ⟨v, storeExt_trans hext1 hext2, hdv, by simp [runCEKPlain, hcst, hcrun]⟩

-- =========================================================================
-- 6. End-to-End Composition with Concrete `DeclTTBridge` (`OP-5`)
-- =========================================================================

/-- Concrete end-to-end `defeq` soundness for the flat index-arena Rust CEK model. -/
theorem O_INT_1_rust_arena_defeq_sound
    {cprog : CoreProg} (hprog : ProgLowered prog cprog)
    {n : Nat} {s0 sFinal : ArenaStore} {cbody : CoreExpr} {aeid : Option Nat}
    {E Δ : Val} {Γ : CtxData} {a b : Val} {av : ArenaVal}
    (hS : NonNegVal (mkScope E Δ Γ)) (ha : NonNegVal a) (hb : NonNegVal b)
    (hlow : lowerExpr ["s", "a", "b"] fn_defeq.body = some cbody)
    (henv : DenotesEnvChain s0 aeid ["s", "a", "b"] [("s", mkScope E Δ Γ), ("a", a), ("b", b)])
    (hrun : runArenaCEK cprog n s0 (ArenaState.eval cbody aeid []) =
            some (sFinal, ArenaResult.val av))
    (htrue : DenotesVal sFinal av (Val.con "True" [])) :
    DeclDefEq E Δ Γ a b := by
  have hsim0 : StateSim s0 (ArenaState.eval cbody aeid [])
      (CEKState.eval fn_defeq.body [("s", mkScope E Δ Γ), ("a", a), ("b", b)] [] []) :=
    StateSim.eval hlow henv KontSim.nil
  rcases runArenaCEK_refines_cek hprog n hsim0 hrun with ⟨v, _, hdv, hcrun⟩
  have hveq : v = Val.con "True" [] :=
    denotesVal_noClosure_unique (by simp [hasClosure]) htrue hdv |>.symm
  subst hveq
  exact O_INT_1_concrete_defeq_cek_sound hS ha hb hcrun

/-- Concrete end-to-end `infer` soundness for the flat index-arena Rust CEK model. -/
theorem O_INT_1_rust_arena_infer_sound
    {cprog : CoreProg} (hprog : ProgLowered prog cprog)
    {n : Nat} {s0 sFinal : ArenaStore} {cbody : CoreExpr} {aeid : Option Nat}
    {E Δ : Val} {Γ : CtxData} {e : Val} {av : ArenaVal}
    (hS : NonNegVal (mkScope E Δ Γ)) (he : NonNegVal e)
    (hlow : lowerExpr ["s", "e"] fn_infer.body = some cbody)
    (henv : DenotesEnvChain s0 aeid ["s", "e"] [("s", mkScope E Δ Γ), ("e", e)])
    (hrun : runArenaCEK cprog n s0 (ArenaState.eval cbody aeid []) =
            some (sFinal, ArenaResult.val av)) :
    ∃ T, DenotesVal sFinal av T ∧ DeclHasType E Δ Γ e T := by
  have hsim0 : StateSim s0 (ArenaState.eval cbody aeid [])
      (CEKState.eval fn_infer.body [("s", mkScope E Δ Γ), ("e", e)] [] []) :=
    StateSim.eval hlow henv KontSim.nil
  rcases runArenaCEK_refines_cek hprog n hsim0 hrun with ⟨T, _, hdv, hcrun⟩
  exact ⟨T, hdv, O_INT_1_concrete_infer_cek_sound hS he hcrun⟩

end Lean4Lisp.Proofs.O_INT_1_Rust
