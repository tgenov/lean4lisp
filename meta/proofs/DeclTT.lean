-- meta/proofs/DeclTT.lean -- Concrete, independently specified declarative
-- Lean 4 type theory (`SPECIFICATION.md §4–§6`) over `KC.Val` terms.
--
-- DESIGN GUARANTEE (Finding 1):
--   This file imports ONLY `KCBase` (for the `KC.Val` value representation)
--   and makes ZERO references to `KC.Eval`, `KC.Prog`, `KC.Expr`, or any
--   exported `fn_*` kernel AST. Every typing, conversion, and reduction rule
--   (`DeclHasType`, `DeclDefEq`, `DeclReduces`) is stated directly as a pure
--   mathematical inference rule over `Val`.

import KCBase

namespace Lean4Lisp.Proofs.DeclTT

open KC

/-! ### 1. Local Contexts and List Utilities (pure mathematical definitions) -/

/-- Encode a Lean `List Val` as a KC `Cons`/`Nil` list value. -/
def encodeValList : List Val → Val
  | []      => Val.con "Nil" []
  | v :: vs => Val.con "Cons" [v, encodeValList vs]

/-- Semantic representation of a local context `Γ` (ENC-4).
    `entries` is stored newest-first, so entry at de Bruijn level `k` (`0 ≤ k < depth`)
    sits at index `(depth - 1 - k).toNat`. -/
structure CtxData where
  depth   : Int
  entries : List Val

def CtxData.push (Γ : CtxData) (entry : Val) : CtxData :=
  { depth := Γ.depth + 1, entries := entry :: Γ.entries }

def CtxData.lookup (Γ : CtxData) (k : Int) : Option Val :=
  if 0 ≤ k ∧ k < Γ.depth then
    Γ.entries[(Γ.depth - 1 - k).toNat]?
  else
    none

/-- Prefix relation between contexts: `Γ'` is obtained from `Γ` by dropping
    the `n` newest entries (as in `scope-truncate`, ADR-036). -/
def CtxPrefix (Γ' Γ : CtxData) : Prop :=
  Γ' = Γ ∨ ∃ n : Nat, Γ'.entries = Γ.entries.drop n ∧ Γ'.depth + (n : Int) = Γ.depth

/-- Left-associated application of `args` to `head`. -/
def applyArgs : Val → List Val → Val
  | h, []      => h
  | h, a :: as => applyArgs (Val.con "App" [h, a]) as

/-- Exact specification of KC's `take` on `Int` counts. -/
def takeList (k : Int) (xs : List Val) : List Val :=
  if k < 0 then xs else xs.take k.toNat

/-- Exact specification of KC's `drop` on `Int` counts. -/
def dropList (k : Int) (xs : List Val) : List Val :=
  if k < 0 then [] else xs.drop k.toNat

/-! ### 2. Literal Non-Negativity Invariant (`ENC-1`) -/

/-- A `Cons`/`Nil` list of non-negative integer codepoints (for `StrLit`). -/
inductive NonNegIntList : Val → Prop where
  | nil : NonNegIntList (Val.con "Nil" [])
  | cons (c : Nat) (rest : Val) :
      NonNegIntList rest →
      NonNegIntList (Val.con "Cons" [Val.int ↑c, rest])

/-- `ENC-1` literal well-formedness on `Val`:
    every `NatLit` holds a natural number `Val.int ↑n` (`n : Nat`), and
    every `StrLit` / `ByteArrayLit` holds a `Cons`/`Nil` list of non-negative integers. -/
inductive NonNegVal : Val → Prop where
  | int (n : Int) : NonNegVal (Val.int n)
  | natLit (n : Nat) : NonNegVal (Val.con "NatLit" [Val.int ↑n])
  | strLit (cs : Val) : NonNegIntList cs → NonNegVal (Val.con "StrLit" [cs])
  | byteArrayLit (bs : Val) : NonNegIntList bs → NonNegVal (Val.con "ByteArrayLit" [bs])
  | con (tag : String) (args : List Val) :
      tag ≠ "NatLit" → tag ≠ "StrLit" → tag ≠ "ByteArrayLit" →
      (∀ v ∈ args, NonNegVal v) →
      NonNegVal (Val.con tag args)

/-- Every local entry in `Γ` satisfies `NonNegVal`. -/
def NonNegCtx (Γ : CtxData) : Prop :=
  ∀ v ∈ Γ.entries, NonNegVal v

theorem nonNegIntList_nonNegVal {cs : Val} (h : NonNegIntList cs) : NonNegVal cs := by
  induction h with
  | nil => exact NonNegVal.con "Nil" [] (by decide) (by decide) (by decide) (fun _ hm => by cases hm)
  | cons c rest _ ih =>
    refine NonNegVal.con "Cons" [Val.int ↑c, rest] (by decide) (by decide) (by decide) ?_
    intro v hv
    cases hv with
    | head => exact NonNegVal.int _
    | tail _ hv' => cases hv' with | head => exact ih | tail _ h0 => cases h0

theorem nonNegVal_con_mem {tag : String} {args : List Val}
    (h : NonNegVal (Val.con tag args)) {v : Val} (hv : v ∈ args) : NonNegVal v := by
  cases h with
  | natLit n =>
    cases hv with
    | head => exact NonNegVal.int _
    | tail _ h0 => cases h0
  | strLit cs hcs =>
    cases hv with
    | head => exact nonNegIntList_nonNegVal hcs
    | tail _ h0 => cases h0
  | byteArrayLit bs hbs =>
    cases hv with
    | head => exact nonNegIntList_nonNegVal hbs
    | tail _ h0 => cases h0
  | con _ _ _ _ _ hall => exact hall v hv

theorem nonNegVal_natLit_inv {n : Val} (h : NonNegVal (Val.con "NatLit" [n])) :
    ∃ k : Nat, n = Val.int ↑k := by
  generalize heq : Val.con "NatLit" [n] = v at h
  cases h with
  | int => simp at heq
  | natLit k => injection heq with _ hargs; injection hargs with hn _; exact ⟨k, hn⟩
  | strLit => simp at heq
  | byteArrayLit => simp at heq
  | con tag _ hne => injection heq with ht _; exact absurd ht.symm hne

theorem nonNegVal_strLit_inv {cs : Val} (h : NonNegVal (Val.con "StrLit" [cs])) :
    NonNegIntList cs := by
  generalize heq : Val.con "StrLit" [cs] = v at h
  cases h with
  | int => simp at heq
  | natLit => simp at heq
  | strLit cs' hcs => injection heq with _ hargs; injection hargs with hcs' _; exact hcs' ▸ hcs
  | byteArrayLit => simp at heq
  | con tag _ _ hne => injection heq with ht _; exact absurd ht.symm hne

theorem nonNegVal_byteArrayLit_inv {bs : Val} (h : NonNegVal (Val.con "ByteArrayLit" [bs])) :
    NonNegIntList bs := by
  generalize heq : Val.con "ByteArrayLit" [bs] = v at h
  cases h with
  | int => simp at heq
  | natLit => simp at heq
  | strLit => simp at heq
  | byteArrayLit bs' hbs => injection heq with _ hargs; injection hargs with hbs' _; exact hbs' ▸ hbs
  | con tag _ _ _ hne => injection heq with ht _; exact absurd ht.symm hne

theorem nonNegIntList_to_list {cs : Val} (h : NonNegIntList cs) :
    ∃ ks : List Nat, cs = encodeValList (ks.map (fun k : Nat => Val.int ↑k)) := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons c rest _ ih =>
    rcases ih with ⟨ks, rfl⟩
    exact ⟨c :: ks, rfl⟩

theorem nonNegVal_encodeValList_of_all {xs : List Val} (h : ∀ v ∈ xs, NonNegVal v) :
    NonNegVal (encodeValList xs) := by
  induction xs with
  | nil => exact NonNegVal.con "Nil" [] (by decide) (by decide) (by decide) (fun _ hm => by cases hm)
  | cons x rest ih =>
    refine NonNegVal.con "Cons" [x, encodeValList rest] (by decide) (by decide) (by decide) ?_
    intro v hv
    cases hv with
    | head => exact h x (List.Mem.head _)
    | tail _ hv' =>
      cases hv' with
      | head => exact ih (fun y hy => h y (List.Mem.tail _ hy))
      | tail _ h0 => cases h0

theorem nonNegVal_applyArgs {f : Val} {args : List Val}
    (hf : NonNegVal f) (ha : ∀ a ∈ args, NonNegVal a) :
    NonNegVal (applyArgs f args) := by
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    apply ih
    · refine NonNegVal.con "App" [f, a] (by decide) (by decide) (by decide) ?_
      intro v hv
      cases hv with
      | head => exact hf
      | tail _ hv' =>
        cases hv' with
        | head => exact ha a (List.Mem.head _)
        | tail _ h0 => cases h0
    · exact fun x hx => ha x (List.Mem.tail _ hx)

theorem nonNegVal_applyArgs_inv {f : Val} {args : List Val}
    (h : NonNegVal (applyArgs f args)) :
    NonNegVal f ∧ ∀ a ∈ args, NonNegVal a := by
  induction args generalizing f with
  | nil => exact ⟨h, fun _ hm => by cases hm⟩
  | cons a rest ih =>
    rcases ih h with ⟨hfa, hrest⟩
    have hf : NonNegVal f := nonNegVal_con_mem hfa (List.Mem.head _)
    have ha : NonNegVal a := nonNegVal_con_mem hfa (List.Mem.tail _ (List.Mem.head _))
    refine ⟨hf, fun x hx => ?_⟩
    cases hx with
    | head => exact ha
    | tail _ hx' => exact hrest x hx'

theorem nonNegVal_mkScope {E Δ : Val} {Γ : CtxData}
    (hE : NonNegVal E) (hΔ : NonNegVal Δ) (hΓ : NonNegCtx Γ) :
    NonNegVal (Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]]) := by
  refine NonNegVal.con "Scope" _ (by decide) (by decide) (by decide) ?_
  intro v hv
  cases hv with
  | head => exact hE
  | tail _ hv1 =>
    cases hv1 with
    | head => exact hΔ
    | tail _ hv2 =>
      cases hv2 with
      | head =>
        refine NonNegVal.con "Ctx" _ (by decide) (by decide) (by decide) ?_
        intro u hu
        cases hu with
        | head => exact NonNegVal.int _
        | tail _ hu1 =>
          cases hu1 with
          | head => exact nonNegVal_encodeValList_of_all hΓ
          | tail _ h0 => cases h0
      | tail _ h0 => cases h0

theorem nonNegVal_scope_parts {E Δ : Val} {Γ : CtxData}
    (hs : NonNegVal (Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]])) :
    NonNegVal E ∧ NonNegVal Δ ∧ NonNegCtx Γ := by
  have hE : NonNegVal E := nonNegVal_con_mem hs (List.Mem.head _)
  have hΔ : NonNegVal Δ := nonNegVal_con_mem hs (List.Mem.tail _ (List.Mem.head _))
  have hctx : NonNegVal (Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]) :=
    nonNegVal_con_mem hs (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hent : NonNegVal (encodeValList Γ.entries) :=
    nonNegVal_con_mem hctx (List.Mem.tail _ (List.Mem.head _))
  have hΓ : ∀ xs : List Val, NonNegVal (encodeValList xs) → ∀ v ∈ xs, NonNegVal v := by
    intro xs hxs
    induction xs with
    | nil => intro _ hm; cases hm
    | cons x rest ih =>
      intro v hv
      cases hv with
      | head => exact nonNegVal_con_mem hxs (List.Mem.head _)
      | tail _ hv' => exact ih (nonNegVal_con_mem hxs (List.Mem.tail _ (List.Mem.head _))) v hv'
  exact ⟨hE, hΔ, hΓ Γ.entries hent⟩

theorem nonNegVal_scope_push {E Δ : Val} {Γ : CtxData} {entry : Val}
    (hs : NonNegVal (Val.con "Scope" [E, Δ, Val.con "Ctx" [Val.int Γ.depth, encodeValList Γ.entries]]))
    (he : NonNegVal entry) :
    NonNegVal (Val.con "Scope" [E, Δ, Val.con "Ctx"
      [Val.int (Γ.push entry).depth, encodeValList (Γ.push entry).entries]]) := by
  rcases nonNegVal_scope_parts hs with ⟨hE, hΔ, hΓ⟩
  refine nonNegVal_mkScope hE hΔ ?_
  intro v hv
  cases hv with
  | head => exact he
  | tail _ hv' => exact hΓ v hv'

/-! ### 3. Pure Mathematical List, Substitution, Level, and Environment Relations -/

/-- List membership in a `Cons`/`Nil` list. -/
inductive DeclMember (x : Val) : Val → Prop where
  | head (rest : Val) : DeclMember x (Val.con "Cons" [x, rest])
  | tail (y rest : Val) : DeclMember x rest → DeclMember x (Val.con "Cons" [y, rest])

/-- Zipping two `Cons`/`Nil` lists of equal length into a list of `(MkPair x y)`. -/
inductive DeclZipPairs : Val → Val → Val → Prop where
  | nil : DeclZipPairs (Val.con "Nil" []) (Val.con "Nil" []) (Val.con "Nil" [])
  | cons (x xs y ys zs : Val) :
      DeclZipPairs xs ys zs →
      DeclZipPairs (Val.con "Cons" [x, xs]) (Val.con "Cons" [y, ys])
        (Val.con "Cons" [Val.con "MkPair" [x, y], zs])

/-- Association-list lookup in a `Cons`/`Nil` list of `(MkPair k v)`. -/
inductive DeclLookupAssoc (k : Val) : Val → Option Val → Prop where
  | nil : DeclLookupAssoc k (Val.con "Nil" []) none
  | hit (v rest : Val) :
      DeclLookupAssoc k (Val.con "Cons" [Val.con "MkPair" [k, v], rest]) (some v)
  | miss (k' v rest : Val) (res : Option Val) :
      k ≠ k' →
      DeclLookupAssoc k rest res →
      DeclLookupAssoc k (Val.con "Cons" [Val.con "MkPair" [k', v], rest]) res

/-- Projection list `[Proj sname i e, ..., Proj sname (n - 1) e]` for `i ≤ n`. -/
inductive DeclProjList (sname e : Val) : Int → Int → List Val → Prop where
  | done (i n : Int) : ¬ (i < n) → DeclProjList sname e i n []
  | step (i n : Int) (rest : List Val) :
      i < n →
      DeclProjList sname e (i + 1) n rest →
      DeclProjList sname e i n (Val.con "Proj" [sname, Val.int i, e] :: rest)

/-- Recursor rule lookup in a `Cons`/`Nil` list of `(Rule ctor nf rhs)`. -/
inductive DeclFindRule (cn : Val) : Val → Option Val → Prop where
  | nil : DeclFindRule cn (Val.con "Nil" []) none
  | hit (nf rhs rest : Val) :
      DeclFindRule cn
        (Val.con "Cons" [Val.con "Rule" [cn, nf, rhs], rest])
        (some (Val.con "Rule" [cn, nf, rhs]))
  | miss (ctor nf rhs rest : Val) (res : Option Val) :
      ctor ≠ cn →
      DeclFindRule cn rest res →
      DeclFindRule cn (Val.con "Cons" [Val.con "Rule" [ctor, nf, rhs], rest]) res

/-! #### 3a. Locally Nameless Substitution & Binding (SPEC §2.4) -/

/-- `DeclBvarsBelow e off b`: `b = true` iff every loose `(BVar i)` in `e` has `i < off`. -/
inductive DeclBvarsBelow : Val → Int → Bool → Prop where
  | bvar (i off : Int) :
      DeclBvarsBelow (Val.con "BVar" [Val.int i]) off (decide (i < off))
  | app (f a : Val) (off : Int) (bf ba : Bool) :
      DeclBvarsBelow f off bf → DeclBvarsBelow a off ba →
      DeclBvarsBelow (Val.con "App" [f, a]) off (bf && ba)
  | lam (d b : Val) (off : Int) (bd bb : Bool) :
      DeclBvarsBelow d off bd → DeclBvarsBelow b (off + 1) bb →
      DeclBvarsBelow (Val.con "Lam" [d, b]) off (bd && bb)
  | pi (d b : Val) (off : Int) (bd bb : Bool) :
      DeclBvarsBelow d off bd → DeclBvarsBelow b (off + 1) bb →
      DeclBvarsBelow (Val.con "Pi" [d, b]) off (bd && bb)
  | letE (t v b : Val) (off : Int) (bt bv bb : Bool) :
      DeclBvarsBelow t off bt → DeclBvarsBelow v off bv → DeclBvarsBelow b (off + 1) bb →
      DeclBvarsBelow (Val.con "Let" [t, v, b]) off (bt && (bv && bb))
  | proj (sn i x : Val) (off : Int) (bx : Bool) :
      DeclBvarsBelow x off bx →
      DeclBvarsBelow (Val.con "Proj" [sn, i, x]) off bx
  | other (e : Val) (off : Int) :
      (∀ i, e ≠ Val.con "BVar" [i]) →
      (∀ f a, e ≠ Val.con "App" [f, a]) →
      (∀ d b, e ≠ Val.con "Lam" [d, b]) →
      (∀ d b, e ≠ Val.con "Pi" [d, b]) →
      (∀ t v b, e ≠ Val.con "Let" [t, v, b]) →
      (∀ sn i x, e ≠ Val.con "Proj" [sn, i, x]) →
      DeclBvarsBelow e off true

/-- `DeclInstantiateAt e v off res`: capture-avoiding substitution of closed `v`
    for `(BVar off)` in `e`, lowering `(BVar i)` (`i > off`) by 1. -/
inductive DeclInstantiateAt (v : Val) : Val → Int → Val → Prop where
  | bvarsBelow (e : Val) (off : Int) :
      DeclBvarsBelow e off true →
      DeclInstantiateAt v e off e
  | bvarEq (off : Int) :
      DeclInstantiateAt v (Val.con "BVar" [Val.int off]) off v
  | bvarGt (i off : Int) :
      off < i →
      DeclInstantiateAt v (Val.con "BVar" [Val.int i]) off (Val.con "BVar" [Val.int (i - 1)])
  | bvarLt (i off : Int) :
      i < off →
      DeclInstantiateAt v (Val.con "BVar" [Val.int i]) off (Val.con "BVar" [Val.int i])
  | app (f a f' a' : Val) (off : Int) :
      DeclInstantiateAt v f off f' → DeclInstantiateAt v a off a' →
      DeclInstantiateAt v (Val.con "App" [f, a]) off (Val.con "App" [f', a'])
  | lam (d b d' b' : Val) (off : Int) :
      DeclInstantiateAt v d off d' → DeclInstantiateAt v b (off + 1) b' →
      DeclInstantiateAt v (Val.con "Lam" [d, b]) off (Val.con "Lam" [d', b'])
  | pi (d b d' b' : Val) (off : Int) :
      DeclInstantiateAt v d off d' → DeclInstantiateAt v b (off + 1) b' →
      DeclInstantiateAt v (Val.con "Pi" [d, b]) off (Val.con "Pi" [d', b'])
  | letE (t x b t' x' b' : Val) (off : Int) :
      DeclInstantiateAt v t off t' → DeclInstantiateAt v x off x' →
      DeclInstantiateAt v b (off + 1) b' →
      DeclInstantiateAt v (Val.con "Let" [t, x, b]) off (Val.con "Let" [t', x', b'])
  | proj (sn i x x' : Val) (off : Int) :
      DeclInstantiateAt v x off x' →
      DeclInstantiateAt v (Val.con "Proj" [sn, i, x]) off (Val.con "Proj" [sn, i, x'])
  | other (e : Val) (off : Int) :
      (∀ i, e ≠ Val.con "BVar" [i]) →
      (∀ f a, e ≠ Val.con "App" [f, a]) →
      (∀ d b, e ≠ Val.con "Lam" [d, b]) →
      (∀ d b, e ≠ Val.con "Pi" [d, b]) →
      (∀ t x b, e ≠ Val.con "Let" [t, x, b]) →
      (∀ sn i x, e ≠ Val.con "Proj" [sn, i, x]) →
      DeclInstantiateAt v e off e

def DeclInstantiate (body v res : Val) : Prop :=
  DeclInstantiateAt v body 0 res

/-- `DeclInstantiateManyAt revArgs e off res`: simultaneous capture-avoiding
    substitution of closed values `revArgs` (innermost-first, length `n`) for
    `(BVar off)` .. `(BVar (off + n - 1))` in `e`, lowering `(BVar i)` (`i ≥ off + n`) by `n`. -/
inductive DeclInstantiateManyAt (revArgs : List Val) : Val → Int → Val → Prop where
  | nil (e : Val) (off : Int) :
      revArgs = [] →
      DeclInstantiateManyAt revArgs e off e
  | bvarsBelow (e : Val) (off : Int) :
      DeclBvarsBelow e off true →
      DeclInstantiateManyAt revArgs e off e
  | bvarHit (i off : Int) (v : Val) :
      off ≤ i → i < off + (revArgs.length : Int) →
      revArgs[(i - off).toNat]? = some v →
      DeclInstantiateManyAt revArgs (Val.con "BVar" [Val.int i]) off v
  | bvarGt (i off : Int) :
      off + (revArgs.length : Int) ≤ i →
      DeclInstantiateManyAt revArgs (Val.con "BVar" [Val.int i]) off
        (Val.con "BVar" [Val.int (i - (revArgs.length : Int))])
  | bvarLt (i off : Int) :
      i < off →
      DeclInstantiateManyAt revArgs (Val.con "BVar" [Val.int i]) off (Val.con "BVar" [Val.int i])
  | app (f a f' a' : Val) (off : Int) :
      DeclInstantiateManyAt revArgs f off f' → DeclInstantiateManyAt revArgs a off a' →
      DeclInstantiateManyAt revArgs (Val.con "App" [f, a]) off (Val.con "App" [f', a'])
  | lam (d b d' b' : Val) (off : Int) :
      DeclInstantiateManyAt revArgs d off d' → DeclInstantiateManyAt revArgs b (off + 1) b' →
      DeclInstantiateManyAt revArgs (Val.con "Lam" [d, b]) off (Val.con "Lam" [d', b'])
  | pi (d b d' b' : Val) (off : Int) :
      DeclInstantiateManyAt revArgs d off d' → DeclInstantiateManyAt revArgs b (off + 1) b' →
      DeclInstantiateManyAt revArgs (Val.con "Pi" [d, b]) off (Val.con "Pi" [d', b'])
  | letE (t x b t' x' b' : Val) (off : Int) :
      DeclInstantiateManyAt revArgs t off t' → DeclInstantiateManyAt revArgs x off x' →
      DeclInstantiateManyAt revArgs b (off + 1) b' →
      DeclInstantiateManyAt revArgs (Val.con "Let" [t, x, b]) off (Val.con "Let" [t', x', b'])
  | proj (sn i x x' : Val) (off : Int) :
      DeclInstantiateManyAt revArgs x off x' →
      DeclInstantiateManyAt revArgs (Val.con "Proj" [sn, i, x]) off (Val.con "Proj" [sn, i, x'])
  | other (e : Val) (off : Int) :
      (∀ i, e ≠ Val.con "BVar" [i]) →
      (∀ f a, e ≠ Val.con "App" [f, a]) →
      (∀ d b, e ≠ Val.con "Lam" [d, b]) →
      (∀ d b, e ≠ Val.con "Pi" [d, b]) →
      (∀ t x b, e ≠ Val.con "Let" [t, x, b]) →
      (∀ sn i x, e ≠ Val.con "Proj" [sn, i, x]) →
      DeclInstantiateManyAt revArgs e off e

def DeclInstantiateMany (body : Val) (revArgs : List Val) (res : Val) : Prop :=
  DeclInstantiateManyAt revArgs body 0 res

def DeclOpenBody (body : Val) (k : Int) (res : Val) : Prop :=
  DeclInstantiate body (Val.con "FVar" [Val.int k]) res

/-- `DeclAbstractAt k e off res`: replace every `(FVar k)` in `e` with `(BVar off)`. -/
inductive DeclAbstractAt (k : Int) : Val → Int → Val → Prop where
  | fvarEq (off : Int) :
      DeclAbstractAt k (Val.con "FVar" [Val.int k]) off (Val.con "BVar" [Val.int off])
  | fvarNe (j off : Int) :
      j ≠ k →
      DeclAbstractAt k (Val.con "FVar" [Val.int j]) off (Val.con "FVar" [Val.int j])
  | app (f a f' a' : Val) (off : Int) :
      DeclAbstractAt k f off f' → DeclAbstractAt k a off a' →
      DeclAbstractAt k (Val.con "App" [f, a]) off (Val.con "App" [f', a'])
  | lam (d b d' b' : Val) (off : Int) :
      DeclAbstractAt k d off d' → DeclAbstractAt k b (off + 1) b' →
      DeclAbstractAt k (Val.con "Lam" [d, b]) off (Val.con "Lam" [d', b'])
  | pi (d b d' b' : Val) (off : Int) :
      DeclAbstractAt k d off d' → DeclAbstractAt k b (off + 1) b' →
      DeclAbstractAt k (Val.con "Pi" [d, b]) off (Val.con "Pi" [d', b'])
  | letE (t x b t' x' b' : Val) (off : Int) :
      DeclAbstractAt k t off t' → DeclAbstractAt k x off x' →
      DeclAbstractAt k b (off + 1) b' →
      DeclAbstractAt k (Val.con "Let" [t, x, b]) off (Val.con "Let" [t', x', b'])
  | proj (sn i x x' : Val) (off : Int) :
      DeclAbstractAt k x off x' →
      DeclAbstractAt k (Val.con "Proj" [sn, i, x]) off (Val.con "Proj" [sn, i, x'])
  | other (e : Val) (off : Int) :
      (∀ j, e ≠ Val.con "FVar" [j]) →
      (∀ f a, e ≠ Val.con "App" [f, a]) →
      (∀ d b, e ≠ Val.con "Lam" [d, b]) →
      (∀ d b, e ≠ Val.con "Pi" [d, b]) →
      (∀ t x b, e ≠ Val.con "Let" [t, x, b]) →
      (∀ sn i x, e ≠ Val.con "Proj" [sn, i, x]) →
      DeclAbstractAt k e off e

def DeclAbstract (e : Val) (k : Int) (res : Val) : Prop :=
  DeclAbstractAt k e 0 res

/-! #### 3b. Universe Levels (SPEC §3.1–§3.2) -/

/-- Mathematical universe level syntax (SPEC §3.1). -/
inductive DeclLevel where
  | zero  : DeclLevel
  | succ  : DeclLevel → DeclLevel
  | max   : DeclLevel → DeclLevel → DeclLevel
  | imax  : DeclLevel → DeclLevel → DeclLevel
  | param : Val → DeclLevel

/-- Mathematical valuation `⟦l⟧_V` (SPEC §3.2). -/
def DeclLevel.eval (V : Val → Nat) : DeclLevel → Nat
  | .zero     => 0
  | .succ a   => a.eval V + 1
  | .max a b  => Nat.max (a.eval V) (b.eval V)
  | .imax a b => if b.eval V == 0 then 0 else Nat.max (a.eval V) (b.eval V)
  | .param n  => V n

/-- Encoding of `DeclLevel` into `KC.Val`. -/
def encodeDeclLevel : DeclLevel → Val
  | .zero     => Val.con "Zero" []
  | .succ a   => Val.con "Succ" [encodeDeclLevel a]
  | .max a b  => Val.con "Max" [encodeDeclLevel a, encodeDeclLevel b]
  | .imax a b => Val.con "IMax" [encodeDeclLevel a, encodeDeclLevel b]
  | .param n  => Val.con "Param" [n]

/-- Semantic universe level equivalence: `u = v` or `∀ V, ⟦u⟧_V = ⟦v⟧_V` (SPEC §3.2). -/
def DeclLevelEquiv (u v : Val) : Prop :=
  u = v ∨
  ∃ ul vl : DeclLevel,
    u = encodeDeclLevel ul ∧ v = encodeDeclLevel vl ∧
    ∀ V : Val → Nat, ul.eval V = vl.eval V

/-- Pairwise semantic level equivalence on `Cons`/`Nil` level lists. -/
inductive DeclLevelsEquiv : Val → Val → Prop where
  | nil : DeclLevelsEquiv (Val.con "Nil" []) (Val.con "Nil" [])
  | cons (u us v vs : Val) :
      DeclLevelEquiv u v →
      DeclLevelsEquiv us vs →
      DeclLevelsEquiv (Val.con "Cons" [u, us]) (Val.con "Cons" [v, vs])

/-- All universe parameters occurring in level `l` belong to `Δ`. -/
inductive DeclWellScoped (Δ : Val) : Val → Prop where
  | zero : DeclWellScoped Δ (Val.con "Zero" [])
  | succ (a : Val) : DeclWellScoped Δ a → DeclWellScoped Δ (Val.con "Succ" [a])
  | max (a b : Val) :
      DeclWellScoped Δ a → DeclWellScoped Δ b →
      DeclWellScoped Δ (Val.con "Max" [a, b])
  | imax (a b : Val) :
      DeclWellScoped Δ a → DeclWellScoped Δ b →
      DeclWellScoped Δ (Val.con "IMax" [a, b])
  | param (n : Val) : DeclMember n Δ → DeclWellScoped Δ (Val.con "Param" [n])

/-- Pure level substitution `l[subst]`. -/
inductive DeclLevelInst (subst : Val) : Val → Val → Prop where
  | zero : DeclLevelInst subst (Val.con "Zero" []) (Val.con "Zero" [])
  | succ (a a' : Val) :
      DeclLevelInst subst a a' →
      DeclLevelInst subst (Val.con "Succ" [a]) (Val.con "Succ" [a'])
  | max (a b a' b' : Val) :
      DeclLevelInst subst a a' → DeclLevelInst subst b b' →
      DeclLevelInst subst (Val.con "Max" [a, b]) (Val.con "Max" [a', b'])
  | imax (a b a' b' : Val) :
      DeclLevelInst subst a a' → DeclLevelInst subst b b' →
      DeclLevelInst subst (Val.con "IMax" [a, b]) (Val.con "IMax" [a', b'])
  | paramHit (n r : Val) :
      DeclLookupAssoc n subst (some r) →
      DeclLevelInst subst (Val.con "Param" [n]) r
  | paramMiss (n : Val) :
      DeclLookupAssoc n subst none →
      DeclLevelInst subst (Val.con "Param" [n]) (Val.con "Param" [n])

/-- Pairwise level substitution on a `Cons`/`Nil` list of levels. -/
inductive DeclLevelsInst (subst : Val) : Val → Val → Prop where
  | nil : DeclLevelsInst subst (Val.con "Nil" []) (Val.con "Nil" [])
  | cons (l ls l' ls' : Val) :
      DeclLevelInst subst l l' →
      DeclLevelsInst subst ls ls' →
      DeclLevelsInst subst (Val.con "Cons" [l, ls]) (Val.con "Cons" [l', ls'])

/-- Pure expression-level universe substitution `e[subst]`. -/
inductive DeclSubstLevels (subst : Val) : Val → Val → Prop where
  | sort (l l' : Val) :
      DeclLevelInst subst l l' →
      DeclSubstLevels subst (Val.con "Sort" [l]) (Val.con "Sort" [l'])
  | const (c ls ls' : Val) :
      DeclLevelsInst subst ls ls' →
      DeclSubstLevels subst (Val.con "Const" [c, ls]) (Val.con "Const" [c, ls'])
  | app (f a f' a' : Val) :
      DeclSubstLevels subst f f' → DeclSubstLevels subst a a' →
      DeclSubstLevels subst (Val.con "App" [f, a]) (Val.con "App" [f', a'])
  | lam (d b d' b' : Val) :
      DeclSubstLevels subst d d' → DeclSubstLevels subst b b' →
      DeclSubstLevels subst (Val.con "Lam" [d, b]) (Val.con "Lam" [d', b'])
  | pi (d b d' b' : Val) :
      DeclSubstLevels subst d d' → DeclSubstLevels subst b b' →
      DeclSubstLevels subst (Val.con "Pi" [d, b]) (Val.con "Pi" [d', b'])
  | letE (t x b t' x' b' : Val) :
      DeclSubstLevels subst t t' → DeclSubstLevels subst x x' →
      DeclSubstLevels subst b b' →
      DeclSubstLevels subst (Val.con "Let" [t, x, b]) (Val.con "Let" [t', x', b'])
  | proj (sn i x x' : Val) :
      DeclSubstLevels subst x x' →
      DeclSubstLevels subst (Val.con "Proj" [sn, i, x]) (Val.con "Proj" [sn, i, x'])
  | other (e : Val) :
      (∀ l, e ≠ Val.con "Sort" [l]) →
      (∀ c ls, e ≠ Val.con "Const" [c, ls]) →
      (∀ f a, e ≠ Val.con "App" [f, a]) →
      (∀ d b, e ≠ Val.con "Lam" [d, b]) →
      (∀ d b, e ≠ Val.con "Pi" [d, b]) →
      (∀ t x b, e ≠ Val.con "Let" [t, x, b]) →
      (∀ sn i x, e ≠ Val.con "Proj" [sn, i, x]) →
      DeclSubstLevels subst e e

/-- Top-level `instantiate-levels`: identity on empty substitution, else `DeclSubstLevels`. -/
def DeclInstantiateLevels (e subst res : Val) : Prop :=
  (subst = Val.con "Nil" [] ∧ res = e) ∨
  (subst ≠ Val.con "Nil" [] ∧ DeclSubstLevels subst e res)

/-! #### 3c. Environment, Names, and Constants (SPEC §1.4) -/

def declNameRank : Val → Option Int
  | Val.con "Anon" []     => some 0
  | Val.con "Str" [_, _]  => some 1
  | Val.con "Num" [_, _]  => some 2
  | Val.con "Ext" [_]     => some 3
  | _                     => none

def declIntOrd (a b : Int) : Ordering :=
  if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt

/-- Lexicographic order on `Cons`/`Nil` integer lists. -/
inductive DeclCodepointsCmp : Val → Val → Ordering → Prop where
  | nilNil : DeclCodepointsCmp (Val.con "Nil" []) (Val.con "Nil" []) Ordering.eq
  | nilOther (ys : Val) :
      ys ≠ Val.con "Nil" [] →
      DeclCodepointsCmp (Val.con "Nil" []) ys Ordering.lt
  | consNil (x xs : Val) :
      DeclCodepointsCmp (Val.con "Cons" [x, xs]) (Val.con "Nil" []) Ordering.gt
  | consNe (x y : Int) (xs ys : Val) :
      x ≠ y →
      DeclCodepointsCmp (Val.con "Cons" [Val.int x, xs]) (Val.con "Cons" [Val.int y, ys])
        (declIntOrd x y)
  | consEq (x : Int) (xs ys : Val) (ord : Ordering) :
      DeclCodepointsCmp xs ys ord →
      DeclCodepointsCmp (Val.con "Cons" [Val.int x, xs]) (Val.con "Cons" [Val.int x, ys]) ord

/-- Total order on hierarchical names and extension IDs (SPEC §1.4, ENC-5). -/
inductive DeclNameCmp : Val → Val → Ordering → Prop where
  | anonAnon : DeclNameCmp (Val.con "Anon" []) (Val.con "Anon" []) Ordering.eq
  | anonOther (b : Val) (rb : Int) :
      b ≠ Val.con "Anon" [] → declNameRank b = some rb →
      DeclNameCmp (Val.con "Anon" []) b (declIntOrd 0 rb)
  | strStrNe (p cs q ds : Val) (ord : Ordering) :
      DeclCodepointsCmp cs ds ord → ord ≠ Ordering.eq →
      DeclNameCmp (Val.con "Str" [p, cs]) (Val.con "Str" [q, ds]) ord
  | strStrEq (p cs q ds : Val) (ord : Ordering) :
      DeclCodepointsCmp cs ds Ordering.eq →
      DeclNameCmp p q ord →
      DeclNameCmp (Val.con "Str" [p, cs]) (Val.con "Str" [q, ds]) ord
  | strOther (p cs b : Val) (rb : Int) :
      (∀ q ds, b ≠ Val.con "Str" [q, ds]) → declNameRank b = some rb →
      DeclNameCmp (Val.con "Str" [p, cs]) b (declIntOrd 1 rb)
  | numNumNe (p q : Val) (k m : Int) :
      k ≠ m →
      DeclNameCmp (Val.con "Num" [p, Val.int k]) (Val.con "Num" [q, Val.int m]) (declIntOrd k m)
  | numNumEq (p q : Val) (k : Int) (ord : Ordering) :
      DeclNameCmp p q ord →
      DeclNameCmp (Val.con "Num" [p, Val.int k]) (Val.con "Num" [q, Val.int k]) ord
  | numOther (p k b : Val) (rb : Int) :
      (∀ q m, b ≠ Val.con "Num" [q, m]) → declNameRank b = some rb →
      DeclNameCmp (Val.con "Num" [p, k]) b (declIntOrd 2 rb)
  | extExt (op oq : Val) (ord : Ordering) :
      DeclNameCmp op oq ord →
      DeclNameCmp (Val.con "Ext" [op]) (Val.con "Ext" [oq]) ord
  | extOther (op b : Val) (rb : Int) :
      (∀ oq, b ≠ Val.con "Ext" [oq]) → declNameRank b = some rb →
      DeclNameCmp (Val.con "Ext" [op]) b (declIntOrd 3 rb)

/-- BST lookup in an environment tree `t`. -/
inductive DeclTreeLookup : Val → Val → Option Val → Prop where
  | leaf (name : Val) : DeclTreeLookup (Val.con "Leaf" []) name none
  | nodeEq (h l k v r name : Val) :
      DeclNameCmp name k Ordering.eq →
      DeclTreeLookup (Val.con "Node" [h, l, k, v, r]) name (some v)
  | nodeLt (h l k v r name : Val) (res : Option Val) :
      DeclNameCmp name k Ordering.lt →
      DeclTreeLookup l name res →
      DeclTreeLookup (Val.con "Node" [h, l, k, v, r]) name res
  | nodeGt (h l k v r name : Val) (res : Option Val) :
      DeclNameCmp name k Ordering.gt →
      DeclTreeLookup r name res →
      DeclTreeLookup (Val.con "Node" [h, l, k, v, r]) name res

/-- Environment lookup: `E = (Env t m)` and `t` maps `name` to `res`. -/
def DeclEnvLookup (E name : Val) (res : Option Val) : Prop :=
  ∃ t m, E = Val.con "Env" [t, m] ∧ DeclTreeLookup t name res

def DeclEnvMode (E m : Val) : Prop :=
  ∃ t, E = Val.con "Env" [t, m]

/-- Constant record field projections (`Constant n k us ty v h hint ax ok`). -/
def DeclConstName (c n : Val) : Prop :=
  ∃ k us ty v h hint ax ok, c = Val.con "Constant" [n, k, us, ty, v, h, hint, ax, ok]

def DeclConstKind (c k : Val) : Prop :=
  ∃ n us ty v h hint ax ok, c = Val.con "Constant" [n, k, us, ty, v, h, hint, ax, ok]

def DeclConstUParams (c us : Val) : Prop :=
  ∃ n k ty v h hint ax ok, c = Val.con "Constant" [n, k, us, ty, v, h, hint, ax, ok]

def DeclConstType (c ty : Val) : Prop :=
  ∃ n k us v h hint ax ok, c = Val.con "Constant" [n, k, us, ty, v, h, hint, ax, ok]

def DeclConstValue (c val : Val) : Prop :=
  ∃ n k us ty h hint ax ok, c = Val.con "Constant" [n, k, us, ty, Val.con "Some" [val], h, hint, ax, ok]

def DeclConstValidated (c : Val) : Prop :=
  ∃ n k us ty v h hint ax, c = Val.con "Constant" [n, k, us, ty, v, h, hint, ax, Val.con "True" []]

def DeclLookupKind (E name k : Val) : Prop :=
  ∃ c, DeclEnvLookup E name (some c) ∧ DeclConstKind c k

def DeclUnfolds (c : Val) : Prop :=
  DeclConstKind c (Val.con "DefK" []) ∨ DeclConstKind c (Val.con "ThmK" [])

def DeclCtorNumFields (c : Val) (nf : Int) : Prop :=
  ∃ i ci np, DeclConstKind c (Val.con "CtorK" [i, ci, np, Val.int nf])

def DeclCtorNumParams (E cn : Val) (np : Int) : Prop :=
  ∃ i ci nf, DeclLookupKind E cn (Val.con "CtorK" [i, ci, Val.int np, nf])

def DeclRecLevelSubst (E c ls subst : Val) : Prop :=
  ∃ (info us : Val) (usL lsL : List Val),
    DeclEnvLookup E c (some info) ∧
    DeclConstUParams info us ∧
    us = encodeValList usL ∧ ls = encodeValList lsL ∧
    usL.length = lsL.length ∧
    DeclZipPairs us ls subst

/-- `DeclProjectable E name k cinfo`: `name` is a single-constructor, 0-index
    inductive type with constructor info `cinfo` (SPEC §4.9). -/
def DeclProjectable (E name k cinfo : Val) : Prop :=
  ∃ p all cname isRec isRefl lvl i ci np nf,
    k = Val.con "InductiveK" [p, Val.int 0, all, Val.con "Cons" [cname, Val.con "Nil" []], isRec, isRefl, lvl] ∧
    DeclLookupKind E name k ∧
    DeclEnvLookup E cname (some cinfo) ∧
    DeclConstKind cinfo (Val.con "CtorK" [i, ci, np, nf])

/-- `DeclStructureLike E name k cinfo`: projectable and non-recursive (SPEC §4.9). -/
def DeclStructureLike (E name k cinfo : Val) : Prop :=
  ∃ p all cname isRefl lvl,
    k = Val.con "InductiveK" [p, Val.int 0, all, Val.con "Cons" [cname, Val.con "Nil" []], Val.con "False" [], isRefl, lvl] ∧
    DeclProjectable E name k cinfo

/-- `DeclInductiveProp E name ls`: inductive type `name` at levels `ls` has result
    universe equivalent to `0` (`Prop`, SPEC §4.9). -/
def DeclInductiveProp (E name ls : Val) : Prop :=
  ∃ (c us : Val) (usL lsL : List Val) (p nidx all ctors isRec isRefl lvl subst lvlInst : Val),
    DeclEnvLookup E name (some c) ∧
    DeclConstKind c (Val.con "InductiveK" [p, nidx, all, ctors, isRec, isRefl, lvl]) ∧
    DeclConstUParams c us ∧
    us = encodeValList usL ∧ ls = encodeValList lsL ∧
    usL.length = lsL.length ∧
    DeclZipPairs us ls subst ∧
    DeclLevelInst subst lvl lvlInst ∧
    DeclLevelEquiv lvlInst (Val.con "Zero" [])

/-! #### 3d. Literal Shapes and Mathematical `R-NATOP` (SPEC §4.8, §5.3) -/

def declEncodeIntList : List Int → Val
  | []      => Val.con "Nil" []
  | c :: cs => Val.con "Cons" [Val.int c, declEncodeIntList cs]

def declMkStrName (cs : List Int) : Val :=
  Val.con "Str" [Val.con "Anon" [], declEncodeIntList cs]

def declMkNm2 (a b : List Int) : Val :=
  Val.con "Str" [declMkStrName a, declEncodeIntList b]

def declNameNat          : Val := declMkStrName [78, 97, 116]
def declNameNatZero      : Val := declMkNm2 [78, 97, 116] [122, 101, 114, 111]
def declNameNatSucc      : Val := declMkNm2 [78, 97, 116] [115, 117, 99, 99]
def declNameBool         : Val := declMkStrName [66, 111, 111, 108]
def declNameBoolFalse    : Val := declMkNm2 [66, 111, 111, 108] [102, 97, 108, 115, 101]
def declNameBoolTrue     : Val := declMkNm2 [66, 111, 111, 108] [116, 114, 117, 101]
def declNameChar         : Val := declMkStrName [67, 104, 97, 114]
def declNameCharOfNat    : Val := declMkNm2 [67, 104, 97, 114] [111, 102, 78, 97, 116]
def declNameString       : Val := declMkStrName [83, 116, 114, 105, 110, 103]
def declNameStringOfList : Val := declMkNm2 [83, 116, 114, 105, 110, 103] [111, 102, 76, 105, 115, 116]
def declNameList         : Val := declMkStrName [76, 105, 115, 116]
def declNameListNil      : Val := declMkNm2 [76, 105, 115, 116] [110, 105, 108]
def declNameListCons     : Val := declMkNm2 [76, 105, 115, 116] [99, 111, 110, 115]
def declNameArray        : Val := declMkStrName [65, 114, 114, 97, 121]
def declNameArrayMk      : Val := declMkNm2 [65, 114, 114, 97, 121] [109, 107]
def declNameUInt8        : Val := declMkStrName [85, 73, 110, 116, 56]
def declNameUInt8OfNat   : Val := declMkNm2 [85, 73, 110, 116, 56] [111, 102, 78, 97, 116]
def declNameByteArray    : Val := declMkStrName [66, 121, 116, 101, 65, 114, 114, 97, 121]
def declNameByteArrayMk  : Val := declMkNm2 [66, 121, 116, 101, 65, 114, 114, 97, 121] [109, 107]
def declNameByteArraySize : Val := declMkNm2 [66, 121, 116, 101, 65, 114, 114, 97, 121] [115, 105, 122, 101]
def declNameByteArrayGetAsNat : Val :=
  declMkNm2 [66, 121, 116, 101, 65, 114, 114, 97, 121] [103, 101, 116, 65, 115, 78, 97, 116, 33]
def declNameStringOfByteArray : Val :=
  declMkNm2 [83, 116, 114, 105, 110, 103] [111, 102, 66, 121, 116, 101, 65, 114, 114, 97, 121]

def declNatTypeVal       : Val := Val.con "Const" [declNameNat, Val.con "Nil" []]
def declBoolTypeVal      : Val := Val.con "Const" [declNameBool, Val.con "Nil" []]
def declCharTypeVal      : Val := Val.con "Const" [declNameChar, Val.con "Nil" []]
def declStrTypeVal       : Val := Val.con "Const" [declNameString, Val.con "Nil" []]
def declUInt8TypeVal     : Val := Val.con "Const" [declNameUInt8, Val.con "Nil" []]
def declByteArrayTypeVal : Val := Val.con "Const" [declNameByteArray, Val.con "Nil" []]
def declType1Val     : Val := Val.con "Sort" [Val.con "Succ" [Val.con "Zero" []]]
def declNatZeroVal   : Val := Val.con "Const" [declNameNatZero, Val.con "Nil" []]
def declNatSuccVal (e : Val) : Val :=
  Val.con "App" [Val.con "Const" [declNameNatSucc, Val.con "Nil" []], e]
def declBoolTrueVal  : Val := Val.con "Const" [declNameBoolTrue, Val.con "Nil" []]
def declBoolFalseVal : Val := Val.con "Const" [declNameBoolFalse, Val.con "Nil" []]

def declListOfVal (u a : Val) : Val :=
  Val.con "App" [Val.con "Const" [declNameList, Val.con "Cons" [u, Val.con "Nil" []]], a]

def declArrayOfVal (u a : Val) : Val :=
  Val.con "App" [Val.con "Const" [declNameArray, Val.con "Cons" [u, Val.con "Nil" []]], a]

def declCharListVal : List Val → Val
  | [] =>
      Val.con "App" [Val.con "Const" [declNameListNil, Val.con "Cons" [Val.con "Zero" [], Val.con "Nil" []]],
        declCharTypeVal]
  | c :: rest =>
      Val.con "App" [
        Val.con "App" [
          Val.con "App" [
            Val.con "Const" [declNameListCons, Val.con "Cons" [Val.con "Zero" [], Val.con "Nil" []]],
            declCharTypeVal],
          Val.con "App" [Val.con "Const" [declNameCharOfNat, Val.con "Nil" []], Val.con "NatLit" [c]]],
        declCharListVal rest]

def declStrExpandVal (cs : List Val) : Val :=
  Val.con "App" [Val.con "Const" [declNameStringOfList, Val.con "Nil" []], declCharListVal cs]

def declUInt8ListVal : List Val → Val
  | [] =>
      Val.con "App" [Val.con "Const" [declNameListNil, Val.con "Cons" [Val.con "Zero" [], Val.con "Nil" []]],
        declUInt8TypeVal]
  | b :: rest =>
      Val.con "App" [
        Val.con "App" [
          Val.con "App" [
            Val.con "Const" [declNameListCons, Val.con "Cons" [Val.con "Zero" [], Val.con "Nil" []]],
            declUInt8TypeVal],
          Val.con "App" [Val.con "Const" [declNameUInt8OfNat, Val.con "Nil" []], Val.con "NatLit" [b]]],
        declUInt8ListVal rest]

def declByteArrayDataExpandVal (bs : List Val) : Val :=
  Val.con "App" [
    Val.con "App" [Val.con "Const" [declNameArrayMk, Val.con "Cons" [Val.con "Zero" [], Val.con "Nil" []]],
      declUInt8TypeVal],
    declUInt8ListVal bs]

/-- UTF-8 encoding of a single Unicode code point, prepended to `tail` (format 3.2.0). -/
def declUtf8EncodeCp (c : Int) (tail : List Int) : List Int :=
  if c < 128 then
    c :: tail
  else if c < 2048 then
    (192 + Int.ediv c 64) :: (128 + Int.emod c 64) :: tail
  else if c < 65536 then
    (224 + Int.ediv c 4096) :: (128 + Int.emod (Int.ediv c 64) 64) :: (128 + Int.emod c 64) :: tail
  else
    (240 + Int.ediv c 262144) :: (128 + Int.emod (Int.ediv c 4096) 64) ::
      (128 + Int.emod (Int.ediv c 64) 64) :: (128 + Int.emod c 64) :: tail

/-- UTF-8 encoding of a list of Unicode code points (format 3.2.0). -/
def declUtf8Encode : List Int → List Int
  | []        => []
  | c :: rest => declUtf8EncodeCp c (declUtf8Encode rest)

/-- Declarative typed-constant check (SPEC §4.8, §5.3). -/
def DeclTypedConstIn (E name ty : Val) (defOnly : Bool) : Prop :=
  ∃ c, DeclEnvLookup E name (some c) ∧
    (defOnly = true → DeclConstKind c (Val.con "DefK" [])) ∧
    DeclConstUParams c (Val.con "Nil" []) ∧
    DeclConstType c ty

/-- Declarative `NAT-SHAPE` predicate (SPEC §4.8). -/
def DeclNatShapeOk (E : Val) : Prop :=
  ∃ cInd all isRec isRefl lvl cZero cSucc i0 ci0 np0 nf0 i1 ci1 np1 nf1,
    DeclEnvLookup E declNameNat (some cInd) ∧
    DeclConstKind cInd (Val.con "InductiveK" [Val.int 0, Val.int 0, all,
      encodeValList [declNameNatZero, declNameNatSucc], isRec, isRefl, lvl]) ∧
    DeclTypedConstIn E declNameNat declType1Val false ∧
    DeclEnvLookup E declNameNatZero (some cZero) ∧
    DeclConstKind cZero (Val.con "CtorK" [i0, ci0, np0, nf0]) ∧
    DeclTypedConstIn E declNameNatZero declNatTypeVal false ∧
    DeclEnvLookup E declNameNatSucc (some cSucc) ∧
    DeclConstKind cSucc (Val.con "CtorK" [i1, ci1, np1, nf1]) ∧
    DeclTypedConstIn E declNameNatSucc (Val.con "Pi" [declNatTypeVal, declNatTypeVal]) false

/-- Declarative `BOOL-SHAPE` predicate (SPEC §5.3). -/
def DeclBoolShapeOk (E : Val) : Prop :=
  ∃ cInd all isRec isRefl lvl cFalse cTrue i0 ci0 np0 nf0 i1 ci1 np1 nf1,
    DeclEnvLookup E declNameBool (some cInd) ∧
    DeclConstKind cInd (Val.con "InductiveK" [Val.int 0, Val.int 0, all,
      encodeValList [declNameBoolFalse, declNameBoolTrue], isRec, isRefl, lvl]) ∧
    DeclTypedConstIn E declNameBool declType1Val false ∧
    DeclEnvLookup E declNameBoolFalse (some cFalse) ∧
    DeclConstKind cFalse (Val.con "CtorK" [i0, ci0, np0, nf0]) ∧
    DeclTypedConstIn E declNameBoolFalse declBoolTypeVal false ∧
    DeclEnvLookup E declNameBoolTrue (some cTrue) ∧
    DeclConstKind cTrue (Val.con "CtorK" [i1, ci1, np1, nf1]) ∧
    DeclTypedConstIn E declNameBoolTrue declBoolTypeVal false

/-- Declarative `STR-SHAPE` predicate (SPEC §4.8). -/
def DeclStrShapeOk (E : Val) : Prop :=
  DeclNatShapeOk E ∧
  DeclTypedConstIn E declNameChar declType1Val false ∧
  DeclTypedConstIn E declNameCharOfNat (Val.con "Pi" [declNatTypeVal, declCharTypeVal]) false ∧
  DeclTypedConstIn E declNameStringOfList
    (Val.con "Pi" [declListOfVal (Val.con "Zero" []) declCharTypeVal, declStrTypeVal]) false ∧
  (∃ cNil u, DeclEnvLookup E declNameListNil (some cNil) ∧
    DeclConstUParams cNil (Val.con "Cons" [u, Val.con "Nil" []]) ∧
    DeclConstType cNil
      (Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
                     declListOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 0])])) ∧
  (∃ cCons u, DeclEnvLookup E declNameListCons (some cCons) ∧
    DeclConstUParams cCons (Val.con "Cons" [u, Val.con "Nil" []]) ∧
    DeclConstType cCons
      (Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
        Val.con "Pi" [Val.con "BVar" [Val.int 0],
          Val.con "Pi" [declListOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 1]),
                        declListOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 2])]]]))

/-- Declarative `BYTEARRAY-SHAPE` predicate (format 3.2.0, Lean PR #16917). -/
def DeclByteArrayShapeOk (E : Val) : Prop :=
  DeclNatShapeOk E ∧
  DeclTypedConstIn E declNameUInt8 declType1Val false ∧
  DeclTypedConstIn E declNameUInt8OfNat (Val.con "Pi" [declNatTypeVal, declUInt8TypeVal]) false ∧
  (∃ cNil u, DeclEnvLookup E declNameListNil (some cNil) ∧
    DeclConstUParams cNil (Val.con "Cons" [u, Val.con "Nil" []]) ∧
    DeclConstType cNil
      (Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
                     declListOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 0])])) ∧
  (∃ cCons u, DeclEnvLookup E declNameListCons (some cCons) ∧
    DeclConstUParams cCons (Val.con "Cons" [u, Val.con "Nil" []]) ∧
    DeclConstType cCons
      (Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
        Val.con "Pi" [Val.con "BVar" [Val.int 0],
          Val.con "Pi" [declListOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 1]),
                        declListOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 2])]]])) ∧
  (∃ cArrMk u i ci np nf, DeclEnvLookup E declNameArrayMk (some cArrMk) ∧
    DeclConstKind cArrMk (Val.con "CtorK" [i, ci, np, nf]) ∧
    DeclConstUParams cArrMk (Val.con "Cons" [u, Val.con "Nil" []]) ∧
    DeclConstType cArrMk
      (Val.con "Pi" [Val.con "Sort" [Val.con "Succ" [Val.con "Param" [u]]],
        Val.con "Pi" [declListOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 0]),
                      declArrayOfVal (Val.con "Param" [u]) (Val.con "BVar" [Val.int 1])]])) ∧
  (∃ cInd isRec flags lvl cMk i0 ci0 np0 nf0 k cinfo,
    DeclEnvLookup E declNameByteArray (some cInd) ∧
    DeclConstKind cInd (Val.con "InductiveK" [Val.int 0, Val.int 0,
      encodeValList [declNameByteArray], encodeValList [declNameByteArrayMk], isRec, flags, lvl]) ∧
    DeclTypedConstIn E declNameByteArray declType1Val false ∧
    DeclEnvLookup E declNameByteArrayMk (some cMk) ∧
    DeclConstKind cMk (Val.con "CtorK" [i0, ci0, np0, nf0]) ∧
    DeclTypedConstIn E declNameByteArrayMk
      (Val.con "Pi" [declArrayOfVal (Val.con "Zero" []) declUInt8TypeVal, declByteArrayTypeVal]) false ∧
    DeclStructureLike E declNameByteArray k cinfo)

/-- Declarative `STR-SHAPE-32` predicate (format 3.2.0, Lean PR #16917). -/
def DeclStrShape32Ok (E : Val) : Prop :=
  DeclByteArrayShapeOk E ∧
  DeclTypedConstIn E declNameString declType1Val false ∧
  (∃ isRec flags lvl cinfo ci ccidx cnp d2,
    DeclStructureLike E declNameString
      (Val.con "InductiveK" [Val.int 0, Val.int 0,
        encodeValList [declNameString], encodeValList [declNameStringOfByteArray], isRec, flags, lvl])
      cinfo ∧
    DeclConstUParams cinfo (Val.con "Nil" []) ∧
    DeclConstKind cinfo (Val.con "CtorK" [ci, ccidx, cnp, Val.int 2]) ∧
    DeclConstType cinfo
      (Val.con "Pi" [declByteArrayTypeVal, Val.con "Pi" [d2, declStrTypeVal]]))

/-- The 14 accelerated `Nat` operations of Lean 4 (`SPECIFICATION.md §5.3`). -/
inductive DeclNatOp where
  | add | sub | mul | div | mod | gcd | beq | ble
  | land | lor | xor | shiftLeft | shiftRight | pow

def declNatopName : DeclNatOp → Val
  | .add        => declMkNm2 [78, 97, 116] [97, 100, 100]
  | .sub        => declMkNm2 [78, 97, 116] [115, 117, 98]
  | .mul        => declMkNm2 [78, 97, 116] [109, 117, 108]
  | .div        => declMkNm2 [78, 97, 116] [100, 105, 118]
  | .mod        => declMkNm2 [78, 97, 116] [109, 111, 100]
  | .gcd        => declMkNm2 [78, 97, 116] [103, 99, 100]
  | .beq        => declMkNm2 [78, 97, 116] [98, 101, 113]
  | .ble        => declMkNm2 [78, 97, 116] [98, 108, 101]
  | .land       => declMkNm2 [78, 97, 116] [108, 97, 110, 100]
  | .lor        => declMkNm2 [78, 97, 116] [108, 111, 114]
  | .xor        => declMkNm2 [78, 97, 116] [120, 111, 114]
  | .shiftLeft  => declMkNm2 [78, 97, 116] [115, 104, 105, 102, 116, 76, 101, 102, 116]
  | .shiftRight => declMkNm2 [78, 97, 116] [115, 104, 105, 102, 116, 82, 105, 103, 104, 116]
  | .pow        => declMkNm2 [78, 97, 116] [112, 111, 119]

def declNatopIsBool : DeclNatOp → Bool
  | .beq | .ble => true
  | _           => false

def declNatopTypeVal (op : DeclNatOp) : Val :=
  Val.con "Pi" [declNatTypeVal,
    Val.con "Pi" [declNatTypeVal, if declNatopIsBool op then declBoolTypeVal else declNatTypeVal]]

/-- Pure mathematical `Nat` arithmetic result for `R-NATOP` (SPEC §5.3). -/
def declNatopExpected (op : DeclNatOp) (a b : Nat) : Val :=
  match op with
  | .beq        => if a == b then declBoolTrueVal else declBoolFalseVal
  | .ble        => if a <= b then declBoolTrueVal else declBoolFalseVal
  | .add        => Val.con "NatLit" [Val.int ↑(a + b)]
  | .sub        => Val.con "NatLit" [Val.int ↑(a - b)]
  | .mul        => Val.con "NatLit" [Val.int ↑(a * b)]
  | .div        => Val.con "NatLit" [Val.int ↑(a / b)]
  | .mod        => Val.con "NatLit" [Val.int ↑(a % b)]
  | .gcd        => Val.con "NatLit" [Val.int ↑(Nat.gcd a b)]
  | .land       => Val.con "NatLit" [Val.int ↑(a &&& b)]
  | .lor        => Val.con "NatLit" [Val.int ↑(a ||| b)]
  | .xor        => Val.con "NatLit" [Val.int ↑(a ^^^ b)]
  | .shiftLeft  => Val.con "NatLit" [Val.int ↑(a <<< b)]
  | .shiftRight => Val.con "NatLit" [Val.int ↑(a >>> b)]
  | .pow        => Val.con "NatLit" [Val.int ↑(a ^ b)]

/-! ### 4. Concrete Declarative Lean 4 Type Theory (`SPECIFICATION.md §4–§6`) -/

mutual
  /-- Declarative parameter telescope instantiation for `T-PROJ` (SPEC §4.9). -/
  inductive DeclProjArgsRel : Val → Val → CtxData → Val → List Val → Val → Prop where
    | nil (E Δ : Val) (Γ : CtxData) (ctype : Val) : DeclProjArgsRel E Δ Γ ctype [] ctype
    | cons {E Δ : Val} {Γ : CtxData} {ctype d b a next res : Val} {rest : List Val} :
        DeclDefEq E Δ Γ ctype (Val.con "Pi" [d, b]) →
        DeclInstantiate b a next →
        DeclProjArgsRel E Δ Γ next rest res →
        DeclProjArgsRel E Δ Γ ctype (a :: rest) res

  /-- Declarative field telescope stepping for `T-PROJ` (SPEC §4.9). -/
  inductive DeclProjFieldsRel : Val → Val → CtxData → Val → Val → Bool →
      Int → Int → Val → Val → Prop where
    | stepNonProp {E Δ : Val} {Γ : CtxData} {sn x : Val} {j i : Int} {r d b next res : Val} :
        j < i →
        DeclDefEq E Δ Γ r (Val.con "Pi" [d, b]) →
        DeclInstantiate b (Val.con "Proj" [sn, Val.int j, x]) next →
        DeclProjFieldsRel E Δ Γ sn x false (j + 1) i next res →
        DeclProjFieldsRel E Δ Γ sn x false j i r res
    | stepPropUnused {E Δ : Val} {Γ : CtxData} {sn x : Val} {j i : Int} {r d b next res : Val} :
        j < i →
        DeclDefEq E Δ Γ r (Val.con "Pi" [d, b]) →
        DeclBvarsBelow b 0 true →
        DeclInstantiate b (Val.con "Proj" [sn, Val.int j, x]) next →
        DeclProjFieldsRel E Δ Γ sn x true (j + 1) i next res →
        DeclProjFieldsRel E Δ Γ sn x true j i r res
    | stepPropUsed {E Δ : Val} {Γ : CtxData} {sn x : Val} {j i : Int} {r d b td u next res : Val} :
        j < i →
        DeclDefEq E Δ Γ r (Val.con "Pi" [d, b]) →
        DeclHasType E Δ Γ d td →
        DeclDefEq E Δ Γ td (Val.con "Sort" [u]) →
        DeclLevelEquiv u (Val.con "Zero" []) →
        DeclInstantiate b (Val.con "Proj" [sn, Val.int j, x]) next →
        DeclProjFieldsRel E Δ Γ sn x true (j + 1) i next res →
        DeclProjFieldsRel E Δ Γ sn x true j i r res
    | stopNonProp {E Δ : Val} {Γ : CtxData} {sn x : Val} {j i : Int} {r d b : Val} :
        ¬ (j < i) →
        DeclDefEq E Δ Γ r (Val.con "Pi" [d, b]) →
        DeclProjFieldsRel E Δ Γ sn x false j i r d
    | stopProp {E Δ : Val} {Γ : CtxData} {sn x : Val} {j i : Int} {r d b td u : Val} :
        ¬ (j < i) →
        DeclDefEq E Δ Γ r (Val.con "Pi" [d, b]) →
        DeclHasType E Δ Γ d td →
        DeclDefEq E Δ Γ td (Val.con "Sort" [u]) →
        DeclLevelEquiv u (Val.con "Zero" []) →
        DeclProjFieldsRel E Δ Γ sn x true j i r d

  /-- Declarative iterated Π-eta spine relation (format 3.2.0, Lean PR #15374):
      peels matching Π-binders from `rty` and `oty`, applying `f` and `g` to fresh
      `FVar`s until they become definitionally equal. -/
  inductive DeclPiEtaRel : Val → Val → CtxData → Val → Val → Val → Val → Prop where
    | base {E Δ : Val} {Γ : CtxData} {rty oty f g : Val} :
        DeclDefEq E Δ Γ f g →
        DeclPiEtaRel E Δ Γ rty oty f g
    | step {E Δ : Val} {Γ : CtxData} {rty oty f g df bf dg bg obf obg : Val} :
        DeclDefEq E Δ Γ rty (Val.con "Pi" [df, bf]) →
        DeclDefEq E Δ Γ oty (Val.con "Pi" [dg, bg]) →
        DeclDefEq E Δ Γ df dg →
        DeclOpenBody bf Γ.depth obf →
        DeclOpenBody bg Γ.depth obg →
        DeclPiEtaRel E Δ (Γ.push (Val.con "LocalDecl" [df])) obf obg
          (Val.con "App" [f, Val.con "FVar" [Val.int Γ.depth]])
          (Val.con "App" [g, Val.con "FVar" [Val.int Γ.depth]]) →
        DeclPiEtaRel E Δ Γ rty oty f g

  /-- Declarative partial structure-constructor eta relation (format 3.2.0, Lean PR #15373):
      peels Π-binders of a partially applied constructor `c.{ls} targs` until fully applied
      (`targs.length = np + nf`), then equates each projection of `x` with the corresponding
      field argument. -/
  inductive DeclEtaStructPartialRel : Val → Val → Val → Val → Val → Int → Int →
      CtxData → Val → Val → List Val → Prop where
    | zero {E Δ sname c ls : Val} {np nf : Int} {Γ : CtxData} {ty x : Val} {targs : List Val} :
        (targs.length : Int) = np + nf →
        (∀ (j : Nat) (b : Val), (dropList np targs)[j]? = some b →
          DeclDefEq E Δ Γ (Val.con "Proj" [sname, Val.int (j : Int), x]) b) →
        DeclEtaStructPartialRel E Δ sname c ls np nf Γ ty x targs
    | step {E Δ sname c ls : Val} {np nf : Int} {Γ : CtxData} {ty d b ob x : Val} {targs : List Val} :
        (targs.length : Int) < np + nf →
        DeclDefEq E Δ Γ ty (Val.con "Pi" [d, b]) →
        DeclOpenBody b Γ.depth ob →
        DeclEtaStructPartialRel E Δ sname c ls np nf (Γ.push (Val.con "LocalDecl" [d])) ob
          (Val.con "App" [x, Val.con "FVar" [Val.int Γ.depth]])
          (targs ++ [Val.con "FVar" [Val.int Γ.depth]]) →
        DeclEtaStructPartialRel E Δ sname c ls np nf Γ ty x targs

  /-- Declarative generalized unit-like type predicate (format 3.2.0, Lean PR #15372/#16896):
      Π into a unit-like type, a 0-field structure-like type, or a structure-like type whose
      fields are all propositions or unit-like types. -/
  inductive DeclUnitLikeTypeRel : Val → Val → CtxData → Val → Prop where
    | pi {E Δ : Val} {Γ : CtxData} {ty d b ob : Val} :
        DeclDefEq E Δ Γ ty (Val.con "Pi" [d, b]) →
        DeclOpenBody b Γ.depth ob →
        DeclUnitLikeTypeRel E Δ (Γ.push (Val.con "LocalDecl" [d])) ob →
        DeclUnitLikeTypeRel E Δ Γ ty
    | structZero {E Δ : Val} {Γ : CtxData} {ty w n ls ind cinfo : Val} {targs : List Val} :
        DeclDefEq E Δ Γ ty w →
        w = applyArgs (Val.con "Const" [n, ls]) targs →
        DeclStructureLike E n ind cinfo →
        DeclCtorNumFields cinfo 0 →
        DeclUnitLikeTypeRel E Δ Γ ty
    | structFields {E Δ : Val} {Γ : CtxData} {ty w n ls cinfo cus ctype subst ctyInst r0 : Val}
        {p0 nf : Int} {nidx all ctors isRec flags lvl : Val} {args lsL cusL : List Val} :
        DeclDefEq E Δ Γ ty w →
        w = applyArgs (Val.con "Const" [n, ls]) args →
        DeclStructureLike E n
          (Val.con "InductiveK" [Val.int p0, nidx, all, ctors, isRec, flags, lvl]) cinfo →
        DeclCtorNumFields cinfo nf →
        (args.length : Int) = p0 →
        DeclConstUParams cinfo cus →
        ls = encodeValList lsL → cus = encodeValList cusL → lsL.length = cusL.length →
        DeclConstType cinfo ctype →
        DeclZipPairs cus ls subst →
        DeclInstantiateLevels ctype subst ctyInst →
        DeclProjArgsRel E Δ Γ ctyInst args r0 →
        DeclUnitLikeFieldsRel E Δ Γ 0 nf r0 →
        DeclUnitLikeTypeRel E Δ Γ ty

  /-- Declarative field telescope check for generalized unit-like structures (format 3.2.0):
      every remaining field `j .. nf - 1` is either a proposition or a unit-like type. -/
  inductive DeclUnitLikeFieldsRel : Val → Val → CtxData → Int → Int → Val → Prop where
    | done {E Δ : Val} {Γ : CtxData} {j nf : Int} {r : Val} :
        ¬ (j < nf) →
        DeclUnitLikeFieldsRel E Δ Γ j nf r
    | stepProp {E Δ : Val} {Γ : CtxData} {j nf : Int} {r d b td u ob : Val} :
        j < nf →
        DeclDefEq E Δ Γ r (Val.con "Pi" [d, b]) →
        DeclHasType E Δ Γ d td →
        DeclDefEq E Δ Γ td (Val.con "Sort" [u]) →
        DeclLevelEquiv u (Val.con "Zero" []) →
        DeclOpenBody b Γ.depth ob →
        DeclUnitLikeFieldsRel E Δ (Γ.push (Val.con "LocalDecl" [d])) (j + 1) nf ob →
        DeclUnitLikeFieldsRel E Δ Γ j nf r
    | stepUnit {E Δ : Val} {Γ : CtxData} {j nf : Int} {r d b ob : Val} :
        j < nf →
        DeclDefEq E Δ Γ r (Val.con "Pi" [d, b]) →
        DeclUnitLikeTypeRel E Δ Γ d →
        DeclOpenBody b Γ.depth ob →
        DeclUnitLikeFieldsRel E Δ (Γ.push (Val.con "LocalDecl" [d])) (j + 1) nf ob →
        DeclUnitLikeFieldsRel E Δ Γ j nf r

  /-- **Declarative Typing Judgment** `E; Δ; Γ ⊢ e : T` (`SPECIFICATION.md §4`). -/
  inductive DeclHasType : Val → Val → CtxData → Val → Val → Prop where
    -- SPEC §4 O-STR-1
    | weaken {E Δ : Val} {Γ' Γ : CtxData} {e T : Val} :
        CtxPrefix Γ' Γ → DeclHasType E Δ Γ' e T → DeclHasType E Δ Γ e T
    -- SPEC §4.3 T-VAR
    | t_var {E Δ : Val} {Γ : CtxData} {k : Int} {entry ty : Val} :
        Γ.lookup k = some entry →
        (entry = Val.con "LocalDecl" [ty] ∨ ∃ v, entry = Val.con "LocalDef" [ty, v]) →
        DeclHasType E Δ Γ (Val.con "FVar" [Val.int k]) ty
    -- SPEC §4.1 T-SORT
    | t_sort {E Δ : Val} {Γ : CtxData} {l : Val} :
        DeclWellScoped Δ l →
        DeclHasType E Δ Γ (Val.con "Sort" [l]) (Val.con "Sort" [Val.con "Succ" [l]])
    -- SPEC §4.2 T-CONST
    | t_const {E Δ : Val} {Γ : CtxData} {c ls info us ty subst res : Val} {lsL usL : List Val} :
        DeclEnvLookup E c (some info) →
        DeclConstUParams info us →
        DeclConstType info ty →
        ls = encodeValList lsL → us = encodeValList usL → lsL.length = usL.length →
        (∀ l ∈ lsL, DeclWellScoped Δ l) →
        DeclZipPairs us ls subst →
        DeclInstantiateLevels ty subst res →
        DeclHasType E Δ Γ (Val.con "Const" [c, ls]) res
    -- SPEC §4.4 T-PI
    | t_pi {E Δ : Val} {Γ : CtxData} {d b dt u ob bt v : Val} :
        DeclHasType E Δ Γ d dt → DeclDefEq E Δ Γ dt (Val.con "Sort" [u]) →
        DeclOpenBody b Γ.depth ob →
        DeclHasType E Δ (Γ.push (Val.con "LocalDecl" [d])) ob bt →
        DeclDefEq E Δ (Γ.push (Val.con "LocalDecl" [d])) bt (Val.con "Sort" [v]) →
        DeclHasType E Δ Γ (Val.con "Pi" [d, b]) (Val.con "Sort" [Val.con "IMax" [u, v]])
    -- SPEC §4.5 T-LAM
    | t_lam {E Δ : Val} {Γ : CtxData} {d b dt u ob bodyType absBT : Val} :
        DeclHasType E Δ Γ d dt → DeclDefEq E Δ Γ dt (Val.con "Sort" [u]) →
        DeclOpenBody b Γ.depth ob →
        DeclHasType E Δ (Γ.push (Val.con "LocalDecl" [d])) ob bodyType →
        DeclAbstract bodyType Γ.depth absBT →
        DeclHasType E Δ Γ (Val.con "Lam" [d, b]) (Val.con "Pi" [d, absBT])
    -- SPEC §4.6 T-APP
    | t_app {E Δ : Val} {Γ : CtxData} {f a ft dom cod argType res : Val} :
        DeclHasType E Δ Γ f ft → DeclDefEq E Δ Γ ft (Val.con "Pi" [dom, cod]) →
        DeclHasType E Δ Γ a argType → DeclDefEq E Δ Γ dom argType →
        DeclInstantiate cod a res →
        DeclHasType E Δ Γ (Val.con "App" [f, a]) res
    -- SPEC §4.7 T-LET
    | t_let {E Δ : Val} {Γ : CtxData} {t v b tt u valType ob bodyType absBT res : Val} :
        DeclHasType E Δ Γ t tt → DeclDefEq E Δ Γ tt (Val.con "Sort" [u]) →
        DeclHasType E Δ Γ v valType → DeclDefEq E Δ Γ t valType →
        DeclOpenBody b Γ.depth ob →
        DeclHasType E Δ (Γ.push (Val.con "LocalDef" [t, v])) ob bodyType →
        DeclAbstract bodyType Γ.depth absBT →
        DeclInstantiate absBT v res →
        DeclHasType E Δ Γ (Val.con "Let" [t, v, b]) res
    -- SPEC §4.9 T-PROJ
    | t_proj {E Δ : Val} {Γ : CtxData} {sn x xt st ls cinfo ctype ctyInst r0 res : Val}
        {i p0 nf : Int} {nidx all ctors isRec isRefl lvl cus subst : Val}
        {args lsL cusL : List Val} {isProp : Bool} :
        DeclHasType E Δ Γ x xt → DeclDefEq E Δ Γ xt st →
        st = applyArgs (Val.con "Const" [sn, ls]) args →
        DeclProjectable E sn
          (Val.con "InductiveK" [Val.int p0, nidx, all, ctors, isRec, isRefl, lvl]) cinfo →
        (args.length : Int) = p0 →
        DeclCtorNumFields cinfo nf →
        i < nf →
        DeclConstUParams cinfo cus →
        ls = encodeValList lsL → cus = encodeValList cusL → lsL.length = cusL.length →
        DeclConstType cinfo ctype →
        DeclZipPairs cus ls subst →
        DeclInstantiateLevels ctype subst ctyInst →
        DeclProjArgsRel E Δ Γ ctyInst args r0 →
        DeclProjFieldsRel E Δ Γ sn x isProp 0 i r0 res →
        DeclHasType E Δ Γ (Val.con "Proj" [sn, Val.int i, x]) res
    -- SPEC §4.8 T-NATLIT, NAT-SHAPE
    | t_natlit {E Δ : Val} {Γ : CtxData} {n : Val} :
        DeclNatShapeOk E →
        DeclHasType E Δ Γ (Val.con "NatLit" [n]) declNatTypeVal
    -- SPEC §4.8 T-STRLIT, STR-SHAPE
    | t_strlit {E Δ : Val} {Γ : CtxData} {cs : Val} :
        DeclStrShapeOk E →
        DeclHasType E Δ Γ (Val.con "StrLit" [cs]) declStrTypeVal
    -- SPEC §4.8 T-STRLIT, STR-SHAPE-32
    | t_strlit32 {E Δ : Val} {Γ : CtxData} {cs : Val} :
        DeclStrShape32Ok E →
        DeclHasType E Δ Γ (Val.con "StrLit" [cs]) declStrTypeVal
    -- SPEC §4.8 T-BYTEARRAYLIT, BYTEARRAY-SHAPE
    | t_bytearraylit {E Δ : Val} {Γ : CtxData} {bs : Val} :
        DeclByteArrayShapeOk E →
        DeclHasType E Δ Γ (Val.con "ByteArrayLit" [bs]) declByteArrayTypeVal
    -- SPEC §4 T-CONV
    | t_conv {E Δ : Val} {Γ : CtxData} {e T' T : Val} :
        DeclHasType E Δ Γ e T' → DeclDefEq E Δ Γ T' T → DeclHasType E Δ Γ e T

  /-- **Declarative Reduction Judgment** `E; Δ; Γ ⊢ a ⇝ b` (`SPECIFICATION.md §5`). -/
  inductive DeclReduces : Val → Val → CtxData → Val → Val → Prop where
    -- SPEC §5.1 R-BETA
    | r_beta {E Δ : Val} {Γ : CtxData} {d b a res : Val} :
        DeclInstantiate b a res →
        DeclReduces E Δ Γ (Val.con "App" [Val.con "Lam" [d, b], a]) res
    -- SPEC §5.1 R-BETA
    | r_beta_many {E Δ : Val} {Γ : CtxData} {ds : List Val} {body : Val} {as : List Val} {res : Val} :
        ds.length = as.length →
        (∀ a ∈ as, DeclBvarsBelow a 0 true) →
        DeclInstantiateMany body as.reverse res →
        DeclReduces E Δ Γ (applyArgs (ds.foldr (fun d b => Val.con "Lam" [d, b]) body) as) res
    -- SPEC §5.1 R-ZETA
    | r_zeta {E Δ : Val} {Γ : CtxData} {t v b res : Val} :
        DeclInstantiate b v res →
        DeclReduces E Δ Γ (Val.con "Let" [t, v, b]) res
    -- SPEC §5.1 R-ZETA-FVAR
    | r_zeta_fvar {E Δ : Val} {Γ : CtxData} {k : Int} {t v : Val} :
        Γ.lookup k = some (Val.con "LocalDef" [t, v]) →
        DeclReduces E Δ Γ (Val.con "FVar" [Val.int k]) v
    -- SPEC §5.1 R-DELTA
    | r_delta {E Δ : Val} {Γ : CtxData} {name ls c us v subst res : Val} {lsL usL : List Val} :
        DeclEnvLookup E name (some c) →
        DeclUnfolds c →
        DeclConstUParams c us →
        DeclConstValue c v →
        ls = encodeValList lsL → us = encodeValList usL → lsL.length = usL.length →
        DeclZipPairs us ls subst →
        DeclInstantiateLevels v subst res →
        DeclReduces E Δ Γ (Val.con "Const" [name, ls]) res
    -- SPEC §5.1 R-PROJ
    | r_proj {E Δ : Val} {Γ : CtxData} {sn c ls cidx : Val} {i np nf : Int}
        {wargs : List Val} {r : Val} :
        DeclLookupKind E c (Val.con "CtorK" [sn, cidx, Val.int np, Val.int nf]) →
        (wargs.length : Int) = np + nf →
        i < nf → 0 ≤ np + i → wargs[(np + i).toNat]? = some r →
        DeclReduces E Δ Γ
          (Val.con "Proj" [sn, Val.int i, applyArgs (Val.con "Const" [c, ls]) wargs]) r
    -- SPEC §5.1 R-IOTA
    | r_iota {E Δ : Val} {Γ : CtxData} {c ls induct cn cls rules kflag rhs subst rhsInst : Val}
        {np nidx nmot nmin nf cnp : Int} {args margs : List Val} {m : Val} :
        DeclLookupKind E c (Val.con "RecK"
          [induct, Val.int np, Val.int nidx, Val.int nmot, Val.int nmin, rules, kflag]) →
        0 ≤ np + (nmot + (nmin + nidx)) →
        np + (nmot + (nmin + nidx)) < (args.length : Int) →
        args[(np + (nmot + (nmin + nidx))).toNat]? = some m →
        DeclDefEq E Δ Γ m (applyArgs (Val.con "Const" [cn, cls]) margs) →
        DeclFindRule cn rules (some (Val.con "Rule" [cn, Val.int nf, rhs])) →
        DeclCtorNumParams E cn cnp →
        (margs.length : Int) = cnp + nf →
        DeclRecLevelSubst E c ls subst →
        DeclInstantiateLevels rhs subst rhsInst →
        DeclReduces E Δ Γ (applyArgs (Val.con "Const" [c, ls]) args)
          (applyArgs
            (applyArgs
              (applyArgs rhsInst (takeList (np + (nmot + nmin)) args))
              (dropList cnp margs))
            (dropList (np + (nmot + (nmin + nidx)) + 1) args))
    -- SPEC §5.1 R-QUOT
    | r_quot {E Δ : Val} {Γ : CtxData} {c ls q qc qls m f a : Val} {pos : Int}
        {args margs : List Val} :
        DeclLookupKind E c (Val.con "QuotK" [q]) →
        ((q = Val.con "QLift" [] ∧ pos = 5) ∨ (q = Val.con "QInd" [] ∧ pos = 4)) →
        pos < (args.length : Int) →
        args[pos.toNat]? = some m →
        args[3]? = some f →
        DeclDefEq E Δ Γ m (applyArgs (Val.con "Const" [qc, qls]) margs) →
        DeclLookupKind E qc (Val.con "QuotK" [Val.con "QCtor" []]) →
        margs.length = 3 → margs[2]? = some a →
        DeclReduces E Δ Γ (applyArgs (Val.con "Const" [c, ls]) args)
          (applyArgs (Val.con "App" [f, a]) (args.drop (pos + 1).toNat))
    -- SPEC §6.1 C-NATLIT
    | r_natlit_zero {E Δ : Val} {Γ : CtxData} :
        DeclNatShapeOk E →
        DeclReduces E Δ Γ (Val.con "NatLit" [Val.int 0]) declNatZeroVal
    -- SPEC §6.1 C-NATLIT
    /-- Inverse zero-folding (`whnf-nat-value` in `kernel/literal.kc:267`):
        on well-typed terms `ls = Nil` by `DeclNatShapeOk` + `t_const`. -/
    | r_nat_zero_fold {E Δ : Val} {Γ : CtxData} {ls : Val} :
        DeclNatShapeOk E →
        DeclReduces E Δ Γ (Val.con "Const" [declNameNatZero, ls]) (Val.con "NatLit" [Val.int 0])
    -- SPEC §6.1 C-NATLIT
    | r_natlit_succ {E Δ : Val} {Γ : CtxData} {n : Nat} :
        DeclNatShapeOk E →
        DeclReduces E Δ Γ (Val.con "NatLit" [Val.int ↑(n + 1)])
          (declNatSuccVal (Val.con "NatLit" [Val.int ↑n]))
    -- SPEC §6.1 C-STRLIT
    | r_strlit {E Δ : Val} {Γ : CtxData} {cs : List Val} :
        DeclStrShapeOk E →
        DeclReduces E Δ Γ (Val.con "StrLit" [encodeValList cs]) (declStrExpandVal cs)
    -- SPEC §5.1 R-PROJ, BYTEARRAY-SHAPE
    | r_proj_bytearray {E Δ : Val} {Γ : CtxData} {bs : List Val} :
        DeclByteArrayShapeOk E →
        DeclReduces E Δ Γ
          (Val.con "Proj" [declNameByteArray, Val.int 0, Val.con "ByteArrayLit" [encodeValList bs]])
          (declByteArrayDataExpandVal bs)
    -- SPEC §5.1 R-PROJ, STR-SHAPE-32
    | r_proj_str32 {E Δ : Val} {Γ : CtxData} {cs : List Int} :
        DeclStrShape32Ok E →
        DeclReduces E Δ Γ
          (Val.con "Proj" [declNameString, Val.int 0, Val.con "StrLit" [declEncodeIntList cs]])
          (Val.con "ByteArrayLit" [declEncodeIntList (declUtf8Encode cs)])
    -- SPEC §5.3 R-NATOP, NATOP-VALID
    | r_natop {E Δ : Val} {Γ : CtxData} {op : DeclNatOp} {info : Val} {a b : Nat} :
        DeclEnvLookup E (declNatopName op) (some info) →
        DeclNatShapeOk E →
        (declNatopIsBool op = true → DeclBoolShapeOk E) →
        DeclTypedConstIn E (declNatopName op) (declNatopTypeVal op) true →
        (DeclConstValidated info ∨
         ∃ xs, DeclEnvMode E (Val.con "NatAssume" [xs]) ∧
               DeclMember (Val.con "Ext" [declNatopName op]) xs) →
        DeclReduces E Δ Γ
          (Val.con "App"
            [Val.con "App"
              [Val.con "Const" [declNatopName op, Val.con "Nil" []],
               Val.con "NatLit" [Val.int ↑a]],
             Val.con "NatLit" [Val.int ↑b]])
          (declNatopExpected op a b)
    -- SPEC §7.3 BYTEARRAYOP-VALID
    | r_bytearray_size {E Δ : Val} {Γ : CtxData} {info : Val} {bs : List Val} :
        DeclEnvLookup E declNameByteArraySize (some info) →
        DeclByteArrayShapeOk E →
        DeclTypedConstIn E declNameByteArraySize
          (Val.con "Pi" [declByteArrayTypeVal, declNatTypeVal]) true →
        DeclConstValidated info →
        DeclReduces E Δ Γ
          (Val.con "App"
            [Val.con "Const" [declNameByteArraySize, Val.con "Nil" []],
             Val.con "ByteArrayLit" [encodeValList bs]])
          (Val.con "NatLit" [Val.int ↑bs.length])
    -- SPEC §7.3 BYTEARRAYOP-VALID
    | r_bytearray_get {E Δ : Val} {Γ : CtxData} {info uinfo : Val} {bs : List Nat} {idx : Nat} :
        DeclEnvLookup E declNameByteArrayGetAsNat (some info) →
        DeclEnvLookup E declNameUInt8OfNat (some uinfo) →
        DeclByteArrayShapeOk E →
        DeclTypedConstIn E declNameByteArrayGetAsNat
          (Val.con "Pi" [declByteArrayTypeVal, Val.con "Pi" [declNatTypeVal, declNatTypeVal]]) true →
        DeclConstValidated info →
        DeclConstValidated uinfo →
        DeclReduces E Δ Γ
          (Val.con "App"
            [Val.con "App"
              [Val.con "Const" [declNameByteArrayGetAsNat, Val.con "Nil" []],
               Val.con "ByteArrayLit" [encodeValList (bs.map (fun b : Nat => Val.int ↑b))]],
             Val.con "NatLit" [Val.int ↑idx]])
          (Val.con "NatLit" [Val.int ↑(bs.getD idx 0)])

  /-- **Declarative Definitional Equality Judgment** `E; Δ; Γ ⊢ a ≡ b` (`SPECIFICATION.md §6`). -/
  inductive DeclDefEq : Val → Val → CtxData → Val → Val → Prop where
    -- SPEC §6 O-STR-1
    | weaken {E Δ : Val} {Γ' Γ : CtxData} {a b : Val} :
        CtxPrefix Γ' Γ → DeclDefEq E Δ Γ' a b → DeclDefEq E Δ Γ a b
    -- SPEC §6.1 C-REFL
    | c_refl {E Δ : Val} {Γ : CtxData} {a : Val} :
        DeclDefEq E Δ Γ a a
    -- SPEC §6.1 C-SYMM
    | c_symm {E Δ : Val} {Γ : CtxData} {a b : Val} :
        DeclDefEq E Δ Γ a b → DeclDefEq E Δ Γ b a
    -- SPEC §6.1 C-TRANS
    | c_trans {E Δ : Val} {Γ : CtxData} {a b c : Val} :
        DeclDefEq E Δ Γ a b → DeclDefEq E Δ Γ b c → DeclDefEq E Δ Γ a c
    -- SPEC §6.1 C-RED
    | c_red {E Δ : Val} {Γ : CtxData} {a b : Val} :
        DeclReduces E Δ Γ a b → DeclDefEq E Δ Γ a b
    -- SPEC §5.1 R-IOTA-K
    | r_iota_k {E Δ : Val} {Γ : CtxData} {induct c' ls' m mt mtype kterm kt : Val}
        {np p0 nidx all isRec isRefl lvl : Val} {margs : List Val} :
        DeclHasType E Δ Γ m mt →
        DeclDefEq E Δ Γ mt mtype →
        mtype = applyArgs (Val.con "Const" [induct, ls']) margs →
        DeclLookupKind E induct (Val.con "InductiveK"
          [p0, nidx, all, Val.con "Cons" [c', Val.con "Nil" []], isRec, isRefl, lvl]) →
        (∃ npI : Int, np = Val.int npI ∧ npI ≤ (margs.length : Int) ∧
          kterm = applyArgs (Val.con "Const" [c', ls']) (takeList npI margs)) →
        DeclHasType E Δ Γ kterm kt →
        DeclDefEq E Δ Γ kt mtype →
        DeclDefEq E Δ Γ m kterm
    -- SPEC §5.1 R-IOTA-ETA
    | r_iota_eta {E Δ : Val} {Γ : CtxData} {induct major mt mtype cinfo cname ls' : Val}
        {p0 : Int} {nidx all ctors isRec isRefl lvl : Val} {nf : Int} {ps projs : List Val} :
        DeclStructureLike E induct
          (Val.con "InductiveK" [Val.int p0, nidx, all, ctors, isRec, isRefl, lvl]) cinfo →
        DeclHasType E Δ Γ major mt →
        DeclDefEq E Δ Γ mt mtype →
        mtype = applyArgs (Val.con "Const" [induct, ls']) ps →
        (ps.length : Int) = p0 →
        DeclConstName cinfo cname →
        DeclCtorNumFields cinfo nf →
        DeclProjList induct major 0 nf projs →
        DeclDefEq E Δ Γ major (applyArgs (applyArgs (Val.con "Const" [cname, ls']) ps) projs)
    -- SPEC §6.1 C-SORT
    | c_sort {E Δ : Val} {Γ : CtxData} {u v : Val} :
        DeclLevelEquiv u v →
        DeclDefEq E Δ Γ (Val.con "Sort" [u]) (Val.con "Sort" [v])
    -- SPEC §6.1 C-CONST
    | c_const {E Δ : Val} {Γ : CtxData} {n ls ms : Val} :
        DeclLevelsEquiv ls ms →
        DeclDefEq E Δ Γ (Val.con "Const" [n, ls]) (Val.con "Const" [n, ms])
    -- SPEC §6.1 C-APP
    | c_app {E Δ : Val} {Γ : CtxData} {f g a b : Val} :
        DeclDefEq E Δ Γ f g → DeclDefEq E Δ Γ a b →
        DeclDefEq E Δ Γ (Val.con "App" [f, a]) (Val.con "App" [g, b])
    -- SPEC §6.1 C-LAM
    | c_lam {E Δ : Val} {Γ : CtxData} {da ba db bb oa ob : Val} :
        DeclDefEq E Δ Γ da db →
        DeclOpenBody ba Γ.depth oa →
        DeclOpenBody bb Γ.depth ob →
        DeclDefEq E Δ (Γ.push (Val.con "LocalDecl" [da])) oa ob →
        DeclDefEq E Δ Γ (Val.con "Lam" [da, ba]) (Val.con "Lam" [db, bb])
    -- SPEC §6.1 C-PI
    | c_pi {E Δ : Val} {Γ : CtxData} {da ba db bb oa ob : Val} :
        DeclDefEq E Δ Γ da db →
        DeclOpenBody ba Γ.depth oa →
        DeclOpenBody bb Γ.depth ob →
        DeclDefEq E Δ (Γ.push (Val.con "LocalDecl" [da])) oa ob →
        DeclDefEq E Δ Γ (Val.con "Pi" [da, ba]) (Val.con "Pi" [db, bb])
    -- SPEC §6.1 C-PROJ
    | c_proj {E Δ : Val} {Γ : CtxData} {sn i xa xb : Val} :
        DeclDefEq E Δ Γ xa xb →
        DeclDefEq E Δ Γ (Val.con "Proj" [sn, i, xa]) (Val.con "Proj" [sn, i, xb])
    -- SPEC §6.1 C-PROOF-IRREL
    | c_proof_irrel {E Δ : Val} {Γ : CtxData} {a b ta tta tb u : Val} :
        DeclHasType E Δ Γ a ta →
        DeclHasType E Δ Γ ta tta →
        DeclDefEq E Δ Γ tta (Val.con "Sort" [u]) →
        DeclLevelEquiv u (Val.con "Zero" []) →
        DeclHasType E Δ Γ b tb →
        DeclDefEq E Δ Γ ta tb →
        DeclDefEq E Δ Γ a b
    -- SPEC §6.1 C-ETA
    | c_eta {E Δ : Val} {Γ : CtxData} {da ba f ft fdom fcod oa ob : Val} :
        DeclHasType E Δ Γ f ft →
        DeclDefEq E Δ Γ ft (Val.con "Pi" [fdom, fcod]) →
        DeclDefEq E Δ Γ da fdom →
        DeclOpenBody ba Γ.depth oa →
        DeclOpenBody (Val.con "App" [f, Val.con "BVar" [Val.int 0]]) Γ.depth ob →
        DeclDefEq E Δ (Γ.push (Val.con "LocalDecl" [da])) oa ob →
        DeclDefEq E Δ Γ (Val.con "Lam" [da, ba]) f
    -- SPEC §6.1 C-ETA-STRUCT
    | c_eta_struct {E Δ : Val} {Γ : CtxData} {x t c ls sname cidx k cinfo tt ty tx : Val}
        {np nf : Int} {args : List Val} :
        t = applyArgs (Val.con "Const" [c, ls]) args →
        DeclLookupKind E c (Val.con "CtorK" [sname, cidx, Val.int np, Val.int nf]) →
        DeclStructureLike E sname k cinfo →
        (args.length : Int) = np + nf →
        DeclHasType E Δ Γ t tt → DeclDefEq E Δ Γ tt ty →
        DeclHasType E Δ Γ x tx → DeclDefEq E Δ Γ tx ty →
        (∀ (j : Nat) (b : Val), (dropList np args)[j]? = some b →
          DeclDefEq E Δ Γ (Val.con "Proj" [sname, Val.int (j : Int), x]) b) →
        DeclDefEq E Δ Γ x t
    -- SPEC §6.1 C-UNIT
    | c_unit {E Δ : Val} {Γ : CtxData} {a b ta0 ta tb n ls ind cinfo : Val} {targs : List Val} :
        DeclHasType E Δ Γ a ta0 → DeclDefEq E Δ Γ ta0 ta →
        ta = applyArgs (Val.con "Const" [n, ls]) targs →
        DeclStructureLike E n ind cinfo →
        DeclCtorNumFields cinfo 0 →
        DeclHasType E Δ Γ b tb → DeclDefEq E Δ Γ ta tb →
        DeclDefEq E Δ Γ a b
    -- SPEC §6.1 C-ETA
    | c_eta_pi {E Δ : Val} {Γ : CtxData} {f g ft gt : Val} :
        DeclHasType E Δ Γ f ft →
        DeclHasType E Δ Γ g gt →
        DeclPiEtaRel E Δ Γ ft gt f g →
        DeclDefEq E Δ Γ f g
    -- SPEC §6.1 C-ETA-STRUCT
    | c_eta_struct_partial {E Δ : Val} {Γ : CtxData} {x t c ls sname cidx k cinfo ty tx : Val}
        {np nf : Int} {args : List Val} :
        t = applyArgs (Val.con "Const" [c, ls]) args →
        DeclLookupKind E c (Val.con "CtorK" [sname, cidx, Val.int np, Val.int nf]) →
        DeclStructureLike E sname k cinfo →
        (args.length : Int) < np + nf →
        DeclHasType E Δ Γ t ty →
        DeclHasType E Δ Γ x tx → DeclDefEq E Δ Γ tx ty →
        DeclEtaStructPartialRel E Δ sname c ls np nf Γ ty x args →
        DeclDefEq E Δ Γ x t
    -- SPEC §6.1 C-UNIT
    | c_unit_like {E Δ : Val} {Γ : CtxData} {a b ta tb : Val} :
        DeclHasType E Δ Γ a ta →
        DeclUnitLikeTypeRel E Δ Γ ta →
        DeclHasType E Δ Γ b tb →
        DeclDefEq E Δ Γ ta tb →
        DeclDefEq E Δ Γ a b
end

end Lean4Lisp.Proofs.DeclTT
