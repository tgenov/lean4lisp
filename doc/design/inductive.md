# Design: inductive types, recursors, projections, quotients

Status: design for Milestone 3, 2026-12-01. It is normative for the implementation. Where it differs from SPECIFICATION.md, update the specification in the same change.

Implementations: `kernel/inductive.kc` and `kernel/quot.kc` (the KC kernel; encoding in `kernel/encoding.md` §5, §6, ENC-8), and `src/kernel/inductive.lisp`, `src/kernel/quot.lisp` (the CL prototype, used as the differential oracle). Both follow this document and check in the same order.

Governing principle: **the export file is untrusted**. The kernel derives every fact it can from the inductive types and the constructor types. Then it compares the derived facts with the redundant data in the export. Any mismatch gives REJECTED.

## 1. Kernel input

```
inductive-decl:
  level-params : (u1 ... un)            distinct names
  num-params   : p                      untrusted: checked against every type
  types        : ((I_1 T_1 (ctor ...)) ... (I_m T_m (ctor ...)))
  ctor         : (c C)                  name and type
```

The shell builds this from the export record `{"inductive": {types, ctors, recs}}`. The shell also passes the export's redundant data for comparison (§6):

- for types: `all`, `numIndices`, `isRec`, `isReflexive`, `numNested`, `ctors`;
- for ctors: `induct`, `cidx`, `numParams`, `numFields`;
- for recs: everything.

## 2. Checks on the types (rule tags I-TYPE, I-MUTUAL)

For each I_j:

1. **I-FRESH.** The name is fresh. So are its constructors and `I_j.rec`.
2. **I-CLOSED.** T_j is closed, with no fvars.
3. **I-TYPE.** `us; · ⊢ T_j : Sort s`. Then take the telescope of T_j with `whnf` at each step: `Π (params : P) (indices : X), Sort ℓ_j`. It must have at least p binders before the sort.
4. **I-MUTUAL.**
   - All types have p parameters with pairwise definitionally equal types. Instantiate them with the same fvars.
   - All result levels are equivalent: `ℓ_j ≡ ℓ_1`. Call the common level ℓ.

After these checks, add each I_j to a *local extension* of the environment as a constant of kind `:inductive`. Constructor checks use this extension. The extension enters the real environment only after all checks pass (ENV-1).

## 3. Checks on each constructor (I-CTOR, I-POS, I-UNIV)

Constructor c of I_k with type C:

1. **Closed.** C is closed. `us; · ⊢ C : Sort _` holds in the local extension.
2. **Parameters.** Telescope C with whnf.
   - The first p binder types are definitionally equal to the parameter types, under the same parameter fvars.
   - The parameter fvars are substituted, so the fields see the *same* fvars as the type.
3. **Fields.** The remaining binders are the fields `b_1 … b_n`. For each field type F_i:
   - **I-UNIV.** `F_i : Sort s_i`, and `s_i ≤ ℓ`, unless `ℓ ≡ 0`. A Prop inductive can have fields of any universe.
   - **I-POS (strict positivity).** Let `occ(e)` mean "some I_j occurs in e". Run `pos(F_i)`:
     - Compute `w := whnf(F_i)`.
     - If `occ(w)` is false: OK.
     - If w is `Π (y : D), E`: require `occ(D)` false, then `pos(E[y])`.
     - If w is `I_j a_1 … a_q`: the first p arguments must be *syntactically* the parameter fvars (expr-equal), and no index argument may contain an occurrence.
     - Otherwise: REJECT (non-positive occurrence). Nested occurrences were translated before the checks (§9); an untranslated one in a parameter argument of an existing inductive gives UNSUPPORTED (§9.2).
4. **I-RESULT.** The telescope body is `I_k params idx`. The head must be the constant I_k with exactly the level-param list `us` (as `param` levels). The params must be exactly the parameter fvars. No index may contain an occurrence of any block type.

Derived data per constructor: `cidx` (position within I_k's list), `numFields = n`, and which fields are recursive. A field is recursive when the result of its whnf telescope is some `I_j …`.

## 4. Elimination universe (I-ELIM)

`elim-to-any-sort?` is true when one of these holds:

- (a) `1 ≤ ℓ` for all valuations: `level<= 1 ℓ`. The type never lives in Prop.
- (b) ℓ may be 0, and all of the following hold:
  - the block has exactly one type;
  - the type has zero constructors, **or** exactly one constructor whose every field b_i is either
    - a proof (`whnf(infer F_i) = Sort 0`, i.e. its sort level ≡ 0), or
    - an fvar that occurs *directly* as one of the index arguments of the constructor's result type.

Otherwise the recursor eliminates only into Prop.

- [MATH] This rule is required for consistency. Large elimination from Or would refute proof irrelevance.
- [LEAN] Lean's test for "ℓ is never zero" is syntactic. Ours is semantic and complete. It is the same kind of divergence as D-1.

## 5. Recursor construction (I-REC)

Notation:

- `us`: the inductive's level params.
- `u`: a fresh elimination level param, present only when `elim-to-any-sort?`.
- The universe of the motives is `Sort u` or `Prop`.

For each I_j in the block, define `I_j.rec.{[u,] us}` with the type

```
Π (params : P)
  (motive_1 : Π (idx : X_1) (t : I_1 params idx), Sort u) … (motive_m : …)
  (minor_c : …) for each ctor c of I_1, then of I_2, …  (block order)
  (idx : X_j) (t : I_j params idx),
  motive_j idx t
```

Minor for constructor c of I_k, with fields `b_1 … b_n` and result `I_k params idx_c`:

```
Π (b_1 : F_1) … (b_n : F_n)
  (ih_i : Π (ys : Y_i), motive_{m_i} idx'_i (b_i ys))   for each recursive field i, in order
  , motive_k idx_c (c params b_1 … b_n)
```

Here the recursive field i has the whnf telescope `Π (ys : Y_i), I_{m_i} params idx'_i`.

Rule for c (the `rules` entry): `nfields = n`, and

```
rhs = λ (params) (motives) (minors) (b_1 … b_n),
        minor_c b_1 … b_n
          (λ (ys : Y_i), I_{m_i}.rec params motives minors idx'_i (b_i ys))  for each recursive i
```

The `rhs` takes the recursor's level params `[u,] us`. Iota instantiates them with the levels of the `rec` occurrence.

**K-like (I-K).** `k = true` iff all of these hold:

- ℓ ≡ 0;
- the block has one type;
- that type has exactly one constructor;
- the constructor has zero fields.

## 6. Comparison with the export (I-EXPORT)

The comparison is strict. It tolerates only:

- binder names and binder info;
- the *name* of the elimination level param. The export chooses it (Lean uses `u`, or `u_1`, … when that name is taken). Read it from the export's `levelParams` (it must come first and must not be in `us`), and generate with that name.

Checks:

- `all` lists equal the block names in order.
- Per type: `numParams = p`, `numIndices`, `isRec`, `isReflexive`, `numNested`, and the `ctors` list equal the derived values.
- Per ctor: `induct`, `cidx`, `numParams`, `numFields`, and the type (the input, so nothing to compare).
- Per rec:
  - the name is `I_j.rec`, and there is exactly one rec per block type, plus one `I_1.rec_k` per auxiliary type of a nested block (§9);
  - `levelParams` as above;
  - `numParams`, `numIndices`, `numMotives`, `numMinors` and `k` are equal;
  - `type ≡ generated type` (defeq; syntactic equality is expected and should be tried first);
  - the rules are the same ctors in the same order, with `nfields` equal and `rhs ≡ generated rhs`.
- No other declaration may appear in the record (`orphan-ctor`, `orphan-rec`, `extra-rec`).

On success, the environment receives the generated objects, not the exported ones. The comparison is a consistency check on the input. Soundness depends only on the generated objects.

`isReflexive`: some recursive field has a Π telescope, i.e. at least one `ys`. Both `isRec` and `isReflexive` are properties of the whole block (Lean v4.36.0; SPECIFICATION.md §7.7).

## 7. Iota reduction (R-IOTA, R-IOTA-K)

In `whnf-core`, consider an application whose head is `I.rec.{ls}` with args a. Let `major-idx = p + nmotives + nminors + nindices`. If `|a| > major-idx`:

1. If the rec is K-like (before the whnf of the major premise, as the reference kernel; ADR-032):
   - Build `k := c params` from the args of `whnf(infer(major))`, with c the unique constructor.
   - If `infer(k) ≡ infer(major)`, replace the major premise by k.
   - [MATH] Without this index check, K-iota is unsound (R-K-5).
2. Compute `w := whnf(major)`.
3. If w is a structure-like non-Prop value that is not a constructor application, use structure eta: `w := c params (proj I 0 w) … (proj I (n-1) w)`.
4. If w is `c' params' fields` with c' a constructor of this block and exactly `p + nfields(c')` args:
   - Let `rhs := rule(c').rhs[us := ls]`.
   - Reduce to `rhs a[0 … p+nmotives+nminors-1] fields a[major-idx+1 …]`.
5. Otherwise: no reduction.

Literal majors (Nat literal → `Nat.succ`/`Nat.zero` form) come in milestone M2-LIT.

## 8. Structures, projections, eta (T-PROJ, R-PROJ, C-ETA-STRUCT, C-UNIT)

**Structure-like:**

- a non-recursive inductive (isRec is block-wide, so this is a member of a non-recursive block; an earlier version of this design also required a single-type block, but Lean v4.36.0 allows projections out of a member of a non-recursive mutual block: SPECIFICATION.md §4.9);
- with exactly one constructor;
- with zero indices.

**T-PROJ.** For `proj S i e`:

1. Compute `whnf(infer e) = S.{ls} params`. The head must be S.
2. S must be projectable: one constructor and zero indices; the block may be recursive (ADR-033). The eta rules below still need structure-like.
3. Require `i < numFields`.
4. Instantiate the ctor type with ls and params.
5. Walk the fields. Field j < i is replaced by `proj S j e`.
6. The result is the type of field i.
7. If `S params : Prop` (its sort ≡ 0) and the type of field i is not a proof, REJECT (`proj-of-prop`).
   - [LEAN] The reference kernel rejects even when earlier data fields are only used dependently. Follow the arena tests `proj-of-*-prop`.

**R-PROJ.** `proj S i e ~> arg_{p+i}` when `whnf(e) = c params fields`.

**C-ETA-STRUCT.** `s ≡ t` when all of these hold:

- t is `c params fields` with S structure-like;
- S is not a Prop;
- `infer s ≡ infer t`;
- for every i, `proj S i s ≡ field_i`.

Try both directions.

**C-UNIT.** `s ≡ t` when `whnf(infer s)` is `S …` with S having zero indices and one constructor with zero fields, and `infer s ≡ infer t`.

## 9. Nested inductives (I-NESTED)

Status: implemented 2026-12-01 in `kernel/nested.kc` (KC kernel) and `src/kernel/nested.lisp` (CL prototype, second delivery). Rules: SPECIFICATION.md §7.7.1. The correctness argument is an [ASSUMPTION] outside the published metatheory (SOUNDNESS.md R-META).

A field such as `List I` is a *nested occurrence*: a subterm `J.{ls} As idx` of a constructor type where J is an inductive of E and a block type occurs in the parameter arguments `As`. The kernel follows the reference kernel (`elim_nested_inductive`): translate, check, translate back.

### 9.1 Translation

1. Open the p parameters of the first type with fvars ps (syntactically). Open each constructor type with ps (its first p binders must be manifest Πs). If one of these is not possible, there is no translation; the block is checked as it is.
2. Walk each constructor body top-down, function before argument, binder domain before body. At each subterm `J.{ls} As idx` with J an inductive of E, `|As| = nparams(J)`, and a block type (or an auxiliary type) in As:
   - REJECT if some `As_i` has a loose bound variable (it mentions a field) [LEAN: "nested inductive datatypes parameters cannot contain local variables"], or if `|ls|` is not the level arity of J;
   - if an auxiliary type for `J.{ls} As` (syntactic equality) exists, reuse it;
   - else create one auxiliary type for **each** member J' of J's block, in block order: type `Π ps, T_J'[ls][As]`, constructors `aux'.s : Π ps, C[ls][As]` for each constructor C of J' (s is the last component of the name);
   - replace the subterm by `aux.{us} ps idx`, and do not walk into it.
3. Worklist: the constructors of the original types in block order, then those of each auxiliary type in creation order. The constructors of an auxiliary type can contain more nested occurrences (Array I → List I) and references to existing auxiliary types (List (List I)).
4. The auxiliary names are internal and fresh (`I_1.aux_k`, with their constructors and recursors not in E). They never enter E.

Facts from Lean v4.36.0 exports (fixture `test/data/export/inductive/lean-nested.ndjson`):

| Block | Auxiliary types, in order | Recursors |
|---|---|---|
| `Tree.node : List Tree → Tree` | List Tree | Tree.rec, Tree.rec_1 |
| `ATree.node : Array (ATree α) → ATree α` | Array (ATree α), List (ATree α) | ATree.rec, ATree.rec_1 (Array), ATree.rec_2 (List) |
| `LL.mk : List (List LL) → LL` | List (List LL), List LL | LL.rec_1, LL.rec_2 |
| `MT.mk : List MU → MT`, `MU.mk : Option MT → MU` | List MU, Option MT | MT.rec, MU.rec, MT.rec_1, MT.rec_2 |
| `PT.mk : Nat → List (Prod PT PT) → PT` | List (Prod PT PT), Prod PT PT | PT.rec_1, PT.rec_2 |
| `MJ.mk : OdL MJ → MJ` (OdL in a mutual block with EvL) | EvL MJ, OdL MJ | MJ.rec_1 (EvL), MJ.rec_2 (OdL) |

- The auxiliary recursors are named after the **first** type of the block (`MT.rec_1`, also in the block of MU).
- `numNested` = the number of auxiliary types, on every type of the block. `isRec` and `isReflexive` are those of the translated block (`RT.mk : (Nat → List RT) → RT` is reflexive).
- The motives are `motive_1 … motive_{m+n}`: the original types, then the auxiliary types. The minors follow the same order.
- Each recursor's `all` is the original names only.
- The export does not sort the recursors (ATree: rec, rec_2, rec_1). I-EXPORT matches them by name.

### 9.2 Check

The translated block is an ordinary mutual block. §2–§5 apply to it unchanged: I-UNIV, I-POS, I-ELIM (a Prop block with a nested occurrence has more than one type, so it eliminates only into Prop), I-K (never K-like) and I-REC.

I-POS: after the translation, an occurrence of a block type in a parameter argument of an inductive of E is one that only whnf exposes (for example `MyList I` with `MyList := List`). It gives UNSUPPORTED. An occurrence in an index argument of an inductive of E is not positive: REJECT.

### 9.3 Translation back

For each generated recursor (type, rule rhs, rule type), open the p parameter binders with fvars ps' and replace:

- `aux ps' rest` by `J.{ls} As[ps := ps'] rest`;
- `aux.s ps' rest` by `J.c.{ls} As[ps := ps'] rest`;
- `aux.rec` by `I_1.rec_k`.

The rules of `I_1.rec_k` are for J's constructors, in J's order. Its major premise type (`recursor-val-induct`) is J, so R-IOTA-ETA uses J's structure eta (Array, Prod). R-IOTA takes the field offset from the constructor's own parameter count (`List.cons` has 1 parameter, `Tree.rec_1` has 0).

### 9.4 Checks after the translation back

1. Each original constructor type is a type, and its parameter types are definitionally equal to the parameter types (R-NEST-1: the translation can drop an argument of As).
2. The translation back of each translated constructor body is syntactically the original body (INVARIANT).
3. No auxiliary name remains (INVARIANT).
4. Self-check of the translated-back recursors (§5) in an extension of E with only the original types, the original constructors and these recursors (INVARIANT).
5. I-FRESH for the names `I_1.rec_k`.
6. I-EXPORT (§6) against the original block: per type `numNested` = number of auxiliary types; one recursor claim for each `I_j.rec` and each `I_1.rec_k`.

E receives the original types (with the flags of the translated block), the original constructors and the translated-back recursors.

## 10. Quotients (Q-INIT, R-QUOT)

When the export contains `quot` records:

1. Require that `Eq` exists as an inductive with exactly this shape:
   - `Eq.{u} : {α : Sort u} → α → α → Prop`;
   - one constructor `Eq.refl.{u} : ∀ {α : Sort u} (a : α), Eq a a`.
2. Add the four constants with the fixed types below. Each exported `quot` record's name, levelParams, type and kind must match exactly (up to binder names and info).

```
Quot.{u}        : {α : Sort u} → (r : α → α → Prop) → Sort u
Quot.mk.{u}     : {α : Sort u} → (r : α → α → Prop) → α → Quot r
Quot.lift.{u,v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β)
                  → (∀ a b, r a b → Eq (f a) (f b)) → Quot r → β
Quot.ind.{u}    : {α : Sort u} → {r : α → α → Prop} → {β : Quot r → Prop}
                  → (∀ a, β (Quot.mk r a)) → ∀ q, β q
```

R-QUOT:

- `Quot.lift α r β f h q ~> f a` when `whnf q = Quot.mk α' r' a`. Extra args are reapplied.
- `Quot.ind α r β h q ~> h a`, in the same way.

`Quot.sound` is an ordinary axiom from the library.

## 11. Tests required

- **Unit, accepted:** Nat-like, List-like (parameter), Vector-like (index), Eq, And, Or, Exists, False, True, Unit, a mutual pair (Even/Odd), Acc (reflexive).
- **Unit, rejected:**
  - non-positive (`(I → Nat) → I`);
  - universe too big (Type field in a Type-level inductive);
  - params not uniform;
  - result is the wrong type;
  - index mentions I;
  - duplicate names.
- **Generated recursor:** compare with Lean's printed form for the cases above (record the expected types as data).
- **Large elimination:** Or, Exists → Prop only. Eq, And, True, False → any sort.
- **Iota:** `Nat.rec` on `succ (succ zero)`; `List.rec`; K on `Eq.rec` with matching and non-matching indices.
- **Arena `bad/` tests in this area** (all must be REJECTED or UNKNOWN):
  - `orphan-ctor`, `orphan-rec`, `inductive-forged-all`, `inductive-split-all`, `extra-rec`;
  - `nat-rec-k-lie`, `rec-k-lie`, `nat-rec-rules`, `rec-rule-wrong-arg`, `rec-missing-ih`, `unit-rec-rule`;
  - `ctor-num-fields`, `inductive-undeclared-universe`, `large-elim-*`, `proj-*`, `quot-bad-type`.
- **Mutants:** drop the positivity check; drop I-UNIV; set K by trusting the export; skip the K index check; skip the rhs comparison; the `nested-*` mutants of §9.
- **Nested (§9):** List-of-I tree, Array-of-I, nested in a mutual block, nested through two levels, nesting through a mutual J; rejections (a field in a parameter argument, an index occurrence, a negative occurrence, a wrong level count, an ill-typed parameter argument that the translation drops); the generated recursors are syntactically equal to Lean's (`lean-nested.ndjson`); arena `nested-*` and `rec-rule-proof-irrel-nested` are rejected.
