# Lean4Lisp Specification

Status: Milestone 3 (in progress), 2026-12-01.

This document states the logical rules that the checker implements. It also states the rules that the checker does not implement yet. The code cites the section numbers and rule tags of this document. Do not renumber sections. Do not rename tags.

## Classification tags

Each requirement has one tag:

| Tag | Meaning |
|---|---|
| [MATH] | Required for soundness of the type theory. |
| [LEAN] | Required for compatibility with the Lean 4 reference kernel. Not required for soundness. |
| [ARCH] | An architectural decision of this project. See ARCHITECTURE.md. |
| [PERF] | An optimisation. It must not change any verdict. |
| [ASSUMPTION] | An unproven assumption. SOUNDNESS.md lists each one. |
| [SRC-K] | Recalled from the C++ reference kernel, not from a written source. Verify it before relying on it. |

## Sources

- [BOOK] *Type Checking in Lean 4*, https://ammkrn.github.io/type_checking_in_lean4/. Notes: `doc/research/kernel-rules.md`.
- [L4L] M. Carneiro, *Lean4Lean*, arXiv 2403.14064v3. Notes: `doc/research/kernel-rules.md`.
- [EXT] Lean reference manual, *External Kernels* and *Validating Proofs*. Notes: `doc/research/export-and-arena.md`.
- [ARENA] `leanprover/lean-kernel-arena`, commit e38a7d3. Notes: `doc/research/export-and-arena.md`.

---

## §1 Scope

### §1.1 Target

- The target is the logical kernel of Lean 4 as of release **v4.36.0**. The arena builds its tests with this release [ARENA].
- The input format is the official export format, **version 3.1.0** [EXT]. See §8.

### §1.2 In scope

The checker validates declarations against a global environment. In scope:

- Expressions: bound variables, sorts, constants, application, λ, Π, let, literals, projections. mdata is transparent.
- Universe levels with parameters, `max`, `imax`, and equivalence.
- Type inference and definitional equality.
- Declarations: axiom, definition, theorem, opaque, quotient, inductive (with constructors and recursors).
- Axiom tracking and an axiom policy.

### §1.3 Out of scope

These are excluded:

- Lean source parsing.
- Elaboration, tactics and metaprogramming.
- Code generation.
- Native evaluation (`Lean.reduceBool`, `Lean.reduceNat`, `_native` axioms) [L4L §3.2.3].

Unsafe and partial declarations are also excluded (§7.8).

### §1.4 Milestone 1 coverage

| Construct | Status |
|---|---|
| bvar, fvar, sort, const, app, λ, Π, let | Implemented |
| Nat and String literals | Implemented (M2-LIT, §4.8, §5.3, §6.1). Accelerated Nat operations: validated or reported (§5.3, §9.5). |
| Projections | Implemented (M3, §4.9) |
| axiom, definition, theorem, opaque | Implemented (opaque since M2) |
| Proof irrelevance (C-PROOF-IRREL) | Implemented (M2) |
| inductive (non-nested) with generated recursors | Implemented (M3, §7.7) |
| nested inductive | Implemented by translation to a mutual block (M3 stage 5, §7.7.1, [ASSUMPTION]). An occurrence that only whnf exposes: UNSUPPORTED. |
| quot | Implemented (M3, §7.6) |
| Export format reader | Implemented (§8) |

An unsupported construct never yields ACCEPTED [ARCH].

---

## §2 Notation and judgments

### §2.1 Contexts

| Symbol | Meaning |
|---|---|
| E | Global environment: a finite map from names to checked constants. |
| Δ | The universe parameters of the declaration under check. A list of distinct names. |
| Γ | Local context: a list of entries `x : A` or `x : A := v`. |

### §2.2 Judgments

| Judgment | Meaning |
|---|---|
| `Δ ⊢ l ok` | Every parameter of level l is in Δ. |
| `l ≤ l'`, `l == l'` | Level order and level equivalence (§3.2). |
| `E; Δ; Γ ⊢ e : T` | e has type T. We write `Γ ⊢ e : T` when E and Δ are fixed. |
| `E; Δ; Γ ⊢ e ≡ e'` | e and e' are definitionally equal. |
| `e ~> e'` | e reduces to e' in one head step (§5). `~>*` is the reflexive-transitive closure. |
| `E ⊢ d ok` | Declaration d is valid in E. |

### §2.3 Rule notation

Each rule is written as premises, then `⟹`, then a conclusion. Premises run left to right in the order the checker runs them. In the code, each typing rule is one `DEFRULE` form (`src/kernel/rules.lisp`, `src/kernel/infer.lisp`). Each reduction, conversion and declaration rule is one `DEFRULE-DOC` entry. `make rules` prints the registry.

### §2.4 Binding

[ARCH] Bound variables are de Bruijn indices. The checker opens a binder by substituting a fresh free variable (locally nameless, ARCHITECTURE.md ADR-002).

- `B[a/x]` is capture-avoiding substitution of a for the outermost bound variable of B.
- Binder names and binder info have no logical meaning [MATH].
- Two terms that differ only in binder names are identical (alpha-equivalence is syntactic equality).
- Free variables appear only in terms that the checker builds. Input never contains them (§7, D-CLOSED).

---

## §3 Universe levels

### §3.1 Syntax

```
l ::= zero | succ l | max l l | imax l l | param n
```

We write `n` for `succ^n zero` and `l+k` for `succ^k l`.

### §3.2 Semantics and judgments

[MATH] A valuation V maps each parameter name to a natural number. The value of a level under V is:

```
[zero]V     = 0
[succ l]V   = [l]V + 1
[max a b]V  = max([a]V, [b]V)
[imax a b]V = 0               if [b]V = 0
            = max([a]V, [b]V) otherwise
[param p]V  = V(p)
```

The judgments are:

- `a ≤ b` iff `[a]V ≤ [b]V` for every valuation V.
- `a == b` iff `a ≤ b` and `b ≤ a`.

This is the extensional definition of [L4L §2.1].

**Well-scopedness [MATH].** `Δ ⊢ l ok` iff `params(l) ⊆ Δ`. Every level in a sort or a constant instance must be well scoped. Without this check, an uninstantiated parameter leaks into the environment [BOOK; L4L].

### §3.3 Decision procedure

[ARCH] The procedure is complete and sound for the semantics of §3.2 (ARCHITECTURE.md ADR-004). The implementation is `level<=` and `level-equiv` in `src/kernel/level.lisp`.

**Zero status (lemma L-ZERO).** The zero status st(l) ∈ {Z, P, U} of a level is defined by syntax, for levels that may contain parameters:

- st(`zero`) = Z, st(`succ _`) = P, st(`param p`) = U;
- st(`max x y`) = P if st(x) = P or st(y) = P; Z if st(x) = st(y) = Z; U otherwise;
- st(`imax x y`) = st(y).

*Lemma L-ZERO.* If st(l) = Z then `[l]V = 0` for every V; if st(l) = P then `[l]V ≥ 1` for every V.

*Proof sketch.* By induction on l, with the clauses of §3.2: `[succ x]V ≥ 1`; `[max x y]V` is at least each side and is 0 when both are 0; `[imax x y]V` is 0 when `[y]V = 0` and at least `[y]V` otherwise. U claims nothing. st does not depend on the order of the arguments of `max`. The procedure `%zero-status` (`zero-status` in KC) computes st.

The *zero-relevant parameters* zr(l) are the parameters at the positions that st reads: zr(`zero`) = zr(`succ _`) = ∅; zr(`param p`) = {p}; zr(`max x y`) = ∅ if st(`max x y`) = P, else zr(x) ∪ zr(y); zr(`imax x y`) = zr(y).

*Lemma L-ZR.* Let σ replace each p ∈ zr(l) by `zero` or by `succ p` (and any other parameters by anything). Then st(l[σ]) ∈ {Z, P}.

*Proof sketch.* By induction on l. A replaced parameter gets status Z or P. Substitution keeps the status Z of `zero` and P of `succ _`, so it keeps Z and P of every subterm (st reads no position below a `succ` and no left argument of an `imax`). For `max x y` with st P, one side keeps P. Otherwise both sides are decided by induction, so `max` is too. For `imax x y`, y is decided by induction.

**Step 1: case split.** Let P be the union of zr(r) over the right argument r of every `imax` in a or in b, nested ones included (ADR-037). Take one p ∈ P. Every valuation has V(p) = 0 or V(p) ≥ 1.

- Branch 0: substitute `zero` for p on both sides.
- Branch S: substitute `succ p` for p on both sides.

The map V ↦ V' with V'(p) = V(p) − 1 is a bijection from the valuations with V(p) ≥ 1 onto all valuations. Branch S under V' has the same values as the original under V. So `a ≤ b` holds iff it holds in both branches. This holds for any choice of P; the choice only decides whether imax can be removed afterwards. Repeat for each p ∈ P.

After all of P is replaced, L-ZR gives st(r) ∈ {Z, P} for the right argument r of every `imax`: a replacement for another `imax` only turns U into Z or P (L-ZR's induction). By L-ZERO, each `imax x r` becomes `zero` (st(r) = Z) or `max x r` (st(r) = P). After this the level contains no `imax`. If an `imax` right argument still had status U, step 2 would signal an internal error (INVARIANT, KC abort), never guess; L-ZR shows this does not happen.

Example: in `imax u (imax v 0)` the right argument has st Z and zr ∅, so P = ∅ and the level is 0 without a split. Splitting on every parameter of every right argument (the earlier rule) gives the same answer with 2^|P| times the work; Lean's `mk_imax` folds `imax u 0` to 0 in the same way [SRC-K].

**Step 2: normal form.** Every `imax`-free level denotes `max(c, p₁+k₁, …, pₙ+kₙ)`: one constant c ≥ 0, and at most one offset per distinct parameter. The procedure computes it by structural recursion:

- `succ` adds 1 to every entry.
- `max` takes the pointwise maximum.

This is valid because `succ (max x y) = max (succ x) (succ y)`, and `max` is associative, commutative and idempotent.

**Step 3: comparison.** For normal forms A = `max(c, pᵢ+kᵢ)` and B = `max(d, qⱼ+mⱼ)`, A ≤ B for every valuation iff:

- (a) `c ≤ max(d, m₁, …, mₘ)`, and
- (b) for each `pᵢ+kᵢ` in A there is an entry `qⱼ+mⱼ` in B with `qⱼ = pᵢ` and `mⱼ ≥ kᵢ`.

*Proof sketch.*

- (⇐) Under any V, each entry of A is at most some entry of B. Case (a): every entry of B is at least its offset, so `max(d, mⱼ) ≤ [B]V`. Case (b): `pᵢ+kᵢ ≤ pᵢ+mⱼ`.
- (⇒) If (a) fails, the all-zero valuation is a counterexample. If (b) fails for `pᵢ+kᵢ`, set V(pᵢ) larger than every constant and offset in B, and set every other parameter to 0. B's value then has no dominating entry, so `[A]V > [B]V`.

**Resource bound.** The procedure makes at most 2^|P| comparisons, P as in step 1. If |P| exceeds `*level-split-limit*` (default 16), it signals RESOURCE-EXHAUSTED (verdict UNKNOWN) [ARCH]. It never guesses.

**Divergence D-1.** The reference kernel uses a normalisation procedure that may be incomplete [SRC-K]. Our procedure can accept a level equation that Lean rejects, but only if the equation is semantically valid. SOUNDNESS.md records this as D-1.

Evidence: tests `level-oracle-agreement`, `level-equiv-is-equivalence`, `level-leq-stable-under-substitution`, `level-leq`, `level-zero-status-sound`, `level-split-set-agrees-with-full-split`, `r-lvl-1-imax-zero-chains-need-no-split`, `r-lvl-1-split-set-is-zero-relevant`.

---

## §4 Typing rules

All rules below are [MATH] unless marked otherwise.

- The checker has one inference mode, and that mode always checks every premise [ARCH] (SOUNDNESS.md R-K-4).
- The checker infers a type; it does not check against an expected type. Checking `e : T` means inferring T' and requiring `T ≡ T'` (`check-expr`, declarative rule **T-CONV**: `Γ ⊢ e : T'` and `T' ≡ T` ⟹ `Γ ⊢ e : T`).
- "whnf" is weak-head normalisation (§5).
- `Γ ⊢ e : Sort u` written as a premise means: infer T, then whnf T must be `Sort u`. Otherwise REJECT (`ensure-sort`).

### §4.1 Sorts — T-SORT

```
Δ ⊢ u ok
──────────────────────────
Γ ⊢ Sort u : Sort (succ u)
```

`Sort 0` is `Prop`. `Sort 1` is `Type`. There is no rule `Type : Type`. Test: `typing-sort`.

### §4.2 Constants — T-CONST

```
(c.{u₁…uₙ} : T) ∈ E     |ls| = n     Δ ⊢ lsᵢ ok  for each i
────────────────────────────────────────────────────────────
Γ ⊢ c.{ls} : T[ls/us]
```

- An unknown constant is a REJECT.
- A wrong number of levels is a REJECT. This covers arena tests `const-level-arity` and `constlevels`.
- [LEAN] A safe declaration must not reference an unsafe or partial constant (§7.8, V-6).

Tests: `decl-constant-level-arity`, `decl-unknown-constant`.

### §4.3 Variables — T-VAR

```
(x : A) ∈ Γ   or   (x : A := v) ∈ Γ
───────────────────────────────────
Γ ⊢ x : A
```

[ARCH] Each free variable carries its type, so the rule is a field read. A loose bound variable during inference is malformed input (MALFORMED).

### §4.4 Dependent function types — T-PI

```
Γ ⊢ A : Sort u     Γ, x:A ⊢ B : Sort v
──────────────────────────────────────
Γ ⊢ (Πx:A. B) : Sort (imax u v)
```

`imax` makes Prop impredicative: if B is a proposition (v = 0), then Π is a proposition. Test: `typing-pi`.

### §4.5 Abstraction — T-LAM

```
Γ ⊢ A : Sort u     Γ, x:A ⊢ b : B
─────────────────────────────────
Γ ⊢ (λx:A. b) : (Πx:A. B)
```

The checker does not check that the result Π is well formed. It follows from the premises (isType, proved in [L4L §2.4]).

### §4.6 Application — T-APP

```
Γ ⊢ f : Πx:A. B     Γ ⊢ a : A'     Γ ⊢ A ≡ A'
─────────────────────────────────────────────
Γ ⊢ f a : B[a/x]
```

"Γ ⊢ f : Πx:A. B" means that the whnf of the inferred type of f is a Π. Tests: `typing-lambda-app`, `typing-dependent-app`.

### §4.7 Let — T-LET

```
Γ ⊢ A : Sort u     Γ ⊢ v : A'     Γ ⊢ A ≡ A'     Γ, x:A:=v ⊢ b : B
──────────────────────────────────────────────────────────────────
Γ ⊢ (let x:A := v; b) : B[v/x]
```

The value v is visible to conversion inside b (R-ZETA-FVAR). Test: `typing-let`.

### §4.8 Literals — T-NATLIT, T-STRLIT, T-BYTEARRAYLIT

[MATH] **A literal is an abbreviation.** `natLit n` abbreviates the unary numeral `Nat.succ (… (Nat.succ Nat.zero))` (n times). In format `3.1.p`, `strLit s` abbreviates

```
String.ofList (List.cons.{0} Char (Char.ofNat (natLit c₁)) (… (List.cons.{0} Char (Char.ofNat (natLit cₖ)) (List.nil.{0} Char))))
```

where c₁ … cₖ are the Unicode code points (scalar values) of s, not its UTF-8 bytes. This is the expansion of the Lean v4.36.0 kernel (evidence: doc/research/literals-v4.36.md; arena `bugs/str-lit-utf8`, `bugs/str-lit-utf8-bad`). In format `3.2.p` (Lean v4.38.0-rc1, PR #16917), `byteArrayLit bs` abbreviates `ByteArray.mk (Array.mk.{0} UInt8 [UInt8.ofNat (natLit b₁), …])` (with `ByteArray.0 (byteArrayLit bs) ⇝ Array.mk.{0} UInt8 […]`), and `strLit s` projects field 0 (`String.0 (strLit s) ⇝ byteArrayLit (utf8 s)`) while comparing against `String.ofByteArray` via structure eta.

The typing rules give a literal the type of its expansion. The shape checks below make sure that the expansion has that type. Then each derivation that uses literals becomes a derivation without literals when each literal is replaced by its expansion (C-NATLIT, C-STRLIT, §6.1). So T-NATLIT, T-STRLIT, T-BYTEARRAYLIT, C-NATLIT and C-STRLIT add no assumption, and the bodies of `String.ofList` and `Char.ofNat` need no validation. The constants of the expansion count as constants of the declaration for axiom and extension tracking (§9.5) and for dependencies (V-4) (`expr-dependencies-in`, `literal.lisp`).

```
NAT-SHAPE(E)                    STR-SHAPE(E) ∨ STR-SHAPE-32(E)     BYTEARRAY-SHAPE(E)
──────────────────── T-NATLIT   ────────────────────────────── T-STRLIT  ─────────────────────────────── T-BYTEARRAYLIT
Γ ⊢ natLit n : Nat              Γ ⊢ strLit s : String                    Γ ⊢ byteArrayLit bs : ByteArray
```

**NAT-SHAPE.** `Nat` is a checked inductive type, alone in its block, with no universe parameters, type `Sort 1`, zero parameters and zero indices, and exactly the constructors `Nat.zero : Nat` and `Nat.succ : Nat → Nat`, in this order. The types are compared syntactically (`expr-equal`).

**BOOL-SHAPE.** The same for `Bool` with the constructors `Bool.false : Bool` and `Bool.true : Bool`, in this order. R-NATOP needs it for `Nat.beq` and `Nat.ble`.

**STR-SHAPE.** NAT-SHAPE, and syntactically: `Char : Sort 1`; `Char.ofNat : Nat → Char`; `String.ofList : List.{0} Char → String`; `List.nil.{u} : Π (α : Sort (u+1)), List.{u} α`; `List.cons.{u} : Π (α : Sort (u+1)), α → List.{u} α → List.{u} α` (u is the constant's own parameter). By T-CONST and T-APP the expansion then has type `String`.

**BYTEARRAY-SHAPE.** NAT-SHAPE, `UInt8 : Sort 1`, `UInt8.ofNat : Nat → UInt8`, `List.nil` and `List.cons` as in STR-SHAPE, `Array.mk.{u} : Π (α : Sort (u+1)), List.{u} α → Array.{u} α` (a constructor), and `ByteArray : Sort 1` a structure-like inductive alone in its block with constructor `ByteArray.mk : Array.{0} UInt8 → ByteArray`.

**STR-SHAPE-32.** BYTEARRAY-SHAPE, and `String : Sort 1` a format `3.2.p` structure-like inductive alone in its block with constructor `String.ofByteArray : Π (b : ByteArray) (_ : p), String`. Used in format `3.2.p` when `String` carries `IndFlags`.

[MATH] Why the shape checks are necessary: without NAT-SHAPE, a user `inductive Nat : Type` with no constructors would get the inhabitant `natLit 0`, and then `False`. The same holds for String.

- A literal when the shape does not hold is REJECTED (Q-11 resolved). The rule names the missing shape.
- The checks read only checked constants. E is monotone (ENV-2) and a name is declared once (D-FRESH), so a shape that holds stays true. The checks run at each use; there is no cache.
- [LEAN] The reference kernel types a literal as the constant `Nat` or `String` without a shape check [SRC-K]. Our rule is stricter: it can give a false REJECTED for an exotic prelude, never a false ACCEPTED.

Tests: `r-lit-2-literal-typing-needs-shape`, `r-lit-3-expansion-axioms-are-tracked`, `literal-string-typing-and-expansion`, `literal-nat-conversion`, `literal-nat-conversion-property`, `export-expected-outcomes` (`nat-values.ndjson`: literals without Nat are REJECTED).

### §4.9 Projections — T-PROJ

[MATH] `proj S i e` is morally an application of the recursor of S [L4L §3.1]. Projection index i counts non-parameter fields from 0.

**Projectable.** S is projectable when S has zero indices and exactly one constructor (`projectable-val` in `env.lisp`). Its block may be recursive, directly, mutually or nested (ADR-033, SOUNDNESS.md R-PROJ-1). [LEAN] The reference kernel (v4.36.0 `infer_proj`) has no recursion test either; it allows indices (`nparams + nindices` arguments), we do not (a false REJECTED at worst). Lean, Lake and Mathlib project out of recursive structures, for example `Lean.Language.SnapshotTree`.

**Structure-like.** S is structure-like when it is projectable and its block is not recursive (isRec is a property of the whole block, §7.7) (`structure-like-val` in `env.lisp`). The eta rules C-ETA-STRUCT, C-UNIT and R-IOTA-ETA need it, as the reference kernel's `is_non_rec_structure`. A member of a non-recursive mutual block can be structure-like. [LEAN] Lean v4.36.0 accepts a projection out of such a member (fixture `test/data/export/inductive/lean-m3.ndjson`, `saFst`).

```
Γ ⊢ e : T     whnf(T) = S.{ls} ps     S projectable     i < n
c.{ls} ps : Π (b₀ : F₀) … (bₙ₋₁ : Fₙ₋₁), S ps
────────────────────────────────────────────────────────────────
Γ ⊢ proj S i e : Fᵢ[proj S 0 e / b₀, …, proj S (i-1) e / bᵢ₋₁]
```

Steps (`proj-field-type` in `infer.lisp`):

1. Infer the type of e (full check: arena `other/proj-of-prop`). Its whnf is `S.{ls} ps`, with exactly p arguments (zero indices).
2. Instantiate the constructor type with ls, then with ps (whnf at each step).
3. Walk the fields. Field j < i is replaced by `proj S j e`.
4. The result is the type of field i. Require i < n.
5. [MATH] **Prop restriction** (SOUNDNESS.md R-PROP-1). Let *prop* be true when the declared result level of S, instantiated with ls, is equivalent to 0, **or** the whnf of the type of `S ps` is `Sort ℓ` with `ℓ == 0`. Either one suffices; the test is conservative. If prop:
   - the type of field i must be a proposition (arena `090_projProp2`, `bugs/proj-of-imax-prop`, `bugs/proj-of-param-prop`);
   - every earlier field j < i on which the later field types depend must be a proof, even if field i does not use it (arena `093_projProp5`, `094_projProp6`). A non-dependent earlier data field is allowed (`091_projProp3`).
   The declared result level does not depend on reduction. So a structure whose instances are propositions only up to a conversion that the algorithm may not find (arena `bugs/proj-of-subst-prop`, `bugs/proj-of-stuck-prop`) is still treated as a proposition.

Tests: `proj-typing`, `r-prop-1-projections-out-of-propositions`, `r-proj-1-projections-out-of-recursive-structures`.

---

## §5 Reduction

### §5.1 Implemented reductions

| Tag | Rule | Condition |
|---|---|---|
| R-BETA | `(λx:A. b) a  ~>  b[a/x]` | — |
| R-ZETA | `let x:A := v; b  ~>  b[v/x]` | — |
| R-ZETA-FVAR | `x  ~>  v` | `(x : A := v) ∈ Γ` |
| R-DELTA | `c.{ls}  ~>  v[ls/us]` | `(def c.{us} : T := v) ∈ E` or `(theorem c.{us} : T := v) ∈ E` |
| R-IOTA | `I.rec.{ls} ps ms fs is m extra  ~>  rhs_c[ls/us] ps ms fs bs extra` | `I.rec` is a generated recursor (§7.7), `whnf(m) = c ps' bs`, c has a rule in `I.rec`, `|ps'|` is the parameter count of the constructor c, and `|bs| = nfields(c)`. The major premise m is at position `p + nmotives + nminors + nindices`. For the recursor `I.rec_k` of a nested block, c is a constructor of the nested inductive J, so `|ps'|` can differ from p (§7.7.1). |
| R-IOTA-K | for a K-like `I.rec`: `m ~> c.{ls'} ps'` before R-IOTA, tried on m before its whnf (ADR-032) | `whnf(type(m)) = I.{ls'} ps' is`, c is the only constructor of I, and `type(c.{ls'} ps') ≡ type(m)` [MATH] |
| R-IOTA-ETA | for `I.rec` with I structure-like: `m ~> c.{ls} ps (proj I 0 m) … (proj I (n-1) m)` before R-IOTA | m is not a constructor application, `whnf(type(m)) = I.{ls} ps`, and `I.{ls} ps` is not a proposition (the conservative test of §4.9 step 5) [MATH; R-META] |
| R-PROJ | `proj S i e  ~>  bᵢ` | `whnf(e) = c ps b₀ … bₙ₋₁`, c is the constructor of S, fully applied |
| R-QUOT | `Quot.lift α r β f h q extra  ~>  f a extra` and `Quot.ind α r β h q extra  ~>  h a extra` | the head is a constant of kind `:quot` (§7.6), and `whnf(q) = Quot.mk α' r' a` with exactly 3 arguments |

[MATH] Each rule preserves typing. Subject reduction holds for beta, zeta and delta under the paper's typing judgment [L4L]. Test: `prop-type-preservation-under-whnf`.

`whnf-core` applies R-BETA, R-ZETA, R-ZETA-FVAR, R-PROJ, R-QUOT and R-IOTA (with R-IOTA-K and R-IOTA-ETA) at the head. `whnf` adds R-DELTA. Both are in `src/kernel/reduce.lisp`. R-IOTA reduces the major premise with `whnf`, so with delta [BOOK *Reduction*]. For a K-like recursor, R-IOTA-K is tried first, on the major premise as it is, as the reference kernel does (`inductive.h`, `to_cnstr_when_K` before `whnf`); a proof whose whnf is a long computation is then never evaluated (ADR-032; `Std.Time`, `decide +kernel`).

**Iota.** The rule rhs is the generated one (§7.7), never a claimed one. The parameters, motives and minors come from the recursor application, the fields from the major premise. A literal major premise is first replaced by its expansion (C-NATLIT: one step, `Nat.zero` or `Nat.succ (natLit (n-1))`; C-STRLIT: the whnf of the expansion). R-PROJ does the same for a string literal. Structure eta on the major premise (R-IOTA-ETA) applies only to structure-like types that are not propositions (R-PROP-1; arena `075_typeSingletonRecReduction`, `125_accRecNoEta`).

**K.** [MATH] R-IOTA-K replaces a major premise only after the conversion check of the two types, which includes the indices. Without it, a hypothesis `h : Eq a b` would reduce as `Eq.refl a` (SOUNDNESS.md R-K-5; arena `tutorial/100_ruleKbad`, `bugs/k-rec-conv`). `infer-type` checks fully (R-PI-1). Tests: `r-k-5-k-iota-checks-indices`, `iota-nat-rec`, `iota-extra-arguments-and-list-rec`, `kc-kernel-iota-k-before-whnf`.

**Delta scope.** R-DELTA applies to definitions and theorems.

- [MATH] Opaque constants never unfold. They add `c : T` but no equation [L4L].
- [LEAN] Theorems unfold (Q-3, revisited in M3). A theorem is a checked constant `c : T := v`, so the equation `c ≡ v` is valid. The reference kernel unfolds theorems: Lean v4.36.0 accepts `accVal = Nat.zero` by `rfl`, where `accVal` is `Acc.rec` applied to a theorem (fixture `test/data/export/inductive/lean-m3.ndjson`). The theorem has height 0, so lazy delta unfolds it after the definitions [PERF]. Test: `decl-theorems-unfold`.
- Axioms and inductive, constructor and recursor constants never unfold.
- A reducibility hint never changes the delta scope (§7.3).

**Termination.** [MATH] Reduction does not terminate in general in Lean's type theory (Abel–Coquand; [L4L §3.2]). Every step consumes at least one unit of fuel; a literal step consumes one unit per 64-bit word of its numbers (§5.3, Fuel cost). When fuel runs out, the result is RESOURCE-EXHAUSTED (UNKNOWN), never "not equal" (SOUNDNESS.md R-T-1).

### §5.2 Future reductions

None at present. Literal reductions are in §5.3.

### §5.3 Accelerated Nat operations — R-NATOP

```
whnf(a) = natLit m (or Nat.zero, m = 0)    whnf(b) = natLit n (or Nat.zero)
Nat.op one of the 14 operations    type(Nat.op) = Nat → Nat → Nat  (→ Bool for beq, ble)
NAT-SHAPE (BOOL-SHAPE)    size guard    Nat.op validated (NATOP-VALID, §7.3) or mode = assume
──────────────────────────────────────────────────────────────────────────────── R-NATOP
Nat.op a b  ~>  natLit (op(m, n))      (Bool.true or Bool.false for beq, ble)
```

[LEAN] **The operations** of Lean v4.36.0, from the official checker (doc/research/literals-v4.36.md): `Nat.add`, `Nat.sub` (truncated at 0), `Nat.mul`, `Nat.div` (`x / 0 = 0`), `Nat.mod` (`x % 0 = x`), `Nat.gcd`, `Nat.beq`, `Nat.ble`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.pow`, plus the succ folding of C-NATLIT. `Nat.log2`, `Nat.pred` and every other constant are not accelerated; they unfold by delta (arena `bugs/nat-log2-not-native-bad`).

**Where.** `whnf` tries R-NATOP and the succ folding after whnf-core and before delta (`nat-step` in `kernel/literal.kc`). Lazy delta (§6.1 step 3) tries them on both sides before each unfolding step, as the reference kernel does [SRC-K] (`nat-reduce` in `literal.lisp`). [PERF] In lazy delta a side with a free variable is tried only when the other side cannot unfold by delta (`%nat-fold-now-p` in `defeq.lisp`, `nat-step-now` in `kernel/defeq.kc`; ARCHITECTURE.md ADR-028). The reference kernel tries no open side there, except under `eagerReduce`. The order changes only cost and completeness.

**Modes** (CLI `--nat-extension`, kernel variable `*nat-extension*`; it is constant during a run):

| Mode | Behaviour |
|---|---|
| `validated` (default) | Only validated operations accelerate. The others unfold by delta. Nothing is assumed. |
| `assume` | Every one of the 14 operations with the exact type accelerates. A use of an operation that is not validated records the extension ID `ext:Nat.<op>` (§9.5). |
| `off` | No operation accelerates. Literal typing and C-NATLIT stay. |

**Size guard** [ARCH]. Before it computes, the kernel checks bit lengths, with the bound B = 2²² bits:

- `add`, `sub`, `div`, `mod`, `gcd`, `beq`, `ble`, `land`, `lor`, `xor`: both operands have at most B bits;
- `mul`: the sum of the operand lengths is at most B;
- `pow`: `a ≤ 1`, or `b = 0`, or `len(a) · b ≤ B`;
- `shiftLeft`: `a = 0` (result 0 for every count), or `len(a) + b ≤ B`;
- `shiftRight`: `len(a) ≤ B`; a count `b ≥ len(a)` gives 0 without a shift.

A failed guard signals UNSUPPORTED (UNKNOWN), never a hang and never "not equal". B is small because SBCL bignum multiplication is quadratic (one multiplication of two 2²⁴-bit numbers takes about 50 s). [LEAN] The reference kernel refuses `pow` with a too large result, and `shiftLeft` with a count that is not a 32-bit integer, with an error (doc/research/literals-v4.36.md).

**Fuel cost** [ARCH; ADR-026]. A literal step costs w units of fuel, where w = max(1, ⌈L / 64⌉) is the size in 64-bit words of its largest number, L its bit length:

- R-NATOP: L is the largest of len(a), len(b) and the estimated length of the result, read from the bit lengths as for the guard (`mul`: len(a) + len(b); `pow`: len(a) · b; `shiftLeft`: len(a) + b; otherwise the larger operand);
- the succ folding (`natLit (n+1)`) and C-NATLIT in R-IOTA and in conversion (`natLit (n-1)`): L = len(n) (+1 for the folding).

So a step on numbers below 2⁶⁴ costs one unit, as any other step (the folding of n ≥ 2⁶³ costs 2), and the time and the allocation of one unit of fuel are bounded by a constant: one step on a number of 600 000 bits allocates 75 KB, and a loop of such steps would fill the heap faster than the heap guard (ADR-021) can stop it (SOUNDNESS.md R-RES-3; arena `perf/gf3-matrix-product`). The cost changes no result except to make a check UNKNOWN [resource] earlier. A comparison of two literals (`=`) and the hash of a new literal also take time linear in L; they allocate nothing, and a new literal is created only by the charged steps or read from the input. Tests: `r-res-3-*`.

[MATH] **Soundness.** Let `Nat.op` be validated. Then for all m, n, `Nat.op (natLit m) (natLit n) ≡ natLit (op(m,n))` is derivable by the core rules and C-NATLIT, without R-NATOP. Proof for `add`, by induction on n:

1. NATOP-VALID derived, for fresh variables x, y : Nat, `add x Nat.zero ≡ x` and `add x (Nat.succ y) ≡ Nat.succ (add x y)`.
2. Definitional equality is closed under the substitution of well-typed closed terms for free variables. So both equations hold for x := natLit m and y := natLit n.
3. Case n = 0: `natLit 0 ≡ Nat.zero` (C-NATLIT), then the first equation.
4. Case n+1: `natLit (n+1) ≡ Nat.succ (natLit n)` (C-NATLIT), the second equation, the induction hypothesis under congruence, and C-NATLIT again give `natLit (m+n+1)`.

The other validated operations are the same:

- `sub`: induction on n, with the two equations of `Nat.pred`;
- `mul`: induction on n, with the lemma for `add` (so `add` must be validated first);
- `pow`: induction on n, with the lemma for `mul`;
- `shiftLeft`: induction on n for all m, with the lemma for `mul` (`shiftLeft x (succ y) ≡ shiftLeft (mul 2 x) y`);
- `beq`, `ble`: induction on m for all n, with a case split on n (four constructor cases);
- `div`, `mod`: from the equations NATOP-DIV and NATOP-MOD (§7.3), with the lemmas for `ble` and `sub`. First, BRIDGE and structure eta (C-ETA-STRUCT) evaluate a decision: for closed s = `Nat.decLe N(a) N(b)`, `s ≡ intro c (proj 0 s) (proj 1 s) ≡ intro c b' (proj 1 s)` with b' = `ble N(a) N(b)` evaluated to `true` or `false`, so D-T or D-F takes the branch of `a ≤ b`, applied to the closed proof `proj 1 s`. Then, by induction on the fuel k: for every d ≥ 1, every m < k and **every** proof terms hy and h, `go N(d) hy N(k) N(m) h ≡ N(m / d)` (`m % d` for `modCore.go`). Step: if d ≤ m, G-DIV gives `succ (go N(d) hy N(k-1) N(m-d) L)` with some proof term L, and m − d < k − 1 because d ≥ 1 (the fuel invariant); if d > m, the else branch gives 0 (`m` for mod). W-DIV starts the recursion with fuel m + 1 > m, or gives 0 when the divisor is 0 (`x / 0 = 0`; W-MOD gives `x % 0 = x`). M-0 and M-1 reduce `mod` to `modCore` or to the dividend;
- `shiftRight`: induction on n for all m, with the lemma for `div`: `shiftRight N(m) N(n+1) ≡ div N(⌊m / 2ⁿ⌋) N(2) ≡ N(⌊m / 2ⁿ⁺¹⌋)`;
- `gcd`, `land`, `lor`, `xor`: from the equations NATOP-GCD and NATOP-BW (§7.3), with the lemmas for `beq`, `mod` (and `div`, `add`). First the fuel: E-DEF, the lemma for `beq` and B-EQB give `eager N(a+1) ≡ N(a+1)`, so W-FIX starts `go` with the fuel a + 1 > a. Then, by induction on the fuel k: for every a < k, every b and **every** proof term P, `go N(k) ⟨N(a), N(b)⟩ P ≡ N(op(a, b))`. Step: k ≥ 1 because k > a ≥ 0, so the step equation applies; B-EQN and the lemma for `beq` decide `a = 0` (and `b = 0`); a recursive call has the first component `b mod a < a ≤ k − 1` (gcd) or `⌊a/2⌋ < a ≤ k − 1` (bitwise, a ≥ 1), so the fuel invariant holds and the fuel never reaches 0. The fuel bound is literal arithmetic on a, never the measure `h` or a proof. The proof terms of the recursive calls are built by NATOP-TERM in the context of the equation, so they have closed instances. Mathematics: Euclid's recursion for gcd; `op(0, b)`, `op(a, 0)` and `op(a, b) = 2·op(⌊a/2⌋, ⌊b/2⌋) + op(a mod 2, b mod 2)` for `logand`, `logior` and `logxor`, with the truth table of `fn` (the four rows R-BW).

The full argument is in doc/proofs/O-LIT.md §3.

Premises of the argument:

- The validated constant is the constant that R-NATOP finds by name later. E is monotone and names are unique (ENV-2, D-FRESH), and the validation flag is kernel data in the constant (`:natop-validated` in its `extra` slot), never input.
- C-NATLIT is sound because a literal is an abbreviation (§4.8).
- The Lisp function of each operation is the mathematical function of the equations, with Lean's conventions for `sub`, `div` and `mod`. This is a trusted fact about 14 short Lisp forms and SBCL's integers (SOUNDNESS.md §2.2).
- No axiom is involved. Conversion does not depend on axioms (§9.5: the axiom set of a declaration comes from the constants of its type and value, not from the steps of its check). The lemmas that the equations of `div` and `mod` name are in the dependency cone of the operation, so a declaration that uses the operation already reports their axioms through it.

Since ADR-027 NATOP-VALID knows all 14 operations; on the v4.36.0 fixtures (arena slices, `test/data/export/natop/`) all those they contain are validated in the CL kernel, and an operation whose definition does not pass its equations is not validated. `gcd`, `land`, `lor` and `xor` use well-founded recursion through `_unary` and `WellFounded.Nat.fix`, which recurses by `Nat.rec` on a fuel (`WellFounded.Nat.fix.go`, with the fuel from `WellFounded.Nat.eager`); NATOP-GCD and NATOP-BW (§7.3) state the step of `go` on `⟨x, y⟩ : PSigma`. An operation that is not validated unfolds by delta in mode `validated`; in mode `assume` each use is reported.

Tests: `literal-natop-validated-acceleration`, `r-lit-1-fake-nat-add-is-not-trusted`, `r-lit-5-natop-size-guard`, `literal-natop-assume-reports-extension`, `r-lit-4-log2-is-not-accelerated`, `r-lit-6-natop-needs-exact-type`, `literal-natop-div-mod-shiftright-validated`; mutants `natop-skip-validation`, `natop-skip-guard`, `natop-trust-by-name`, `natop-skip-type-check`, `natop-validation-ignores-dependencies`, `natop-assumed-use-not-recorded`. For `div`, `mod` and `shiftRight` see §7.3.

---

## §6 Definitional equality

### §6.1 Implemented conversion rules

The judgment `Γ ⊢ a ≡ b` is the least congruence that contains the rules below and is closed under symmetry and transitivity [L4L Fig. 1].

| Tag | Rule |
|---|---|
| C-REFL | `e ≡ e` (alpha-equivalent terms). |
| C-SYMM | `a ≡ b` ⟹ `b ≡ a` (symmetry closure). |
| C-TRANS | `a ≡ b`, `b ≡ c` ⟹ `a ≡ c` (transitivity closure). |
| C-SORT | `u == v  ⟹  Sort u ≡ Sort v` (§3.2). |
| C-CONST | `|ls| = |ls'|`, `lsᵢ == ls'ᵢ`  ⟹  `c.{ls} ≡ c.{ls'}` |
| C-PI | `A ≡ A'`, `Γ, x:A ⊢ B[x] ≡ B'[x]`  ⟹  `(Πx:A.B) ≡ (Πx:A'.B')` |
| C-LAM | `A ≡ A'`, `Γ, x:A ⊢ b[x] ≡ b'[x]`  ⟹  `(λx:A.b) ≡ (λx:A'.b')` |
| C-APP | `f ≡ f'`, `aᵢ ≡ a'ᵢ`  ⟹  `f a₁…aₙ ≡ f' a'₁…a'ₙ` |
| C-RED | `a ~>* a'`, `b ~>* b'`, `a' ≡ b'`  ⟹  `a ≡ b` |
| C-ETA | `Γ ⊢ f : Πx:A.B`, `Γ, x:A ⊢ b[x] ≡ f x`  ⟹  `(λx:A.b) ≡ f` |
| C-PROOF-IRREL | `Γ ⊢ a : T`, `Γ ⊢ T : Prop`, `Γ ⊢ b : T'`, `T ≡ T'`  ⟹  `a ≡ b` [MATH] |
| C-PROJ | `e ≡ e'`  ⟹  `proj S i e ≡ proj S i e'` [MATH] |
| C-ETA-STRUCT | `t = c.{ls} ps b₀ … bₙ₋₁` is a fully applied constructor of a structure-like S, `S.{ls} ps` is not a proposition (conservative test, §4.9), `type(s) ≡ type(t)`, and `proj S i s ≡ bᵢ` for every i  ⟹  `s ≡ t`. Both directions. [MATH; outside the published proof, R-META] Not for a partial constructor application (arena `bugs/eta-ctor-alias`). |
| C-UNIT | `whnf(type(s)) = S.{ls} ps` with S structure-like and its constructor has zero fields, and `type(s) ≡ type(t)`  ⟹  `s ≡ t` [MATH] |
| C-NATLIT | NAT-SHAPE ⟹ `natLit 0 ≡ Nat.zero` and `natLit (n+1) ≡ Nat.succ (natLit n)`. Also the reduction `Nat.succ a ~> natLit (n+1)` when `whnf(a)` is `natLit n` (or `Nat.zero`, n = 0). [MATH: an abbreviation, §4.8] |
| C-STRLIT | STR-SHAPE ⟹ `strLit s ≡ String.ofList (List.cons.{0} Char (Char.ofNat (natLit c₁)) (… (List.nil.{0} Char)))`, c₁ … cₖ the code points of s. [MATH: an abbreviation, §4.8] |

**Algorithm.** `defeq-p` in `src/kernel/defeq.lisp`:

1. Quick checks: C-REFL, C-SORT, binder congruence.
2. whnf-core both sides. If either side changed, recurse (C-RED).
2a. C-PROOF-IRREL: infer T for a. If whnf of the type of T is `Sort l` with `l == 0` (equivalence, not syntax: `imax 1 0 == 0`), infer T' for b and return `T ≡ T'`. If the result is NIL, continue with step 3. This order (after whnf-core, before lazy delta) is the reference order [SRC-K]. It affects only cost and completeness.
3. Lazy delta. If both heads are the same definition, try C-APP with C-CONST first. Otherwise unfold the side with the greater definitional height, or both sides on equal heights [PERF]. The unfolding order affects only performance.
4. Structural comparison of the weak-head normal forms: sorts, binders, fvars by identity, constants, application spines.
5. C-ETA in both directions. The non-λ side f must have a Π type `Πx:A'.B`. The checker expands f to `λx:A'. f x` and uses binder congruence, so it also checks `A ≡ A'`.
6. C-ETA-STRUCT in both directions, then C-UNIT. Structural comparison of two different fvars or constants falls through to these rules (two variables of a unit type are equal). C-PROJ is part of step 4. This is the reference order [SRC-K].

**Inference inside conversion.** C-ETA and C-PROOF-IRREL call `infer-type`. It always checks every premise (there is no infer-only mode), so their typing premises are derived, not assumed. The precondition below is necessary only for completeness. If it is false, `infer-type` signals a rejection, never an acceptance (SOUNDNESS.md R-PI-1).

**Conversion cache [PERF].** `defeq-p` stores T and NIL results for one declaration. The key is the pair of terms, compared with `expr-equal` (alpha-equivalence; ARCHITECTURE.md ADR-040, Proposed; SOUNDNESS.md R-CACHE-1, R-CACHE-4).

**Precondition [MATH].** Both arguments are well typed in the current context. They are checked terms, or reducts of checked terms.

**Semi-decision.** Definitional equality is undecidable in Lean [L4L §3.2.4]. A result of T means "derivable by the rules above". A result of NIL means "this algorithm found no derivation". NIL is **not** a proof of inequality. A failed conversion premise yields REJECTED, as in the reference kernel (Q-8).

**Literals in step 4** (`literal-defeq` in `kernel/literal.kc`; `literal-defeq-p` in `literal.lisp`). Two Nat literals are equal iff their values are equal; two string literals iff their strings are equal (otherwise NIL, which is no claim of inequality). A Nat literal and a whnf that is not a literal: `natLit 0` against `Nat.zero`, `natLit (n+1)` against `Nat.succ x` by `natLit n ≡ x`, and NIL for any other whnf (a whnf of type Nat that is not a constructor application is not a numeral; Nat is not a structure and not a proposition). The comparison does not build `Nat.succ (natLit n)`, because the succ folding would turn it back into `natLit (n+1)`. A string literal against any other term: replace the literal by its expansion and compare again.

Tests: `typing-conversion-beta`, `typing-conversion-delta`, `typing-conversion-eta`, `typing-conversion-sort-levels`, `prop-defeq-reflexive-symmetric`.

### §6.2 Future conversion rules

None at present. C-NATLIT and C-STRLIT are in §6.1.

The reference kernel's rule order is recorded in `doc/research/kernel-rules.md` §4 [SRC-K]. Order affects performance and completeness, not soundness.

---

## §7 Declarations

A declaration `d = (kind, c, us, T, v?)` is unvalidated input. `check-declaration` (`src/kernel/decl.lisp`) turns it into a checked constant or signals a condition. Only checked constants enter E (SOUNDNESS.md ENV-1).

### §7.1 Checks for every kind

| Tag | Check | Class | Failure |
|---|---|---|---|
| D-FRESH | `c ∉ dom(E)` | [MATH] | REJECT |
| D-UPARAMS | the names in `us` are pairwise distinct | [MATH] | REJECT |
| D-CLOSED | T and v have no loose bound variable and no free variable | [MATH] | MALFORMED |

D-FRESH covers generated names in the future too (`I.rec`, constructor names).

D-UPARAMS: arena tests use `Foo.{u,v,u}`.

D-CLOSED covers arena test `loose-bvar-value` and also mvars. Mvars are not representable in this checker.

### §7.2 Axiom — D-AXIOM

```
us; · ⊢ T : Sort u
───────────────────────────────
E ⊢ (axiom c.{us} : T) ok
```

### §7.3 Definition — D-DEF

```
us; · ⊢ T : Sort u     us; · ⊢ v : T
────────────────────────────────────
E ⊢ (def c.{us} : T := v) ok
```

The definition adds the equation `c.{us} ≡ v` (R-DELTA).

- [ARCH] The checker computes the definitional height itself: 1 + the maximum height of the definitions in v.
- [PERF] Reducibility hint: `:opaque`, `:abbrev` or `(:regular n)` (`make-definition-decl … :hint`, surface `(hint …)`). The kernel validates the shape. A bad shape, or a hint on a declaration that is not a definition, is MALFORMED. The kernel records the hint in the constant. No rule reads it. Only the strategy of lazy delta reads it, to order unfolding (ARCHITECTURE.md ADR-019): an `:abbrev` definition unfolds first, a theorem or an `:opaque` definition last, else the larger computed height first. The computed height, not the `n` of `(:regular n)`, orders regular definitions. `delta-info` alone decides what can unfold. **Decision:** a definition with hint `:opaque` is still a definition, and it still unfolds. In Lean this hint only makes lazy delta unfold the definition last [BOOK *lazy delta*]. It is not an opaque declaration. Test: `decl-definition-hints`.

**NATOP-VALID** (`natop-valid?` in `kernel/literal.kc`; `natop-validate` in `literal.lisp`). After a definition is checked, if its name is `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.shiftLeft`, `Nat.beq`, `Nat.ble`, `Nat.div`, `Nat.mod`, `Nat.shiftRight`, `Nat.gcd`, `Nat.land`, `Nat.lor` or `Nat.xor`, the kernel checks the defining equations of the operation.

| Operation | Equations (x, y fresh variables of type Nat) | Needs validated |
|---|---|---|
| add | `add x zero ≡ x`;  `add x (succ y) ≡ succ (add x y)` | — |
| sub | `pred zero ≡ zero`;  `pred (succ x) ≡ x`;  `sub x zero ≡ x`;  `sub x (succ y) ≡ pred (sub x y)` (`Nat.pred : Nat → Nat`, a definition) | — |
| mul | `mul x zero ≡ zero`;  `mul x (succ y) ≡ add (mul x y) x` | add |
| pow | `pow x zero ≡ succ zero`;  `pow x (succ y) ≡ mul (pow x y) x` | mul |
| shiftLeft | `shiftLeft x zero ≡ x`;  `shiftLeft x (succ y) ≡ shiftLeft (mul (succ (succ zero)) x) y` | mul |
| beq | `beq zero zero ≡ true`;  `beq zero (succ y) ≡ false`;  `beq (succ x) zero ≡ false`;  `beq (succ x) (succ y) ≡ beq x y` (BOOL-SHAPE) | — |
| ble | `ble zero zero ≡ true`;  `ble zero (succ y) ≡ true`;  `ble (succ x) zero ≡ false`;  `ble (succ x) (succ y) ≡ ble x y` (BOOL-SHAPE) | — |
| div | NATOP-DIV below | ble, sub |
| mod | NATOP-MOD below | ble, sub |
| shiftRight | NATOP-SHR below | div |
| gcd | NATOP-GCD below | beq, mod |
| land, lor, xor | NATOP-BW below | beq, mod, div, add |

- The type of the definition must be exactly `Nat → Nat → Nat` (or `Nat → Nat → Bool`), with no universe parameters, and NAT-SHAPE must hold.
- The new constant is staged in an extension of E (as for inductive types). The equations are checked in a new checking context: a new conversion cache, and the mode `off`, so no acceleration, validated or assumed, takes part. Only the core rules and C-NATLIT are used.
- If an equation is not derivable (NIL), the definition is still accepted. It is only not validated, so R-NATOP never uses it in mode `validated`.
- If the check of an equation exhausts fuel, the declaration gets UNKNOWN (a resource limit, R-T-1). The real v4.36.0 operations need few steps.
- In mode `off` the kernel does not validate.
- The soundness argument is in §5.3.

**BYTEARRAYOP-VALID** (`byte-array-op-valid?` in `kernel/literal.kc`; `%byte-array-op-validate` in `literal.lisp`, format `3.2.p` / Lean PR #16917). Under the same `NatOff` validation discipline as NATOP-VALID, the kernel validates `ByteArray.size` (`size ⟨⟨[]⟩⟩ ≡ 0`, `size ⟨⟨b :: bs⟩⟩ ≡ succ (size ⟨⟨bs⟩⟩)`), `ByteArray.getAsNat!` (`getAsNat! ⟨⟨[]⟩⟩ i ≡ 0`, `getAsNat! ⟨⟨b :: bs⟩⟩ 0 ≡ b.0.0.0`, `getAsNat! ⟨⟨b :: bs⟩⟩ (succ i) ≡ getAsNat! ⟨⟨bs⟩⟩ i`), and `UInt8.ofNat` (`(UInt8.ofNat n).0.0.0 ≡ Nat.mod n 256` with `Nat.mod` validated). `ByteArray.size` accelerates only when validated; `ByteArray.getAsNat!` accelerates only when both `ByteArray.getAsNat!` and `UInt8.ofNat` are validated.

Tests: `literal-natop-validated-acceleration`, `r-lit-1-fake-nat-add-is-not-trusted`.

**NATOP-DIV, NATOP-MOD, NATOP-SHR** [MATH; ARCHITECTURE.md ADR-025] (`natop-fuel-equations`, `fuel-equation-holds?` and the builder `t-*` in `kernel/literal.kc`; `natop-fuel-equations` and `%t-*` in `literal.lisp`). The equations of the operations that recurse on a fuel. Notation:

- x, y, f : Nat and c : Prop are fresh variables. hy, h, h′, p, t, e are fresh variables whose types are the domains of the terms they are given to: hy : `0 < y` and h : `x < succ f` (the domains of `go`), h′ : c₁, p : `Bool.Reflects b c` (the last field of `intro c b`), t : `c → Nat`, e : `¬c → Nat`; a, b : Nat.
- Z is `OfNat.ofNat.{0} Nat 0 (instOfNatNat 0)`, the `0` of Init.Prelude. `intro` is the constructor of the structure `Decidable`, found from the inductive type, not by name. `zero`, `succ`, `true`, `false` are `Nat.zero`, `Nat.succ`, `Bool.true`, `Bool.false`.
- c₀, c₁, c₂ are the propositions in the types `Decidable c₀` of `Nat.decLt Z y`, `Decidable c₁` of `Nat.decLe y x`, `Decidable c₂` of `Nat.decLe y (succ x)`.
- L is `Nat.div_rec_fuel_lemma x y f hy h′ h`, and `go` is `Nat.div.go` (div) or `Nat.modCore.go` (mod).

| Tag | Equation | Used by |
|---|---|---|
| B-LE | `proj Decidable 0 (Nat.decLe y x) ≡ Nat.ble y x` | div, mod |
| B-LT | `proj Decidable 0 (Nat.decLt Z y) ≡ Nat.ble (succ zero) y` | div, mod |
| D-T | `dite.{1} Nat c (intro c true p) t e ≡ t p` | div, mod |
| D-F | `dite.{1} Nat c (intro c false p) t e ≡ e p` | div, mod |
| I-T | `ite.{1} Nat c (intro c true p) a b ≡ a` | mod |
| I-F | `ite.{1} Nat c (intro c false p) a b ≡ b` | mod |
| W-DIV | `Nat.div x y ≡ dite Nat c₀ (Nat.decLt Z y) (λ hy : c₀. Nat.div.go y hy (succ x) x (Nat.lt_succ_self x)) (λ _ : ¬c₀. zero)` | div |
| G-DIV | `Nat.div.go y hy (succ f) x h ≡ dite Nat c₁ (Nat.decLe y x) (λ h′ : c₁. succ (Nat.div.go y hy f (Nat.sub x y) L)) (λ _ : ¬c₁. zero)` | div |
| W-MOD | `Nat.modCore x y ≡ dite Nat c₀ (Nat.decLt Z y) (λ hy : c₀. Nat.modCore.go y hy (succ x) x (Nat.lt_succ_self x)) (λ _ : ¬c₀. x)` | mod |
| G-MOD | `Nat.modCore.go y hy (succ f) x h ≡ dite Nat c₁ (Nat.decLe y x) (λ h′ : c₁. Nat.modCore.go y hy f (Nat.sub x y) L) (λ _ : ¬c₁. x)` | mod |
| M-0 | `Nat.mod zero y ≡ zero` | mod |
| M-1 | `Nat.mod (succ x) y ≡ ite Nat c₂ (Nat.decLe y (succ x)) (Nat.modCore (succ x) y) (succ x)` | mod |
| S-0 | `Nat.shiftRight x zero ≡ x` | shiftRight |
| S-1 | `Nat.shiftRight x (succ y) ≡ Nat.div (Nat.shiftRight x y) (succ (succ zero))` | shiftRight |

- div is validated if B-LE, B-LT, D-T, D-F, W-DIV and G-DIV hold and `ble` and `sub` are validated. mod: B-LE, B-LT, D-T, D-F, I-T, I-F, W-MOD, G-MOD, M-0, M-1; `ble` and `sub` validated. shiftRight: S-0, S-1; `div` validated.
- [LEAN] These are the defining steps of v4.36.0 (`Nat.div`, `Nat.modCore`, `Nat.mod` in Init.Prelude, `Nat.shiftRight` in Init.Data.Nat.Bitwise.Basic), stated for variables. The case split on `y ≤ x` cannot be decided for variables, so it is moved into BRIDGE (B-LE, B-LT, D-T, D-F, I-T, I-F), which holds for every proposition c. The helpers `Nat.div.go`, `Nat.modCore` and `Nat.modCore.go` get no flag: their equations are checked with the operation, when it is declared.
- **NATOP-TERM.** The equations name about twenty constants (`dite`, `Nat.decLe`, `Nat.div_rec_fuel_lemma`, `OfNat.ofNat`, …), and some terms are well typed only up to conversion: L expects `x < f + 1` (`HAdd.hAdd`) where h has `x < succ f`, and gives `x - y < f` (`HSub.hSub`) where `go` expects `Nat.sub x y < f`; `t p` needs `c ≡ Bool.Reflects true c`. So the kernel builds every term by the typing rules and checks every premise: T-CONST (the declared type, instantiated), T-APP (the function type is a syntactic Π, and its domain is convertible to the type of the argument, checked by conversion), T-LAM, T-VAR (a fresh variable whose type is a domain of a checked term), T-NATLIT and T-PROJ (field 0 of a structure-like type that is not a proposition), and, for NATOP-GCD and NATOP-BW, T-APP inversion (FIX-PARTS below). An equation is checked only if both sides were built and their types are convertible. A failed premise makes the operation not validated; conversion is only called on two well-formed types, never on an ill-typed term. So a forged constant (the right type, a wrong value) can only make a premise or an equation fail: the operation is then accepted, not validated, and unfolds. The equations of the seven older operations name only constants with exact type guards, and are well typed by construction.
- **Declaration order.** The check runs when the operation is declared, with the earlier declarations only. Every constant above is in the dependency cone of the operation, so a valid export declares it before. A missing constant is a failed premise (not validated), never an error. An earlier design used `Nat.zero_lt_succ` in W-DIV and W-MOD; it is declared after `Nat.mod` in Init.Prelude and is absent from some exports, so W-DIV and W-MOD go through `Nat.decLt` and B-LT instead.
- **Axioms.** `Nat.div_rec_fuel_lemma` and `Nat.lt_succ_self` are theorems whose proofs may use axioms. No extra rule is needed: conversion does not depend on axioms, and the axiom set of a declaration is computed from its type and value (§9.5). A declaration that uses `Nat.div` names it, and the axiom set of `Nat.div` contains those of its helpers and lemmas. The equations do not depend on the value of the lemma: with the lemma as an axiom of the same type, div and mod are still validated (test `r-lit-7-ill-typed-lemma-gives-not-validated`).

Tests: `literal-natop-div-mod-shiftright-validated`, `literal-natop-fuel-equations-are-well-typed`, `literal-natop-checked-term-premises`, `r-lit-7-forged-div-go-is-not-validated`, `r-lit-7-forged-mod-parts-are-not-validated`, `r-lit-7-forged-decidable-bridge-is-not-validated`, `r-lit-7-forged-shiftright-is-not-validated`, `r-lit-7-ill-typed-lemma-gives-not-validated`, `r-lit-7-fuel-ops-need-validated-dependencies`, `r-lit-7-fuel-ops-need-ble-and-sub`, `r-lit-7-forgeries-each-equation-detects` (for each equation a forgery that only it detects); the fixture `test/data/export/natop/prelude-div-mod.ndjson` (the dependency cone of the three operations in a v4.36.0 export) and `prelude-div-mod-thms.ndjson` (the same with theorems such as `Nat.div 1000 7 = 142`). KC kernel: `kc-kernel-natop-corpus-agrees` (every input above replayed in the modes validated, assume and off with probe theorems; verdicts, extension IDs and the validated flags equal to the CL kernel), `kc-kernel-natop-checked-term-premises`. The KC kernel builds a fresh variable by pushing it onto the scope, and checks the equations one at a time after the dependencies; CL builds all terms, then checks the dependencies, then the equations. The validated flag is the same; only the cost differs. Mutants: `natop-fuel-*` and `kc-natop-fuel-*` in scripts/mutants.py, one for each equation, premise and dependency.

**NATOP-GCD, NATOP-BW** [MATH; ARCHITECTURE.md ADR-027] (`natop-fuel-equations`, `fix-equation-holds?`, `fix-parts` and `t-app-inversion` in `kernel/literal.kc`; `natop-fuel-equations`, `%fix-parts` and `%t-app-inversion` in `literal.lisp`). The equations of the operations defined by well-founded recursion. In v4.36.0, `Nat.gcd x y = Nat.gcd._unary ⟨x, y⟩` and `Nat.land = Nat.bitwise Bool.and` (`lor`: `Bool.or`; `xor`: `bne`), `Nat.bitwise f x y = Nat.bitwise._unary f ⟨x, y⟩`; the helper `_unary` is `WellFounded.Nat.fix.{1,1} α C h F` (under `λ f` for bitwise), `fix α C h F a = go (eager (h a + 1)) a (fix._proof_2 α h a)`, and `go (succ k) a p = F a (λ b hb. go k b (fix._proof_1 α h k a p b hb))` by `Nat.rec` on the fuel. Notation: c, `intro`, D-T, D-F and I-T as above; Z, L, c₀ … c₂ of the div and mod equations are not used here. Moreover:

- f : Nat, b : Bool are fresh variables; p is a fresh variable of the domain of `go (succ f) ⟨x, y⟩`, hn the hypothesis `¬(x = 0)` of an else branch. `⟨a, b⟩` is `PSigma.mk.{1,1} Nat (λ _. Nat) a b`. `0`, `1`, `2` are the literals `natLit 0`, `natLit 1`, `natLit 2`, **never** `OfNat.ofNat` (a forged `instOfNatNat` would be on both sides of an equation and cancel). `dite c d t e` is `dite.{1} Nat c d t e`, with c read from the type `Decidable c` of d.
- **FIX-PARTS.** α, C, h, F and the levels u v are read from the value of `Nat.gcd._unary` (of `Nat.bitwise._unary`, applied to `fn`): the value must be `WellFounded.Nat.fix.{u,v}`, with exactly the two levels u v, applied to exactly four arguments (for bitwise: `λ (f : A). body` with A ≡ the type of `fn`, and body[fn/f] is read). Each argument gets the type of the matching domain of the type of `fix` at u v, instantiated with the arguments before it: T-APP inversion, valid because the value of a checked declaration is well typed. `fn` is read the same way from the value of the operation, which must be `Nat.bitwise fn`. Any other shape (no value, another head, another number of levels or arguments, no λ) gives "not validated" (test `r-lit-8-fix-without-two-levels-is-not-validated`: `fix` and `fix.go` without levels). So does a helper (or an operation, for `fn`) whose check used an assumed extension (mode `assume`; its extension IDs, which are transitive, are not empty): the inversion needs the typing premises of the value in the core rules, and the validated flag must not inherit an assumption (test `r-lit-8-helper-with-extension-is-not-validated`). The parts only build terms: every equation that uses them is checked, so a helper with other parts can only make an equation fail. `go` is `WellFounded.Nat.fix.go.{u,v} α C h F`, built by T-APP.
- Q(a, b, lemma) is `fix._proof_1.{u} α h f ⟨x, y⟩ p ⟨a, b⟩ lemma`, the proof of the recursive call, with lemma : `InvImage (<) h ⟨a, b⟩ ⟨x, y⟩` (up to conversion).

| Tag | Equation | Used by |
|---|---|---|
| B-EQN | `proj Decidable 0 (Nat.decEq x y) ≡ Nat.beq x y` | gcd, bitwise |
| B-EQB | `proj Decidable 0 (Bool.decEq b true) ≡ b` | gcd, bitwise |
| D-T, D-F, I-T | as for div and mod | gcd, bitwise |
| E-DEF | `WellFounded.Nat.eager x ≡ ite.{1} Nat c (Bool.decEq (Nat.beq x x) true) x x` | gcd, bitwise |
| W-FIX | `op x y ≡ go (eager (succ x)) ⟨x, y⟩ (fix._proof_2.{u} α h ⟨x, y⟩)` | gcd, bitwise |
| G-GCD | `go (succ f) ⟨x, y⟩ p ≡ dite (x = 0) (Nat.decEq x 0) (λ _. y) (λ hn. go f ⟨Nat.mod y x, x⟩ Q(Nat.mod y x, x, Nat.mod_lt y x (Nat.zero_lt_of_ne_zero x hn)))` | gcd |
| G-BW | `go (succ f) ⟨x, y⟩ p ≡ dite (x = 0) (Nat.decEq x 0) (λ _. S(fn false true, y)) (λ hn. dite (y = 0) (Nat.decEq y 0) (λ _. S(fn true false, x)) (λ _. dite (fn bit(x) bit(y) = true) (Bool.decEq (fn bit(x) bit(y)) true) (λ _. succ (Nat.add r r)) (λ _. Nat.add r r)))`, where S(b, v) = `dite (b = true) (Bool.decEq b true) (λ _. v) (λ _. 0)`, bit(v) = `Nat.beq (Nat.mod v 2) 1`, r = `go f ⟨Nat.div x 2, Nat.div y 2⟩ Q(Nat.div x 2, Nat.div y 2, Nat.bitwise_rec_lemma x hn)` | land, lor, xor |
| R-BW | `fn i j ≡ op(i, j)` for i, j ∈ {false, true}, the truth table of the Lisp function of the operation (`logand`, `logior`, `logxor` on 0 and 1) | land, lor, xor |

- gcd is validated if B-EQN, B-EQB, D-T, D-F, I-T, E-DEF, W-FIX and G-GCD hold and `beq` and `mod` are validated. land, lor and xor: the same with G-BW and the four rows R-BW; `beq`, `mod`, `div` and `add` validated.
- [LEAN] These are the defining steps of v4.36.0 (`Nat.gcd` in Init.Data.Nat.Gcd, `Nat.bitwise` in Init.Data.Nat.Bitwise.Basic, `WellFounded.Nat.fix` in Init.WF), stated for variables. `instDecidableEqNat` and `instDecidableEqBool` unfold to `Nat.decEq` and `Bool.decEq`; `Decidable.decide (n % 2 = 1) _` unfolds to `Nat.beq (n % 2) 1`. A naive equation `gcd (succ x) y ≡ gcd (y % succ x) (succ x)` does not hold by conversion (the two sides start with different fuel), and neither does `eager x ≡ x` (the `ite` is stuck on `Nat.beq x x`); hence the step of `go` and E-DEF.
- **Proof terms.** p in G-GCD and G-BW is a hypothesis: the soundness argument holds for every proof term of its type. The proofs given to `go` in W-FIX and in the recursive calls are terms built by NATOP-TERM from public lemmas of the dependency cone (`WellFounded.Nat.fix._proof_1`, `_proof_2`, `Nat.mod_lt`, `Nat.zero_lt_of_ne_zero`, `Nat.bitwise_rec_lemma`), so every instance of an equation has closed proof terms (O-LIT §3). Only their types matter: with any of these lemmas as an axiom of the same type the operations are still validated.
- D-T, D-F and I-T are also checked by NATOP-MOD, a dependency; they are listed so that each operation checks the bridges its argument uses.

Tests: `literal-gcd-bitwise-validated`, `literal-gcd-bitwise-equations-are-well-typed`, `r-lit-8-fix-parts-by-inversion`, `r-lit-8-forged-helper-is-not-validated`, `r-lit-8-gcd-bitwise-need-validated-dependencies`, `r-lit-8-forgeries-each-equation-detects`, `r-lit-8-ofnat-forgery-is-not-validated`, `r-lit-8-proof-lemmas-as-axioms-validate`, `r-lit-8-helper-with-extension-is-not-validated`, `r-lit-8-fix-without-two-levels-is-not-validated`; the fixture `test/data/export/natop/prelude-gcd-bitwise.ndjson` (the dependency cone of the four operations in v4.36.0 exports, 342 declarations). The fixture `prelude-gcd-bitwise-thms.ndjson` is the same export with theorems such as `Nat.gcd 1000 375 = 125` and `Nat.xor 1000 375 = 671` appended. KC kernel: `kc-kernel-natop-corpus-agrees` (every input above replayed against the CL kernel with probe theorems that compute with gcd, land, lor and xor: the real prelude in the modes validated and assume, a forged input in the mode validated, and also assume if it was recorded in that mode; verdicts, extension IDs and the validated flags equal), `kc-kernel-natop-fix-parts-and-equations` (FIX-PARTS and each equation, white box), and the `-thms` fixture on the KC reference interpreter (`kc-kernel-export-fixtures-agree`). As for NATOP-DIV, the KC kernel checks the equations one at a time, and reads the parts again for W-FIX and the step; Mutants: `natop-fix-*`, `natop-gcd-*`, `natop-bw-*` and `kc-natop-fix-*`, `kc-natop-gcd-*`, `kc-natop-bw-*` in scripts/mutants.py.

### §7.4 Theorem — D-THM

```
us; · ⊢ T : Prop     us; · ⊢ v : T
──────────────────────────────────
E ⊢ (theorem c.{us} : T := v) ok
```

- [LEAN] The requirement `T : Prop` is confirmed by the Lean Kernel Arena tutorial (`tutorial/Tutorial.lean`, item `bad_decl nonPropThm`: "The type of a theorem has to be a proposition"; arena HEAD e38a7d3). Q-2 is closed.
- It is not needed for consistency.
- It is stricter than the type theory, so it can cause only false rejection.

Test: `decl-theorem-must-be-prop`.

### §7.5 Opaque — D-OPAQUE

```
us; · ⊢ T : Sort u     us; · ⊢ v : T
────────────────────────────────────
E ⊢ (opaque c.{us} : T := v) ok
```

As D-DEF, but no equation is added. An opaque constant never unfolds [MATH; L4L]. Its axiom set includes the axioms of v. Surface syntax: `(opaque c (u…) T v)`. Test: `decl-opaque`.

### §7.6 Quotient — Q-INIT

The kernel does not trust a quotient declaration from the input [EXT]. Implementation: `kernel/quot.kc` and `src/kernel/quot.lisp`. Each export `quot` record becomes a quotient declaration `(c, us, T, kind)` (§8.3, M-7).

Fixed types (binder names and binder info have no meaning):

```
Quot.{u}        : {α : Sort u} → (r : α → α → Prop) → Sort u            (format 3.1.p)
                | {α : Sort u} → (r : α → α → Prop) → Sort (max 1 u)    (format 3.2.p, Lean PR #15370)
Quot.mk.{u}     : {α : Sort u} → (r : α → α → Prop) → α → Quot r
Quot.lift.{u,v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β)
                  → (∀ a b, r a b → Eq (f a) (f b)) → Quot r → β
Quot.ind.{u}    : {α : Sort u} → {r : α → α → Prop} → {β : Quot r → Prop}
                  → (∀ a, β (Quot.mk r a)) → ∀ q, β q
```

**Q-INIT** [MATH]. A quotient declaration is valid iff all of these hold:

- D-FRESH: c is not in E.
- c is the fixed name of its kind: `type` ↦ `Quot`, `ctor` ↦ `Quot.mk`, `lift` ↦ `Quot.lift`, `ind` ↦ `Quot.ind`.
- us has one name (two for `lift`), pairwise distinct.
- `Eq` and `Eq.refl` are in E with this exact shape: `Eq.{w} : Π (α : Sort w) (a b : α), Prop` is an inductive type with 2 parameters, 1 index and the one constructor `Eq.refl.{w} : Π (α : Sort w) (a : α), Eq α a a`. The type of `Quot.lift` uses Eq.
- Prerequisite quotient primitives exist in E with their genuine `:quot` kind (never an ordinary definition or axiom of the same name): `Quot` (`:type`) for `Quot.mk`, `Quot.lift`, and `Quot.ind`; and `Quot.mk` (`:ctor`) for `Quot.ind` (`SOUNDNESS.md` R-QUOT-1).
- T is syntactically equal (`expr-equal`) to the fixed type of the kind, written with the names us (arena `bugs/quot-bad-type`).
- `us; · ⊢ T : Sort s`.

The constant enters E with kind `:quot`. It never unfolds. `Quot.sound` is an ordinary axiom of the library. R-QUOT (§5.1) fires only on constants of kind `:quot`.

Tests: `quot-*` in `test/test-quot.lisp`.

### §7.7 Inductive types

Normative design: `doc/design/inductive.md`. Implementation: `kernel/inductive.kc` (KC, the trusted kernel) and `src/kernel/inductive.lisp` (CL prototype, the differential oracle). Sources: [MATH; BOOK *Secret Life of Inductive Types*; L4L].

**Input.** An inductive declaration is one mutual block: level parameters `us`, a number of parameters p, and types `(I_j, T_j, ctors_j)`, where each constructor is `(c, C)`. The export reader builds it from one `inductive` record (§8.3, M-6). The other fields of the record are *claims* (I-EXPORT). Surface syntax: `(inductive (u…) p ((I T ((c C) …)) …))`.

**Checks.** All are [MATH] unless marked. A failure gives REJECTED, except where I-NESTED gives UNKNOWN.

| Tag | Check |
|---|---|
| I-FRESH | The type names, the constructor names and the generated names `I_j.rec` are not in E and are pairwise distinct. D-UPARAMS also applies. |
| I-CLOSED | Each `T_j` and each `C` has no loose bound variable and no free variable (MALFORMED). |
| I-TYPE | `us; · ⊢ T_j : Sort s`. The telescope of `T_j`, opened with whnf at each step, is `Π (ps : P) (is : X_j), Sort ℓ_j` with at least p binders. |
| I-MUTUAL | For j > 1, the first p binder types of `T_j` are definitionally equal to those of `T_1`, and the binders are opened with the *same* parameter fvars. `ℓ_j == ℓ_1` (equivalence, §3.2). Call it ℓ. |
| I-CTOR | In E extended with the types: `us; · ⊢ C : Sort s`. The binders of C are manifest Πs (no whnf on C: arena `056_reduceCtorType`). The first p binder types are definitionally equal to the parameter types, and are opened with the parameter fvars. The other binders are the fields `b_1 … b_n`. |
| I-UNIV | Each field type has `F_i : Sort s_i` with `s_i ≤ ℓ`, unless `ℓ == 0`. |
| I-POS | Strict positivity of each field type F. Let w = whnf(F). If no block type occurs in w: OK. If w = `Π y:D. E`: no block type occurs in D, and E (opened) is positive. If w = `I_j.{us} ps idx`: the levels are exactly the parameters `us`, the argument count is p + the index count of `I_j`, the ps are exactly the parameter fvars, and no block type occurs in idx. A field is *recursive* when this last case is reached; the Π binders on the way are its telescope `ys`. Otherwise REJECT (for example a block type in an index argument of an inductive of E), except the UNSUPPORTED case of I-NESTED. |
| I-RESULT | The body of the constructor telescope is *syntactically* `I_k.{us} ps idx`, with the conditions of the last case of I-POS. |
| I-NESTED | Before the other checks (after I-FRESH, D-UPARAMS, I-CLOSED): a *nested occurrence* is a subterm `J.{ls} As idx` of a constructor type (after its p parameters) where J is an inductive type of E, `As` are its first `nparams(J)` arguments, and a type of the block occurs in `As`. If the block has one, the kernel translates the block to a mutual block, checks the translated block with all rules of this table, and translates its recursors back (§7.7.1) [ASSUMPTION]. REJECTED if `As` mentions a field (a loose bound variable) [LEAN] or if `ls` has the wrong length. An occurrence that I-POS meets in a parameter argument of an inductive of E, and that the syntactic translation did not replace (only whnf exposes it), gives UNSUPPORTED [ARCH]. |
| I-ELIM | The recursors eliminate into every universe (`Sort u`, u a new level parameter) iff `1 ≤ ℓ` for all valuations, or the block has one type and that type has zero constructors, or one constructor whose every field is a proof (its sort is `== 0`) or occurs directly as an argument of the constructor's result type. Otherwise they eliminate only into Prop. [MATH] Large elimination from `Or` would contradict proof irrelevance. |
| I-K | The recursor is K-like iff `ℓ == 0`, the block has one type, and that type has one constructor with zero fields. |
| I-REC | For each `I_j`, the kernel generates `I_j.rec.{[u,] us} : Π ps (motive_1 … motive_m) (minor_c …) (is : X_j) (t : I_j ps is), motive_j is t`. `motive_i : Π (is : X_i) (t : I_i ps is), Sort u` (or Prop). The minors are for every constructor of the block, in block order. `minor_c : Π (bs : F) (ih_i : Π ys, motive_{m_i} idx'_i (b_i ys))…, motive_k idx_c (c ps bs)`, with one ih for each recursive field i, in order. The rule for c is `rhs = λ ps motives minors bs, minor_c bs (λ ys, I_{m_i}.rec ps motives minors idx'_i (b_i ys))…`. Each `I_j.rec` has the rules for the constructors of `I_j` only. |
| I-EXPORT | When the input has claims, each one must equal the derived value (design §6). Types and rhs: the claim must be syntactically equal to the generated object, or it must type-check (rhs: with the required rule type) and then be definitionally equal. The type check comes first, so that proof irrelevance cannot equate an ill-typed claim (arena `rec-rule-proof-irrel`, `rec-type-proof-irrel`). The elimination level name is read from the claimed recursors. |

**Block-wide flags** [LEAN]. `isRec` holds for every type of the block when some constructor of the block has a recursive field; `isReflexive` likewise for a recursive field with a non-empty telescope `ys`. Lean v4.36.0 computes them so (fixture `lean-m3.ndjson`, blocks `MA`/`MB` and `MC`/`MD`).

**What enters E.** On success, E receives the types (`:inductive`), the constructors (`:constructor`) and the generated recursors (`:recursor`), with derived data. Never the claimed objects. Soundness does not depend on the claims.

**Staging [ARCH].** During the check, the block's constants are in an extension of E (`env.lisp`). The extension sees its parent, so it cannot hide or replace a constant. A new conversion cache starts each time the extension grows (R-CACHE-1). E itself changes only after every check passed (ENV-1).

**Self-check [ARCH].** After generation, the kernel type-checks each recursor type and checks that each rhs has the rule type `Π ps motives minors bs, motive_k idx_c (c ps bs)`. The checks above imply both. A failure is a kernel bug: INVARIANT (UNKNOWN), never ACCEPTED.

**Divergences.** I-UNIV, I-ELIM and I-K use level equivalence, not syntax (as D-1). [LEAN] The reference kernel removes type annotations (`outParam`, `optParam`, `autoParam`, …) from the parameter types of the recursors it generates; this kernel keeps the parameter types as written, because removing them would identify these constants by name. The two recursor types are definitionally equal (each annotation is an identity definition), so I-EXPORT accepts Lean's claim through its conversion path, after the claim type-checks. On the arena `good/` corpus, all 220 uses of the conversion path are of this kind. The type telescope uses whnf; the constructor telescope does not. Axiom tracking: every constant of the block has the axioms of the constants used in the types and the constructor types.

Tests: `test/test-inductive.lisp`, `test/test-nested.lisp`.

### §7.7.1 Nested inductive types (I-NESTED)

Implementation: `kernel/nested.kc` (KC, the trusted kernel) and `src/kernel/nested.lisp` (CL prototype, the differential oracle). Design: `doc/design/inductive.md` §9. Reference: Lean v4.36.0 `elim_nested_inductive` [SRC-K], confirmed on exports (fixture `test/data/export/inductive/lean-nested.ndjson`, source `lean-nested.lean`).

**Translation.** Let ps be the parameter fvars, opened from the first type of the block. Each constructor type is opened with ps (its first p binders must be manifest Πs; else there is no translation and I-NESTED applies as in the table). A walk replaces each outermost nested occurrence `J.{ls} As idx` by `aux.{us} ps idx`:

1. Occurrences are equal when `J.{ls} As` are syntactically equal; equal occurrences share one auxiliary type.
2. A new occurrence of J creates one auxiliary type for *each* member J' of J's block, in block order: `aux' : Π ps, T_J'[ls][As]`, where `T[ls][As]` is the type with the level parameters replaced by ls and the first `nparams(J)` manifest Π binders instantiated by As (UNSUPPORTED if they are not manifest). The constructors of aux' are J''s constructors, instantiated in the same way.
3. Order [LEAN]. A worklist: the constructors of the original types in block order, then those of each auxiliary type in creation order. In one constructor type, the walk is top-down, function before argument, binder domain before body. The k-th auxiliary type gets the recursor name `I_1.rec_k` (I_1 the first type of the block, k from 1), and its motive is motive `m + k`.

The translated block (the original types with translated constructors, then the auxiliary types) is checked as an ordinary mutual block: I-TYPE … I-REC. So I-UNIV, I-POS, I-ELIM and I-K apply to the translated block. Example: `N : Prop` with `N.n2 : And N N → N` eliminates only into Prop, because the translated block has two types. `isRec` and `isReflexive` are those of the translated block. `numNested` is the number of auxiliary types.

**Translation back.** In the generated recursor types, rule types and rules, `aux ps' rest` becomes `J.{ls} As[ps'] rest`, `aux.c ps' rest` becomes `J.c.{ls} As[ps'] rest`, and `aux.rec` becomes `I_1.rec_k`. The rules of `I_1.rec_k` are for J's constructors, and its major premise type is J (R-IOTA, R-IOTA-ETA). E receives the original types, the original constructor types and the translated-back recursors; never an auxiliary constant.

**Checks after the translation back** [ARCH]:

- each original constructor type is a type, and its parameter types are definitionally equal to the parameter types (I-CTOR on the original). [MATH] The translation can remove an argument of `As` (when J does not use its parameter), so the translated block alone does not show that the original is well typed (arena `nested-unused-param`; SOUNDNESS.md R-NEST-1);
- the translation back of each translated constructor body is syntactically the original body (INVARIANT);
- no auxiliary name occurs in a translated-back object (INVARIANT);
- the self-check of I-REC, again, in an extension of E that has only the original types, the original constructors and the translated-back recursors (INVARIANT);
- the names `I_1.rec_k` are fresh (I-FRESH);
- I-EXPORT on the original block: the claimed recursors are `I_j.rec` and `I_1.rec_k`, matched by name (the export does not sort them), with `all` = the original names and `numNested` = the number of auxiliary types.

**Correctness argument** [ASSUMPTION; outside the published metatheory, SOUNDNESS.md R-META]. Claim: if the translated block is a valid mutual block, then the nested block is valid, and the translated-back recursors with their rules are a valid eliminator for it. Sketch, for one auxiliary type `aux ≈ J As`:

1. *Model.* Interpret the mutual block in the usual set-theoretic or realizability model of inductive families: the types are the least fixed point of a strictly positive operator. In the nested block, J As is the least fixed point of J's operator at As, and As mentions the block types only positively and outside indices (I-POS on the translated block; J's own constructors are strictly positive in J's parameters where the block types occur, because the instantiated constructor types pass I-POS as constructors of aux).
2. *Isomorphism.* The map `φ : aux ps → J As` that sends `aux.c ps fs` to `J.c As fs` (with φ applied to the recursive fields) is a bijection between the two fixed points, by induction on both sides, because the two families have the same constructors with the same field types up to the substitution `aux ps := J As`. This is the standard result that nested inductive types reduce to mutual ones (Lean 4 elaborator and kernel; Coq's nested inductives; the Lean 4 Metatheory work by Carneiro treats only the mutual case).
3. *Transport.* Under φ, the type of `aux.rec` becomes the type of `I_1.rec_k`, and each rule of `aux.rec` becomes the corresponding rule with J's constructors. Since the mutual recursors are sound for the mutual block, the transported ones are sound for the nested block. The rule `rhs_c` is the same term after the replacement, and iota on `J.c As' fs` is iota on `aux.c ps fs` transported, provided `J As'` and `J As` are convertible, which the typing of the recursor application ensures.
4. *Uniqueness of the occurrence.* The translation identifies syntactically equal occurrences only. Two convertible but syntactically different occurrences get two auxiliary types, each isomorphic to J As by step 2. This gives two eliminators for the same type, which agree on constructors; consistency is not affected (Lean does the same).

What is not covered by a published proof: steps 2 and 3 for Lean's type theory with proof irrelevance, definitional eta and impredicative Prop. The checks after the translation back show that the translated-back objects are well typed in the nested environment; they do not show that the computation rules are consistent. That is the assumption.

### §7.8 Unsafe and partial

[ARCH] Unsafe and partial declarations are excluded.

- A declaration marked unsafe or partial gets UNKNOWN (declined), never ACCEPTED.
- [LEAN] A safe declaration that references one directly gets REJECTED (V-6 in `verdict.lisp`), as in the reference kernel ("safe declaration must not contain partial declaration"; arena `tutorial/140_falseFromUnsafe`, `141_falseFromPartial`). A declaration that references it only through another failed declaration gets UNKNOWN (dependency, V-4).
- The kernel `DECL` has no unsafe or partial flag, and the kernel has no relaxed check. The shell must never pass an unsafe or partial declaration to the kernel. The shell gives such a declaration the verdict UNKNOWN itself.

[L4L §5] lists the checks that the reference kernel disables for these declarations.

---

## §8 Export format 3.1.0 ingestion (Milestone 4)

Source: [EXT], [ARENA]; details in `doc/research/export-and-arena.md`. The reader rules RD-1 to RD-13 and the mapping M-1 to M-7 are in §8.7. Two implementations exist (ARCHITECTURE.md ADR-024):

- `src/shell/json.lisp` and `src/shell/export.lisp` (Common Lisp). They are in the TCB of the CL path (SOUNDNESS.md §2.1, R-READ-1). For the certified path they are only a differential oracle.
- `kernel/export.kc` (KC), after the JSON step of the reference interpreter (doc/design/calculus.md §10 C-14). `--certify` uses this reader (SOUNDNESS.md §2.4).

Each rule has fixtures in `test/data/export/`; each fixture has a sidecar `NAME.expect` (accept, reject or unknown). `test/test-kc-reader.lisp` has negative cases for each rule.

### §8.1 File structure

- The file is NDJSON: one JSON value per line, UTF-8. Line 1 is a `meta` header.
- The JSON parser is strict (RFC 8259). These are malformed input:
  - invalid UTF-8,
  - trailing characters after the value,
  - a duplicate key in an object,
  - an unescaped control character in a string,
  - a lone UTF-16 surrogate (as a `\u` escape or as a raw character),
  - nesting deeper than 512 levels.
- Key comparison is case-sensitive. A number with a fraction or an exponent is malformed, because the format has only integers. Digits are ASCII only.
- An empty line, or a line that is not a JSON object, is malformed.
- The header must be an object with the single key `meta`, and `meta.format.version` must be a string. The reader does not examine the other header fields, because they have no logical meaning.
- The version must be `3.1.y` (major 3, minor 1). Any other version (including `3.0.x` and `3.2.x`) gives UNKNOWN [unsupported] for the whole file and the reader checks nothing. Version 3.0.0 used other key names and version 3.2.0 (`Lean v4.38.0-rc1`) introduces per-inductive feature flags and `byteArrayVal`; see the research notes.
- Key order inside objects is not significant.

### §8.2 Index tables

There are three tables:

- Names: key `in`. Index 0 is anonymous.
- Levels: key `il`. Index 0 is `zero`.
- Expressions: key `ie`. Nothing is predefined.

Rules:

- An index is a natural number (a JSON integer ≥ 0, of any size).
- A duplicate definition of an index is malformed input. This includes a redefinition of a predefined index 0.
- A use before the definition is malformed input.
- A use of an undefined index is malformed input.
- Indices can be sparse and out of order (arena `sparse-name-index`, `level-index-out-of-order`). The tables are hash tables.
- One index gives one Lisp object, so the sharing of the file is kept.

### §8.3 Records

The record grammar is in `doc/research/export-and-arena.md`. The reader validates every record completely:

- A record has exactly the fields of its kind. A missing field, an extra field or an unknown kind is malformed input. A record that has two kind fields is malformed input.
- Each field has a type: natural number, boolean (`true`/`false` only), string, index into a table, array of indices, or an enumeration. A value of the wrong type is malformed input.
- Enumerations: `binderInfo` ∈ `default|implicit|strictImplicit|instImplicit`; `safety` ∈ `unsafe|safe|partial`; `hints` ∈ `"opaque"|"abbrev"|{"regular":n}`; quotient `kind` ∈ `type|ctor|lift|ind`. Any other value is malformed input.
- `natVal` is a decimal string of ASCII digits, of any size, with no sign and no leading zero (except `"0"`). The value is exact (a bignum).
- `strVal` is a JSON string. Escapes and surrogate pairs give the Unicode scalar values.
- `mdata` is transparent: its index maps to the inner expression [MATH]. The `data` field must be an object. Its content is not examined.
- The reader validates binder info and `nondep`, then the kernel ignores them [MATH].
- `fvar` and `mvar` records do not exist. Any such record is malformed input.

Declarations:

| Record | Item |
|---|---|
| `axiom`, `isUnsafe` false | kernel axiom |
| `def`, `safety` = `safe` | kernel definition. `hints` and `all` are ignored. |
| `thm` | kernel theorem. `all` is ignored. |
| `axiom` with `isUnsafe` true, `def` with `safety` `unsafe` or `partial` | pending item: UNKNOWN [unsupported], "unsafe/partial declarations are outside proof checking" (§7.8) |
| `inductive`, no `isUnsafe` true, at least one type | kernel inductive declaration (§7.7). Input: the types in record order; for each type, the `ctor` records whose `induct` names it, in record order; `levelParams` and `numParams` of the first type. Every other field is a claim (I-EXPORT). |
| `inductive` with an unsafe type, ctor or rec, or with no types | pending item: UNKNOWN [unsupported] |
| `opaque`, `isUnsafe` false | kernel opaque declaration (§7.5). `all` is ignored. |
| `opaque` with `isUnsafe` true | pending item: UNKNOWN [unsupported] (§7.8) |
| `quot` | kernel quotient declaration (§7.6, M-7) |

A pending item carries every name that the record declares. For `inductive`, these are the names of the types, the constructors and the recursors, plus the names in the `ctors` and `all` lists of each type. All these names count as not accepted, so a dependent declaration gets UNKNOWN [dependency] (V-4). The same set of names is marked failed when a kernel inductive declaration is not accepted (V-5).

### §8.4 Redundant data is untrusted

[MATH] Several export fields are derivable. The checker treats each of them as an untrusted claim and verifies or recomputes it:

- recursors and their rules
- `k`
- `all`
- `isRec`, `isReflexive`
- `cidx`
- `numParams`, `numIndices`, `numFields`, `numMotives`, `numMinors`, `numNested`
- `induct`
- `hints`

Arena tests that check this include `orphan-ctor`, `orphan-rec`, `extra-rec`, `inductive-forged-all`, `inductive-split-all`, `rec-k-lie`, `nat-rec-k-lie`, `rec-rule-wrong-arg`, `rec-missing-ih`, `unit-rec-rule`, `nested-rec-hijack`, `nested-rec-rule-nfields` and `ctor-num-fields`.

Implementation (M3): for an `inductive` record, §7.7 I-EXPORT compares every field of every type, ctor and rec record with the derived value. `hints` of definitions stay ignored (§7.3).

### §8.5 Declaration order

The checker processes declarations in file order. A use of an undeclared constant is a REJECT (Q-7).

### §8.6 Verdicts for the whole file

The reader reads the whole file before the kernel checks a declaration.

| Reader outcome | Verdict for the file | Exit code |
|---|---|---|
| malformed input (any rule of §8.1–§8.3, or any other error while reading a line) | one verdict REJECTED [malformed], with the line number. No declaration is checked. | 1 |
| unsupported format version | one verdict UNKNOWN [unsupported] | 2 |
| the file cannot be opened or read (I/O error) | UNKNOWN [input] | 4 |
| success | one verdict per item (§9) | §9.4 |

The arena reference page requires that duplicate and undefined indices are rejected. A malformed file gets one REJECTED verdict because the reader cannot give a meaning to any part of it.

CLI: `lean4lisp check --format ndjson FILE`. A path that ends in `.ndjson` selects this format without `--format`. The path `-` reads standard input; the arena runs `checker < "$IN"`, so its run line is `lean4lisp check --format ndjson -`.

### §8.7 Reader rules and mapping

These rules are the complete list of what a reader checks (RD) and builds (M). Both readers implement exactly these rules. A violation of RD-1 or RD-3 … RD-13 is malformed input with the line number (REJECTED [malformed] for the whole file, §8.6). A violation of RD-2 is UNKNOWN [unsupported] for the whole file. The first line that violates a rule decides the outcome.

| Rule | Check |
|---|---|
| RD-1 | Line 1 is a JSON object with the single key `meta`, and `meta.format.version` is a string. |
| RD-2 | The version is `M.m.p`: three non-empty strings of ASCII digits (the third part is the text after the second dot), with M = 3 and m ∈ {1, 2}. Otherwise UNSUPPORTED. The other header fields are not examined. |
| RD-3 | Every later line is one JSON value (§8.1), and that value is an object. An empty line is malformed. |
| RD-4 | A record with key `in`, `il` or `ie` has exactly one other key, its kind. Any other record has exactly one key, its kind. |
| RD-5 | The kind is one of: names `str {pre, str}`, `num {pre, i}`; levels `succ` (a level), `max` and `imax` (an array of two levels), `param` (a name); expressions `bvar` (a natural number), `sort` (a level), `const {name, us}`, `app {fn, arg}`, `lam` and `forallE {name, type, body, binderInfo}`, `letE {name, type, value, body, nondep}`, `proj {typeName, idx, struct}`, `natVal`, `strVal`, `byteArrayVal` (format `3.2.p` only, even-length lowercase hex string), `mdata {expr, data}`; declarations `axiom`, `def`, `thm`, `opaque`, `quot`, `inductive` (with 11-field `isReflexive` type records in `3.1.p` and 15-field feature-flag type records `isImpredicative`, `isK`, `hasProjections`, `hasEta`, `hasLargeElim` in `3.2.p`) with the fields of `doc/research/export-and-arena.md`. Any other kind (including `fvar`, `mvar` and the 3.0.0 keys) is malformed. |
| RD-6 | A payload object has exactly the fields of its kind: no missing field and no extra field. |
| RD-7 | Field types: a natural number is a JSON integer ≥ 0; a boolean is `true` or `false`; a string; an object; a name, level or expression is an index that is defined; an array of these. |
| RD-8 | An index (the value of `in`, `il`, `ie`, or a reference) is a natural number. |
| RD-9 | An index is defined at most once in its table. Name index 0 (anonymous) and level index 0 (zero) are predefined, so a record that defines them is a duplicate. |
| RD-10 | A reference names an index that an earlier line defined. |
| RD-11 | Enumerations, case-sensitive: `binderInfo` ∈ `default`, `implicit`, `strictImplicit`, `instImplicit`; `safety` ∈ `unsafe`, `safe`, `partial`; `hints` ∈ `"opaque"`, `"abbrev"`, `{"regular": n}` with n a natural number; quotient `kind` ∈ `type`, `ctor`, `lift`, `ind`. |
| RD-12 | `natVal` is a non-empty string of ASCII digits with no leading zero (except `"0"`). The value is exact. |
| RD-13 | Any other error while reading a line is malformed: invalid UTF-8, a line that is not exactly one JSON value, a duplicate key in any object at any depth, nesting deeper than 512, a number with a fraction or an exponent, a bad escape or a lone surrogate (§8.1). |

| Rule | Construction (no check) |
|---|---|
| M-1 | One index gives one object: every reference to an index is the same object (the sharing of the file is kept). |
| M-2 | `mdata` is transparent: its index maps to the inner expression. |
| M-3 | Binder names, `binderInfo` and `nondep` are validated, then dropped (they have no logical meaning, §2.4). |
| M-4 | `axiom` (isUnsafe false), `def` (safety safe), `thm` and `opaque` (isUnsafe false) become kernel declarations. `all` is dropped. The hints of a `def` go to the kernel, which checks their shape. |
| M-5 | `axiom` or `opaque` with isUnsafe true, `def` with safety unsafe or partial, and an `inductive` record with an unsafe type, ctor or rec record, or with no type, become a pending item: UNKNOWN [unsupported]. A pending item names every constant that the record declares: for `inductive`, for each type its name, its `ctors` list and its `all` list, then the name of each ctor record, then the name of each rec record (each name once, at its first position). It is unsafe if the record is unsafe or partial. |
| M-6 | Any other `inductive` record becomes a kernel inductive declaration (§7.7): the types in record order; for each type, the ctor records whose `induct` names it, in record order; the `levelParams` and `numParams` of the first type. Every field of every type, ctor and rec record is a claim (I-EXPORT). The item declares: for each type its name, the names of its constructors and its recursor name; then, for each type claim, its name, `all` and `ctors`; then each ctor claim name and each rec claim name (each name once). |
| M-7 | A `quot` record becomes a kernel quotient declaration (name, levelParams, type, kind), §7.6. |

---

## §9 Verification contract and CLI

### §9.1 Verdicts

| Verdict | Meaning |
|---|---|
| ACCEPTED | The declaration is valid in the reported environment, and its axioms satisfy the policy. |
| REJECTED | The checker established a violation of a kernel rule, malformed input, or an axiom-policy violation. |
| UNKNOWN | The checker cannot establish validity or invalidity. |

The meaning of ACCEPTED is defined in SOUNDNESS.md §1.

### §9.2 Categories

From `src/shell/verdict.lisp`:

| Kernel outcome | Verdict | Category |
|---|---|---|
| normal return, policy satisfied | ACCEPTED | `ok` |
| `kernel-rejection` | REJECTED | `kernel-rule` |
| `malformed-input` | REJECTED | `malformed` |
| axiom policy violated | REJECTED | `axiom-policy` |
| `unsupported-construct` | UNKNOWN | `unsupported` |
| `resource-exhausted`, `storage-condition` | UNKNOWN | `resource` |
| uses a constant that was not accepted | UNKNOWN | `dependency` |
| uses an unsafe or partial constant (§7.8) | REJECTED | `kernel-rule` |
| any other condition | UNKNOWN | `internal` |
| pending item from the export reader (§8.3) | UNKNOWN | `unsupported` |

For a whole export file, §8.6 adds REJECTED [malformed] and UNKNOWN [unsupported] when the reader fails.

### §9.3 Aggregation

One status covers a whole input file:

- REJECTED if any declaration is rejected,
- else UNKNOWN if any declaration is unknown,
- else ACCEPTED.

An empty input is UNKNOWN.

### §9.4 Exit codes

| Code | Meaning |
|---|---|
| 0 | ACCEPTED |
| 1 | REJECTED |
| 2 | UNKNOWN (arena "declined") |
| 3 | UNKNOWN because of an internal error |
| 4 | input unreadable or unparseable |

Codes 0, 1 and 2 match the arena contract [ARENA]. The arena scores 3 and 4 as errors.

### §9.5 Axiom tracking and policy

- Each checked constant records its transitive axiom set: the axioms of every constant in its type and value, plus itself if it is an axiom.
- An axiom policy is `:any`, a list of allowed axiom names (`--allow-axioms`, name-only: it authenticates axiom names, not their types), or `--allow-standard-axioms` (which allows only `propext`, `Quot.sound` and `Classical.choice` *and* validates their canonical universe parameters, canonical types and prerequisite primitive provenance).
- A declaration whose axiom set exceeds the policy, or whose export claims reference a declaration rejected by the policy, is REJECTED, category `axiom-policy`.
- The constant stays in E. Its dependents inherit the violation through their own axiom sets (and through policy-rejected dependency tracking for export claims).
- [EXT] The expected axioms for Lean are `propext`, `Classical.choice` and `Quot.sound`. `sorryAx` marks an incomplete proof.

CLI options: `--allow-axioms A,B`, `--allow-standard-axioms`, and `--no-axioms`.

**Extensions** (doc/design/literals.md §2). An assumed extension is tracked as an axiom is.

- An extension ID is a string such as `ext:Nat.div`. It is not a name, so it can never be confused with a Lean constant of the same spelling.
- When a check uses R-NATOP for an operation that is not validated (mode `assume`), the kernel records `ext:Nat.<op>` (`*extensions-used*`).
- Each checked constant records its transitive extension set: the IDs that its own check recorded, plus the extension sets of every constant in its type and value. For an inductive block: of the constants in its types; the block shares one set. The constants that a literal abbreviates count (§4.8).
- ACCEPTED means: valid relative to the reported axioms **and** the reported extensions. The CLI prints them as `extensions: ext:Nat.div, …` under the verdict.
- An extension policy is `:any` or a list of allowed IDs. A declaration whose extension set exceeds it is REJECTED, category `axiom-policy`. CLI: `--allow-extensions X,Y` and `--no-extensions`. `--no-axioms` and `--allow-axioms` do not restrict extensions; use both options for a strict check.
- Validated operations, C-NATLIT and C-STRLIT record nothing (§4.8, §5.3).

Tests: `decl-axiom-tracking`, `decl-axiom-policy`, `literal-natop-assume-reports-extension`, `literal-extension-policy`, `literal-extensions-are-transitive`.


---

## §10 Ambiguities and open questions

**Q-1. Kernel version drift.** The rules target v4.36.0. Several items are [SRC-K] and were not read from v4.36.0 source. Action: read `src/kernel/*.cpp` of v4.36.0 and update the tags.

**Q-2. Theorem type must be Prop.** CLOSED 2026-12-01. The Arena tutorial requires it (`bad_decl nonPropThm`). Test: `decl-theorem-must-be-prop`.

**Q-3. Theorem unfolding.** RESOLVED in M3, 2026-12-01: theorems unfold (§5.1 R-DELTA). History: M2 did not unfold theorems, with this argument: a theorem is always a proof, so C-PROOF-IRREL equates it with every other proof of its proposition, and no M2 position needs a proof to reduce. M3 adds iota, and iota needs the major premise to reduce to a constructor. The major premise of `Acc.rec` (well-founded recursion) is a proof, often a theorem. Evidence: Lean v4.36.0 `leanchecker` accepts `theorem accVal_eq : accVal = Nat.zero := Eq.refl Nat.zero`, where `accVal := Acc.rec … Nat.zero acc0` and `acc0` is a theorem (`test/data/export/inductive/lean-m3.ndjson`; the Lean elaborator refuses the same `rfl`, so the theorem was appended to the export by hand). Thus the reference kernel unfolds theorems. Unfolding a checked theorem is sound: its equation `c ≡ v` holds. Test: `decl-theorems-unfold`; mutant `theorem-does-not-unfold`.

**Q-4. Nat extension operations.** RESOLVED 2026-12-01. The official v4.36.0 checker accelerates `Nat.succ` and exactly 14 binary operations (add, sub, mul, div, mod, gcd, beq, ble, land, lor, xor, shiftLeft, shiftRight, pow), by name, even for a fake definition. It does not accelerate `log2`, `pred` or `sqrt`. Evidence and the guard probes: doc/research/literals-v4.36.md. Our guards (§5.3) are size guards of our own; they give UNKNOWN where the reference kernel gives an error.

**Q-5. String literal representation in v4.36.** RESOLVED 2026-12-01. `String` is a structure with the constructor `String.ofByteArray`; the literal expands to `String.ofList` of `Char.ofNat (natLit c)` over the code points (§4.8; doc/research/literals-v4.36.md). All 12 arena tests with `strVal` are v4.36.0 exports and declare `String.ofList`.

**Q-6. Mutual and nested inductives.** Mutual blocks: RESOLVED in M3 (§7.7 I-REC). The order of motives (block order), minors (all constructors in block order), the motive names and the elimination level name agree with Lean v4.36.0 (test `inductive-export-matches-lean-syntactically`). Nested blocks: RESOLVED 2026-12-01 (§7.7.1). The order of the auxiliary types, the names `I_1.rec_k` and nested occurrences under binders (`RT.mk : (Nat → List RT) → RT`) agree with Lean v4.36.0 (fixture `lean-nested.ndjson`, same test). The correctness of the translation stays an [ASSUMPTION] (SOUNDNESS.md R-META).

**Q-7. Declaration order.** The format does not state the order. Do arena files always declare dependencies first? The exporter does, and §8.5 assumes it.

**Q-8. REJECTED on algorithmic failure.** When `defeq-p` returns NIL, we REJECT. A NIL result is not a proof of inequality (§6.1). The reference kernel also rejects in this case. So REJECTED means "not derivable by the algorithmic rules", not "semantically invalid". Should some such cases be UNKNOWN? The arena counts a false REJECT as a completeness error, not a soundness error.

**Q-9. Level procedure divergence (D-1).** Our procedure is complete for §3.2. The reference kernel's procedure may be incomplete. An arena "must reject" test that relies on an incompleteness of Lean would see us accept a semantically valid equation. Arena tests `level-imax-leq` and `level-imax-normalization` are consistent with us: we reject `u ≤ imax u v` (test `level-leq`).

**Q-10. Init.Prelude identity.** RESOLVED 2026-12-01 by verification, not by trust: NAT-SHAPE, BOOL-SHAPE and STR-SHAPE (§4.8) check the shapes, NATOP-VALID (§7.3) checks the defining equations, and an operation that is not validated is reported when it is used (mode `assume`) or not accelerated (mode `validated`). The arena promise is used only to explain why `assume` agrees with the reference kernel.

**Q-11. Literal without Nat.** RESOLVED 2026-12-01: REJECTED by T-NATLIT or T-STRLIT, with the shape checks of §4.8.

**Q-12. Export format minor versions.** RESOLVED 2026-12-20: Lean v4.38.0-rc1 introduced export format 3.2.0 (Kernel Renovation) with per-inductive feature flags (`isImpredicative`, `isK`, `hasProjections`, `hasEta`, `hasLargeElim`), `Quot` in `Sort (max 1 u)`, extended `eta` / `unit-like` rules, and `byteArrayVal` + `ByteArray` / `String` literal reductions. RD-2 accepts both `3.1.p` (`M = 3, m = 1`) and `3.2.p` (`M = 3, m = 2`), while `3.3.p` and later minor versions yield UNKNOWN [unsupported] (exit code 2) rather than a false REJECTED [malformed].

**Q-13. Validation of fields that have no logical meaning.** The kernel ignores binder info, `nondep`, `hints` and the `mdata` content, but the reader validates their shape (§8.3). An exporter that emits a new binder info value gives REJECTED [malformed]. This is the fail-closed choice.
