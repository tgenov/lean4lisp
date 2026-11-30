# Research notes: Lean 4 kernel rules

Status: research record, 2026-11-30.

Sources:

- *Type Checking in Lean 4* (ammkrn), all technical chapters.
- Carneiro, *Lean4Lean*, arXiv 2403.14064v3 (Sep 2025).

Tags:

- [MATH]: required for soundness.
- [IMPL]: a reference-kernel choice. We can change it if the change stays sound.
- [SRC-K]: recalled from the C++ kernel, not from the two sources. **Verify against the kernel source before relying on it.**

## 1. Levels

Semantics [MATH]: valuation v : params → ℕ, with `imax a b = 0 if b = 0 else max a b`. ℓ ≡ ℓ' iff ⟦ℓ⟧v = ⟦ℓ'⟧v for every v. `n ⊢ ℓ ok` iff every param is a declared param.

Two procedures:

- Book (trepplein): complete. It uses a balance-based leq and case-splits on `imax _ p`.
- C++ [SRC-K]: normalise and compare structurally. This is sound but possibly incomplete.

## 2. Expressions

`bvar | fvar | mvar | sort | const | app | lam | forallE | letE | lit | mdata | proj`

- mvar and fvar must not appear in input.
- Declaration type and value must be closed.
- Binder name, binder info, `nonDep` and mdata have no logical effect.
- `proj S i e`: i is a 0-based index over the non-parameter fields.

## 3. Inference

| Form | Rule |
|---|---|
| fvar | context type |
| sort l | params declared; result `sort (succ l)` |
| const c ls | exists; `\|ls\| = \|lparams\|`; params declared; safe must not reference unsafe/partial; result `type[us := ls]` |
| app | whnf(infer f) = Π; defEq(infer a, A); result `B[a]` |
| lam | A is a sort; open; result Π |
| pi | `sort (imax l1 l2)` |
| let | T is a sort; defEq(infer v, T); result `infer(b[v])` |
| lit | `Nat` / `String` |
| mdata | transparent |
| proj | S has 1 ctor and 0 indices; walk fields, substituting `proj S j e`; i < numFields; if `S params : Prop`, the projected field type must be a Prop |

`inferOnly` (skip checks) is valid only on terms that are already checked.

Paper typing judgment `Γ ⊢ e ≡ e' : α`:

- Rules: t-bvar, t-symm, t-trans, t-sort, t-const, t-app, t-lam, t-all, t-conv, t-beta, t-eta, t-proof-irrel, t-extra.
- Unique typing and Π-inversion are **conjectures** (the thesis proof has an error).
- Weakening, substitution and isType are proved.

## 4. Definitional equality

[MATH] rules: syntactic, sort (level ≡), const (same name, same length, levels ≡), fvar id, app congruence, binder congruence, beta, zeta, delta, iota, quot, proj, eta, structure eta, unit-like eta, proof irrelevance.

Nat extension [IMPL]:

- `lit 0 ≡ Nat.zero` and `lit (n+1) ≡ Nat.succ (lit n)`.
- 15 binary operations [SRC-K]: `add sub mul div mod gcd beq ble land lor xor shiftLeft shiftRight pow log2`.
- pow has a guard [SRC-K: exponent ≤ 2^24].

String extension: `lit s ≡ String.mk [Char.ofNat …]`. Check the representation for the target version.

Lazy delta [IMPL]:

- Hints are ordered opaque < regular h < abbrev.
- Unfold the side with the larger height.
- For the same constant on both sides, try argument congruence first and cache failures.

Reference order [SRC-K]: quick check → `Bool.true` shortcut → whnfCore → proof irrelevance → lazy delta (with Nat operations) → const/fvar/proj → whnfCore → app congruence → eta → structure eta → string expansion → unit-like → false.

## 5. Declarations

- All kinds: fresh name, no duplicate level params, closed type, and the type is a sort.
- def, thm and opaque: `defEq(infer value, type)`.
- opaque adds no defeq.
- Theorem type must be a Prop in recent kernels [SRC-K].
- Unsafe and partial are excluded from proof checking. A safe declaration must not reference them.

## 6. Inductives

**Checked:**

- The type telescope ends in `Sort ℓ`.
- In a mutual block, params are defeq and every type has the same ℓ.
- Ctor params are defeq.
- Field sorts satisfy s ≤ ℓ unless ℓ is zero.
- Strict positivity.
- The ctor result is `I params idx`, with the params exactly the parameter fvars.

**Nested:** use an auxiliary mutual translation.

**Elimination [MATH]:** if ℓ may be zero, elimination is restricted to Prop when any of these holds:

- The block has more than 1 type.
- There is more than 1 ctor.
- One ctor has a non-Prop field that does not appear in the result indices.

**Generated** (never trust the export): recursor type, rules, K flag.

- K: Prop, not mutual, 1 ctor, 0 fields.
- K-iota must check the indices by defEq.

**Iota:**

- The major is at position `nparams+nmotives+nminors+nindices`.
- Expand a literal major.
- Struct-eta on the major only for non-Prop structures.

## 7. Quotients

- `Eq` and `Eq.refl` must exist with their exact shapes.
- Fixed types for `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`.
- Reduction:
  - `Quot.lift` (f = arg 3, q = arg 5) and `Quot.ind` (h = arg 3, q = arg 4).
  - Reduce when `q` whnf's to `Quot.mk _ _ a`.

## 8. Hazards

1. The loose-bvar range overflowed a 20-bit cache (a real bug). Compute it exactly.
2. Nat and String are trusted by name. Validate their shapes and equations before enabling the extensions.
3. Level-list length and undeclared params.
4. K-iota without the index defEq check is unsound.
5. Prop structures: no data projection, no struct-eta in iota.
6. Non-termination (Abel–Coquand). Use fuel, and report a timeout, never "not equal".
7. Deliberate incompleteness. Match the heuristics to keep performance.
8. Unproven metatheory (unique typing, nested inductives, struct eta).
9. inferOnly must only see checked input.
10. Literal edge cases (`lit 0`, huge majors, pow/shift DoS, Nat not declared).
11. Untrusted recursors and rules.
12. Cache keys when fvars are not unique.
