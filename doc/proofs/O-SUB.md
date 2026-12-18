# O-SUB-1, O-SUB-2, and O-SUB-3: soundness of locally nameless substitution

Status: mechanised sorry-free in Lean 4 v4.36.0 (`meta/proofs/O_SUB_3.lean`, `meta/proofs/O_SUB_1_2.lean`, composed in `meta/proofs/O_END_TO_END.lean`, self-verified across CL, KC-Lisp, and `kc/ref/interp.c`); written proof 2026-12-13. Obligations O-SUB-1, O-SUB-2, and O-SUB-3 of `CORRECTNESS.md`.
Code: `kernel/subst.kc` (`instantiate`, `instantiate-at`, `instantiate-at-node`, `open-body`, `abstract`, `abstract-at`) and `kernel/expr.kc` (`bvars-below?`, `fvar-bound`).
Specification: `SPECIFICATION.md §2.4` and `kernel/encoding.md §3` (ENC-2, ENC-3).
Assumptions used: A-HOST (`CORRECTNESS.md §5`) and O-INT-1 (`doc/design/calculus.md §4`, including §8 purity of `define-memo`).

Note on aborts: claims hold for terminating non-aborting runs. `OutOfFuel` never produces a value and never produces ACCEPTED.

---

## 1. Local closure (`bvars-below?`, `kernel/expr.kc:76-85`)

For an expression `e` (`Expr` in `kernel/expr.kc:13-24`) and an integer `off ≥ 0`, define the predicate **LC(`e`, `off`)** (*every loose bound variable of `e` has index `< off`*) inductively:
- `LC(BVar i, off)` iff `i < off`.
- `LC(App f a, off)` iff `LC(f, off) ∧ LC(a, off)`.
- `LC(Lam d b, off)` and `LC(Pi d b, off)` iff `LC(d, off) ∧ LC(b, off + 1)`.
- `LC(Let t v b, off)` iff `LC(t, off) ∧ LC(v, off) ∧ LC(b, off + 1)`.
- `LC(Proj s i x, off)` iff `LC(x, off)`.
- `LC(e, off)` holds for `FVar`, `Sort`, `Const`, `NatLit`, `StrLit`.

### Lemma 1.1 (`bvars-below?` and monotonicity)
1. For every expression `e` and integer `off ≥ 0`, `(bvars-below? e off) = (True)` iff `LC(e, off)`.
2. If `LC(e, off)` and `off ≤ off'`, then `LC(e, off')`.

**Proof.** Both follow immediately by structural induction on `e` (generalised over `off`), checking all 11 constructors of `Expr`. By purity (`calculus.md §8`), `define-memo` does not change the value of `bvars-below?`. ∎

In particular:
- `LC(e, 0)` (i.e., `(bvars-below? e 0) = (True)`) is ENC-2: `e` has no loose bound variable.
- `LC(body, 1)` means `body` is a valid binder body (at most `(BVar 0)` is loose at top level).

---

## 2. O-SUB-3: closed-subterm skip (`instantiate-at`, `kernel/subst.kc:36-56`)

Define the plain structural substitution `inst_plain(e, v, off)` without the `bvars-below?` test:
- `inst_plain(BVar i, v, off)` = `v` if `i = off`, `(BVar (i - 1))` if `i > off`, `(BVar i)` if `i < off`.
- `inst_plain(App f a, v, off)` = `(App inst_plain(f, v, off) inst_plain(a, v, off))`.
- `inst_plain(Lam d b, v, off)` = `(Lam inst_plain(d, v, off) inst_plain(b, v, off + 1))`.
- `inst_plain(Pi d b, v, off)` = `(Pi inst_plain(d, v, off) inst_plain(b, v, off + 1))`.
- `inst_plain(Let t x b, v, off)` = `(Let inst_plain(t, v, off) inst_plain(x, v, off) inst_plain(b, v, off + 1))`.
- `inst_plain(Proj s i x, v, off)` = `(Proj s i inst_plain(x, v, off))`.
- `inst_plain(e, v, off)` = `e` for `FVar`, `Sort`, `Const`, `NatLit`, `StrLit`.

### Theorem 2.1 (O-SUB-3)
1. For every `e, v` and `off ≥ 0`: if `LC(e, off)`, then `inst_plain(e, v, off) = e`.
2. For every `e, v` and `off ≥ 0`: `(instantiate-at e v off) = inst_plain(e, v, off)`.

**Proof.**
(1) By structural induction on `e` (generalised over `off`).
- `e = (BVar i)`: `LC(BVar i, off)` gives `i < off`, so `i ≠ off` and `¬(off < i)`, hence `inst_plain(BVar i, v, off) = (BVar i)`.
- `e = (App f a)`, `(Lam d b)`, `(Pi d b)`, `(Let t x b)`, `(Proj s i x)`: `LC(e, off)` yields `LC` on each subterm at the exact offset (`off` or `off + 1`) passed to the recursive calls, so IH gives `inst_plain(sub, v, off') = sub`, rebuilding `e`.
- Other constructors: `inst_plain(e, v, off) = e`.

(2) By structural induction on `e` (generalised over `off`). In `instantiate-at`:
- If `(bvars-below? e off) = (True)`, then `LC(e, off)` (Lemma 1.1), so `instantiate-at` returns `e = inst_plain(e, v, off)` by (1).
- If `(bvars-below? e off) = (False)`, `instantiate-at` calls `instantiate-at-node`, whose recursive calls equal `inst_plain` by IH; hence the result equals `inst_plain(e, v, off)`. By purity (`calculus.md §8`), `define-memo` does not alter the value. ∎

---

## 3. O-SUB-1: capture-avoiding substitution (`instantiate`, `open-body`)

### Lemma 3.1 (Preservation of local closure)
For every `e, v` and `off ≥ 0`, if `LC(e, off + 1)` and `LC(v, 0)`, then `LC((instantiate-at e v off), off)`.

**Proof.** By Theorem 2.1(2) we work on `inst_plain`, by structural induction on `e` (generalised over `off`).
- `e = (BVar i)`: `LC(BVar i, off + 1)` gives `i ≤ off`.
  - If `i = off`: result is `v`; since `LC(v, 0)` and `0 ≤ off`, Lemma 1.1(2) gives `LC(v, off)`.
  - If `i < off`: result is `(BVar i)`, which satisfies `LC(BVar i, off)`.
- `App`, `Lam`, `Pi`, `Let`, `Proj`: immediate from IH, since `off` increments by 1 under each binder, matching the `LC` clauses.
- Other constructors: unchanged, trivially `LC`. ∎

In particular, for `off = 0`, if `LC(body, 1)` and `LC(v, 0)` (ENC-2), then `LC((instantiate body v), 0)` (and `LC((open-body body k), 0)` since `LC(FVar k, 0)`).

### Theorem 3.2 (O-SUB-1: capture-avoiding decoding)
Fix a local context `Γ` assigning distinct mathematical variables `x₀, …, x_{d-1}` to `(FVar 0), …, (FVar (d-1))`. For a tuple of fresh bound variable names `ρ = (y₀, …, y_{m-1})` (pairwise distinct and disjoint from `x₀, …, x_{d-1}`) and an expression `e` with `LC(e, m)`, define the mathematical decoding `⟦e⟧_ρ` (`kernel/encoding.md §3`):
- `⟦BVar i⟧_ρ = yᵢ` (for `i < m`),
- `⟦FVar k⟧_ρ = xₖ`,
- `⟦Lam d b⟧_ρ = λ z : ⟦d⟧_ρ. ⟦b⟧_{(z, ρ)}` (with `z` fresh for `d, b, Γ, ρ`),
- `⟦Pi d b⟧_ρ = Π z : ⟦d⟧_ρ. ⟦b⟧_{(z, ρ)}`,
- `⟦Let t x b⟧_ρ = let z : ⟦t⟧_ρ := ⟦x⟧_ρ; ⟦b⟧_{(z, ρ)}`,
- all other constructors commute with `⟦·⟧_ρ`.

Note that if `LC(v, 0)`, then `⟦v⟧_ρ` is independent of `ρ` (write `⟦v⟧`) and contains none of the bound variables in `ρ`.

**Claim.** Let `LC(v, 0)`, `0 ≤ off < m`, `ρ = (y₀, …, y_{off-1}, y, y_{off+1}, …, y_{m-1})`, and `ρ' = (y₀, …, y_{off-1}, y_{off+1}, …, y_{m-1})` (length `m - 1`, omitting `y` at position `off`). For every `e` with `LC(e, m)`:
`⟦(instantiate-at e v off)⟧_{ρ'} = (⟦e⟧_ρ)[⟦v⟧ / y]`.

**Proof.** By Theorem 2.1(2) we work on `inst_plain`, by structural induction on `e` (generalised over `off, ρ, ρ'`).
- `e = (BVar i)` (`i < m`):
  - `i = off`: LHS = `⟦v⟧_{ρ'} = ⟦v⟧`; RHS = `y[⟦v⟧ / y] = ⟦v⟧`.
  - `i > off`: LHS = `⟦BVar (i - 1)⟧_{ρ'} = ρ'_{i-1} = yᵢ`; RHS = `yᵢ[⟦v⟧ / y] = yᵢ` (as `yᵢ ≠ y`).
  - `i < off`: LHS = `⟦BVar i⟧_{ρ'} = ρ'_i = yᵢ`; RHS = `yᵢ[⟦v⟧ / y] = yᵢ` (as `yᵢ ≠ y`).
- `e = (FVar k)`: LHS = `xₖ`; RHS = `xₖ[⟦v⟧ / y] = xₖ` (as `y` is disjoint from `Γ`).
- `e = (Lam d b)`: pick `z` fresh for `d, b, v, Γ, ρ`. In `(z, ρ)` the variable `y` sits at index `off + 1`, and dropping index `off + 1` yields `(z, ρ')`. By IH on `d` (at `off`) and `b` (at `off + 1`):
  `⟦Lam (inst d v off) (inst b v (off+1))⟧_{ρ'} = λ z : (⟦d⟧_ρ)[⟦v⟧/y]. (⟦b⟧_{(z, ρ)})[⟦v⟧/y] = (λ z : ⟦d⟧_ρ. ⟦b⟧_{(z, ρ)})[⟦v⟧/y]`,
  because `z` is fresh for `⟦v⟧` (no capture).
- `Pi`, `Let`: identical to `Lam`.
- `App`, `Proj`: immediate from IH.
- `Sort`, `Const`, `NatLit`, `StrLit`: contain no term variables; both sides equal `⟦e⟧`.

Setting `off = 0`, `m = 1`, `ρ = (y)`, `ρ' = ()`: for `LC(body, 1)` and `LC(v, 0)`,
`⟦(instantiate body v)⟧ = (⟦body⟧_{(y)})[⟦v⟧ / y]`,
and for `open-body body k = (instantiate body (FVar k))`,
`⟦(open-body body k)⟧ = (⟦body⟧_{(y)})[xₖ / y]`. ∎

---

## 4. O-SUB-2: abstraction is inverse to opening (`abstract`, `abstract-at`, `kernel/subst.kc:66-90`)

### Theorem 4.1 (Left inverse: `open-body (abstract e k) k = e`)
For every expression `e`, integer `k ≥ 0`, and `off ≥ 0`: if `LC(e, off)`, then:
1. `LC((abstract-at e k off), off + 1)`;
2. `(FVar k)` does not occur in `(abstract-at e k off)`;
3. `(instantiate-at (abstract-at e k off) (FVar k) off) = e`.

In particular (`off = 0`), for every `e` with `LC(e, 0)` (ENC-2):
`LC((abstract e k), 1)`, `(FVar k)` does not occur in `(abstract e k)`, and `(open-body (abstract e k) k) = e`.

**Proof.** By structural induction on `e` (generalised over `off`), using Theorem 2.1(2) for `instantiate-at`.
- `e = (FVar j)`:
  - `j = k`: `abstract-at` returns `(BVar off)`. Then `LC(BVar off, off + 1)` holds (`off < off + 1`), `(FVar k)` does not occur in it, and `inst_plain(BVar off, FVar k, off) = (FVar k) = e`.
  - `j ≠ k`: `abstract-at` returns `(FVar j)`. `LC` holds, `(FVar k)` does not occur in it, and `inst_plain(FVar j, FVar k, off) = (FVar j) = e`.
- `e = (BVar i)`: `LC(BVar i, off)` gives `i < off`. `abstract-at` returns `(BVar i)`. Since `i < off < off + 1`, `LC(BVar i, off + 1)` holds, `(FVar k)` does not occur in it, and `inst_plain(BVar i, FVar k, off) = (BVar i) = e`.
- `App`, `Lam`, `Pi`, `Let`, `Proj`: `abstract-at` and `inst_plain` both recurse with `off` (and `off + 1` under binders); all three claims follow directly from IH.
- `Sort`, `Const`, `NatLit`, `StrLit`: unchanged by both functions; all three claims hold trivially. ∎

### Theorem 4.2 (Right inverse: `abstract (open-body body k) k = body`)
For every expression `e`, integer `k ≥ 0`, and `off ≥ 0`: if `LC(e, off + 1)` and `(FVar k)` does not occur in `e`, then:
`(abstract-at (instantiate-at e (FVar k) off) k off) = e`.

In particular (`off = 0`), for every `body` with `LC(body, 1)` in which `(FVar k)` does not occur (e.g., `k ≥ (fvar-bound body)`):
`(abstract (open-body body k) k) = body`.

**Proof.** By structural induction on `e` (generalised over `off`), using Theorem 2.1(2).
- `e = (BVar i)`: `LC(BVar i, off + 1)` gives `i ≤ off`.
  - `i = off`: `inst_plain` returns `(FVar k)`, and `abstract-at (FVar k) k off = (BVar off) = e`.
  - `i < off`: `inst_plain` returns `(BVar i)`, and `abstract-at (BVar i) k off = (BVar i) = e`.
- `e = (FVar j)`: since `(FVar k)` does not occur in `e`, `j ≠ k`. Both `inst_plain` and `abstract-at` return `(FVar j) = e`.
- `App`, `Lam`, `Pi`, `Let`, `Proj`: freshness of `(FVar k)` holds for every subterm; immediate by IH.
- `Sort`, `Const`, `NatLit`, `StrLit`: unchanged by both functions. ∎

---

## 5. Obligation status

Every function listed under `O-SUB-1`, `O-SUB-2`, and `O-SUB-3` in `CORRECTNESS.md` (`kernel/subst.kc`: `instantiate`, `instantiate-at`, `instantiate-at-node`, `open-body`, `abstract`, `abstract-at`; `kernel/expr.kc`: `bvars-below?`) has been proved against its CONTRACT header and `SPECIFICATION.md §2.4` under A-HOST and O-INT-1. No contract gap or discrepancy was found.
