# O-LVL-1 and O-LVL-2: soundness and completeness of universe levels

Status: mechanised sorry-free in Lean 4 v4.36.0 (`meta/proofs/O_LVL_1.lean`, `meta/proofs/O_LVL_2.lean`, composed in `meta/proofs/O_END_TO_END.lean`, self-verified across CL, KC-Lisp, and `kc/ref/interp.c`); written proof 2026-12-13. Obligations O-LVL-1 and O-LVL-2 of `CORRECTNESS.md`.
Code: `kernel/level.kc` (`level-instantiate`, `zero-status`, `zero-relevant-params`, `imax-rhs-params`, `shift-offsets`, `nf-shift`, `insert-offset`, `merge-offsets`, `nf-max`, `normal-form`, `max-offset`, `covered?`, `nf<=`, `level-split`, `level<=`, `level-equiv`, plus helpers `not`, `int<=`, `int-max`, `length`, `member?`, `adjoin`, `lookup`) and `kernel/subst.kc` (`instantiate-levels`, `subst-levels`, `levels-instantiate`, `zip-pairs`).
Specification: `SPECIFICATION.md §3.1–§3.3` (semantics, L-ZERO, L-ZR, Steps 1–3) and `§4.2`.
Assumptions used: A-HOST (`CORRECTNESS.md §5`) and O-INT-1 (`doc/design/calculus.md §4`).

Note on aborts: claims on returned values hold for terminating non-aborting runs. `level<=` aborts with `(OutOfFuel)` when the split set exceeds `level-split-limit` (16), which gives verdict UNKNOWN [resource], never ACCEPTED.

---

## 1. Semantics of universe levels (`SPECIFICATION.md §3.2`)

A *valuation* is a function `V : Name → ℕ`. For a level `l`, its value `[l]V ∈ ℕ` is defined by:
- `[Zero]V = 0`
- `[Succ a]V = [a]V + 1`
- `[Max a b]V = max([a]V, [b]V)`
- `[IMax a b]V = 0` if `[b]V = 0`, else `max([a]V, [b]V)`
- `[Param p]V = V(p)`

We write `a ≤ b` iff `∀ V, [a]V ≤ [b]V`, and `a == b` iff `∀ V, [a]V = [b]V` (equivalently `a ≤ b ∧ b ≤ a`).

---

## 2. O-LVL-2: level instantiation (`level-instantiate`, `instantiate-levels`, `levels-instantiate`)

For a substitution list `subst` of `(MkPair name level)` pairs and a valuation `V`, define the induced valuation `V_subst`:
- `V_subst(p) = [v]V` if `(lookup p subst) = (Some v)`,
- `V_subst(p) = V(p)` if `(lookup p subst) = (None)`.

### Theorem 2.1 (`level-instantiate`, `kernel/level.kc:108-114`)
For every level `l`, substitution `subst`, and valuation `V`:
`[(level-instantiate l subst)]V = [l]V_subst`.

**Proof.** By structural induction on `l`.
- `(Zero)`: `[(Zero)]V = 0 = [(Zero)]V_subst`.
- `(Succ a)`: `[(Succ (level-instantiate a subst))]V = [(level-instantiate a subst)]V + 1 = [a]V_subst + 1 = [(Succ a)]V_subst` (by IH).
- `(Max a b)`: `max([(level-instantiate a subst)]V, [(level-instantiate b subst)]V) = max([a]V_subst, [b]V_subst) = [(Max a b)]V_subst` (by IH).
- `(IMax a b)`: by IH, `[(level-instantiate b subst)]V = [b]V_subst` and `[(level-instantiate a subst)]V = [a]V_subst`, so the `IMax` cases agree.
- `(Param n)`: if `(lookup n subst) = (Some v)`, LHS = `[v]V = V_subst(n) = [(Param n)]V_subst`; if `(None)`, LHS = `[(Param n)]V = V(n) = V_subst(n) = [(Param n)]V_subst`. ∎

### Corollary 2.2 (`levels-instantiate`, `instantiate-levels`, `subst-levels`, `zip-pairs`, `kernel/subst.kc:98-140`)
1. `(levels-instantiate ls subst)` applies `level-instantiate · subst` to each level in `ls` (induction on `ls`).
2. `(instantiate-levels e subst)` replaces every level `l` in every `(Sort l)` and every `(Const c ls)` of `e` by `(level-instantiate l subst)`, leaving all other structure unchanged.
   *Proof:* when `subst = (Nil)`, `(lookup n (Nil)) = (None)` for every `n`, so `(level-instantiate l (Nil)) = l` for all `l` (induction on `l`), hence returning `e` immediately equals `(subst-levels e (Nil))`. For non-empty `subst`, `subst-levels` traverses all 11 constructors of `Expr` (`expr.kc:13-24`): `Sort` and `Const` instantiate their levels, `App`/`Lam`/`Pi`/`Let`/`Proj` recurse on their expression subterms, and `BVar`/`FVar`/`NatLit`/`StrLit` contain no levels and are returned unchanged. By purity (`calculus.md §8`), `define-memo` does not alter the value.
3. For lists `us, ls` of equal length with `us` pairwise distinct (D-UPARAMS), `(zip-pairs us ls)` builds `[(MkPair u₁ l₁), …, (MkPair uₙ lₙ)]` with `(lookup uᵢ (zip-pairs us ls)) = (Some lᵢ)` and `(None)` for `p ∉ us`. ∎

---

## 3. O-LVL-1: decision procedure (`kernel/level.kc`)

### Lemma 3.1 (L-ZERO: `zero-status`, `kernel/level.kc:141-153`)
For every level `l`:
1. If `(zero-status l) = (StZero)`, then `∀ V, [l]V = 0`.
2. If `(zero-status l) = (StPos)`, then `∀ V, [l]V ≥ 1`.

**Proof.** By structural induction on `l`.
- `(Zero)`: returns `(StZero)`, and `[Zero]V = 0`.
- `(Succ a)`: returns `(StPos)`, and `[Succ a]V = [a]V + 1 ≥ 1`.
- `(Max a b)`:
  - `(zero-status a) = (StPos)`: returns `(StPos)`, and `max([a]V, [b]V) ≥ [a]V ≥ 1` (IH).
  - `(zero-status a) = (StZero)`: `[a]V = 0` (IH), so `max([a]V, [b]V) = [b]V`; returns `(zero-status b)`, which is sound by IH.
  - `(zero-status a) = (StUnknown)`: returns `(StPos)` only when `(zero-status b) = (StPos)` (then `max([a]V, [b]V) ≥ [b]V ≥ 1` by IH); otherwise returns `(StUnknown)` (vacuous).
- `(IMax a b)`: returns `(zero-status b)`. If `(StZero)`, `[b]V = 0` (IH), so `[IMax a b]V = 0`. If `(StPos)`, `[b]V ≥ 1` (IH), so `[IMax a b]V = max([a]V, [b]V) ≥ [b]V ≥ 1`.
- `(Param n)`: returns `(StUnknown)` (vacuous). ∎

### Lemma 3.2 (Monotonicity of `zero-status` under substitution)
For every level `l` and every substitution `subst`:
- if `(zero-status l) = (StZero)`, then `(zero-status (level-instantiate l subst)) = (StZero)`;
- if `(zero-status l) = (StPos)`, then `(zero-status (level-instantiate l subst)) = (StPos)`.

**Proof.** By structural induction on `l`. `(Zero)` stays `(Zero)`; `(Succ a)` stays `(Succ _)` (status `(StPos)`); `(Param n)` has status `(StUnknown)` (vacuous); `(IMax a b)` delegates to `b` by IH; `(Max a b)` has status `(StZero)` iff both `a, b` have `(StZero)` (both preserved by IH) and status `(StPos)` iff at least one of `a, b` has `(StPos)` (that side is preserved by IH). ∎

### Lemma 3.3 (L-ZR: `zero-relevant-params` and `imax-rhs-params`, `kernel/level.kc:161-185`)
For any level `l`, let `zr(l)` be the set of parameters returned by `(zero-relevant-params l (Nil))`. (By induction on `l`, `set(zero-relevant-params l acc) = set(acc) ∪ zr(l)` with no duplicates, since `adjoin` adds without duplication.)

1. Let `σ` be a substitution that maps every `p ∈ zr(l)` to `(Zero)` or `(Succ _)`. Then `(zero-status (level-instantiate l σ)) ∈ {(StZero), (StPos)}`.
2. Let `P = set(imax-rhs-params l (Nil))`. Then `P` contains `zr(r)` for the right argument `r` of every `(IMax _ r)` subterm of `l` (including nested ones), with no duplicates.
3. Let `p₁, …, pₖ` be pairwise distinct parameters containing `P`, and let `σᵢ` be either `[pᵢ ↦ (Zero)]` or `[pᵢ ↦ (Succ (Param pᵢ))]`. Writing `l' = l[σ₁]…[σₖ]`, every `(IMax _ r')` subterm of `l'` satisfies `(zero-status r') ∈ {(StZero), (StPos)}`.

**Proof.**
(1) By structural induction on `l`:
- `(Zero)` / `(Succ a)`: `(zero-status l[σ])` is `(StZero)` / `(StPos)`.
- `(Param n)`: `n ∈ zr(Param n)`, so `(Param n)[σ]` is `(Zero)` (`StZero`) or `(Succ _)` (`StPos`).
- `(IMax a b)`: `zr(IMax a b) = zr(b)`, so `(zero-status b[σ]) ∈ {(StZero), (StPos)}` by IH, which equals `(zero-status (IMax a b)[σ])`.
- `(Max a b)`: if `(zero-status (Max a b)) = (StPos)`, Lemma 3.2 gives `(zero-status (Max a b)[σ]) = (StPos)`. Otherwise `zr(Max a b) = zr(a) ∪ zr(b)`; by IH both `a[σ]` and `b[σ]` have status in `{(StZero), (StPos)}`, and every pair from `{(StZero), (StPos)}` produces `(StZero)` or `(StPos)` in the `Max` clause of `zero-status`.

(2) Immediate by structural induction on `l`: at `(IMax a b)`, `imax-rhs-params` adds `zero-relevant-params b` and recurses into both `b` and `a`; at `(Succ a)` and `(Max a b)` it recurses into all subterms.

(3) Because `p₁, …, pₖ` are pairwise distinct and each `σᵢ` introduces no other parameter and no `IMax` node, the sequential substitution `l[σ₁]…[σₖ]` equals the simultaneous substitution `l[σ]` where `σ(pᵢ) = σᵢ(pᵢ) ∈ {(Zero), (Succ (Param pᵢ))}` (for any `j > i`, `pⱼ ≠ pᵢ`, so `σⱼ` leaves `σᵢ(pᵢ)` unchanged). Every `(IMax _ r')` subterm of `l'` is therefore `r[σ]` for an `(IMax _ r)` subterm of `l`, with `zr(r) ⊆ P ⊆ {p₁, …, pₖ}`; hence `(zero-status r') ∈ {(StZero), (StPos)}` by (1). ∎

### Lemma 3.4 (Normal forms: `normal-form`, `kernel/level.kc:187-255`)
Call `nf = (MkNF c os)` *well-formed* (`NF-OK`) if `c ≥ 0` and `os` is a list of `(MkPair p m)` with pairwise distinct parameter names `p` and integers `m ≥ 0`. Define its denotation under `V`:
`[MkNF c os]V = max({c} ∪ {V(p) + m | (MkPair p m) ∈ os})`.

1. **Helpers:**
   - `nf-shift nf k` (for `k ≥ 0`): preserves `NF-OK`, and `[nf-shift nf k]V = [nf]V + k` (since `max(S) + k = max({x + k | x ∈ S})`).
   - `insert-offset p k os` (for `k ≥ 0`, `os` distinct): preserves distinctness and `≥ 0`, and `[MkNF c (insert-offset p k os)]V = max([MkNF c os]V, V(p) + k)` (using `max(V(p) + m, V(p) + k) = V(p) + max(m, k)`).
   - `nf-max a b`: by induction over `merge-offsets`, preserves `NF-OK` and `[nf-max a b]V = max([a]V, [b]V)`.
2. **`normal-form l`:** If every `(IMax _ r)` subterm of `l` has `(zero-status r) ∈ {(StZero), (StPos)}`, then `nf = (normal-form l)` does not abort, satisfies `NF-OK`, and satisfies `∀ V, [nf]V = [l]V`.

**Proof of (2).** By structural induction on `l`:
- `(Zero)`: `(MkNF 0 (Nil))`, `NF-OK`, denotation `0 = [Zero]V`.
- `(Succ a)`: `nf-shift (normal-form a) 1`, `NF-OK`, denotation `[a]V + 1 = [Succ a]V` (IH + part 1).
- `(Max a b)`: `nf-max (normal-form a) (normal-form b)`, `NF-OK`, denotation `max([a]V, [b]V) = [Max a b]V` (IH + part 1).
- `(IMax a b)`: by precondition, `(zero-status b)` is `(StZero)` or `(StPos)` (never `(StUnknown)`).
  - `(StZero)`: Lemma 3.1 gives `∀ V, [b]V = 0`, so `[IMax a b]V = 0 = [(MkNF 0 (Nil))]V`.
  - `(StPos)`: Lemma 3.1 gives `∀ V, [b]V ≥ 1`, so `[IMax a b]V = max([a]V, [b]V) = [nf-max (normal-form a) (normal-form b)]V` (IH + part 1).
- `(Param n)`: `(MkNF 0 (list (MkPair n 0)))`, `NF-OK`, denotation `max(0, V(n) + 0) = V(n) = [Param n]V` (since `V(n) ≥ 0`). ∎

### Lemma 3.5 (`nf<=`, `kernel/level.kc:257-288`)
For `NF-OK` normal forms `a = (MkNF c os)` and `b = (MkNF d qs)`:
`(nf<= a b) = (True)` iff `∀ V, [a]V ≤ [b]V`.

**Proof.** By induction on lists, `(max-offset qs d) = max({d} ∪ {m | (_, m) ∈ qs})`, and `(covered? os qs) = (True)` iff for every `(p, k) ∈ os` there is `(p, m) ∈ qs` with `k ≤ m` (since `qs` has at most one entry per parameter, `lookup p qs` finds the unique entry for `p`).
- **(⇒) Soundness:** Assume `c ≤ max-offset qs d` and `(covered? os qs) = (True)`. Let `V` be any valuation.
  - Either `c ≤ d ≤ [b]V`, or `c ≤ m` for some `(q, m) ∈ qs`, whence `c ≤ m ≤ V(q) + m ≤ [b]V` (as `V(q) ≥ 0`).
  - For every `(p, k) ∈ os`, there is `(p, m) ∈ qs` with `k ≤ m`, so `V(p) + k ≤ V(p) + m ≤ [b]V`.
  - Hence `[a]V = max({c} ∪ {V(p) + k}) ≤ [b]V`.
- **(⇐) Completeness:** Assume `∀ V, [a]V ≤ [b]V`.
  - Taking `V₀(p) = 0` for all `p` gives `[b]V₀ = max-offset qs d` and `c ≤ [a]V₀ ≤ [b]V₀`, so `c ≤ max-offset qs d`.
  - Suppose `(covered? os qs) = (False)`. Then some `(p, k) ∈ os` has either `p ∉ dom(qs)` or `(p, m) ∈ qs` with `m < k`. Set `M = 1 + max-offset qs d` and define `V₁(p) = M`, `V₁(q) = 0` for `q ≠ p`. Then:
    - `d < M ≤ M + k`;
    - for every `(q, m') ∈ qs` with `q ≠ p`, `V₁(q) + m' = m' < M ≤ M + k`;
    - if `(p, m) ∈ qs`, then `m < k`, so `V₁(p) + m = M + m < M + k`.
    Thus `[b]V₁ < M + k = V₁(p) + k ≤ [a]V₁`, contradicting `[a]V₁ ≤ [b]V₁`. ∎

### Theorem 3.6 (`level-split`, `level<=`, `level-equiv`, `kernel/level.kc:301-334`)
1. Let `ps` be a list of pairwise distinct parameters containing every `zr(r)` for every `(IMax _ r)` subterm of `a` or `b`. Then `(level-split ps a b) = (True)` iff `a ≤ b`.
2. When `(level<= a b)` returns a `Bool` (does not abort with `(OutOfFuel)`), `(level<= a b) = (True)` iff `a ≤ b`.
3. When `(level-equiv a b)` returns a `Bool`, `(level-equiv a b) = (True)` iff `a == b`.

**Proof.**
(1) By induction on `ps`.
- **`ps = (Nil)`:** every `(IMax _ r)` subterm of `a` or `b` has `zr(r) = ∅`, so by Lemma 3.3(1) (with the empty substitution) `(zero-status r) ∈ {(StZero), (StPos)}`. By Lemmas 3.4 and 3.5, `(nf<= (normal-form a) (normal-form b)) = (True)` iff `∀ V, [a]V ≤ [b]V`.
- **`ps = (Cons p rest)`:** let `σ₀ = [(MkPair p (Zero))]`, `σ₁ = [(MkPair p (Succ (Param p)))]`, `aᵢ = (level-instantiate a σᵢ)`, `bᵢ = (level-instantiate b σᵢ)`.
  - Every `IMax` right argument in `aᵢ, bᵢ` has its remaining `zero-relevant` parameters contained in `rest` (since `p` is replaced by `(Zero)` or `(Succ (Param p))`, which has status `(StZero)`/`(StPos)` and contributes no zero-relevant parameter; by Lemma 3.3(3)).
  - By IH, the two recursive calls decide `a₀ ≤ b₀` and `a₁ ≤ b₁`.
  - We show `a ≤ b ⇔ (a₀ ≤ b₀ ∧ a₁ ≤ b₁)`:
    - **(⇒):** For any `V`, Theorem 2.1 gives `[a₀]V = [a]V_{σ₀} ≤ [b]V_{σ₀} = [b₀]V` and `[a₁]V = [a]V_{σ₁} ≤ [b]V_{σ₁} = [b₁]V`.
    - **(⇐):** Take any `V`. If `V(p) = 0`, then `V = V_{σ₀}`, so `[a]V = [a₀]V ≤ [b₀]V = [b]V`. If `V(p) ≥ 1`, define `V'(p) = V(p) - 1` and `V'(q) = V(q)` for `q ≠ p`; then `V = V'_{σ₁}`, so `[a]V = [a₁]V' ≤ [b₁]V' = [b]V`.

(2) `ps = (imax-rhs-params b (imax-rhs-params a (Nil)))` has pairwise distinct parameters containing `zr(r)` for every `(IMax _ r)` in `a` or `b` (Lemma 3.3(2)). If `|ps| ≤ 16`, `level<=` returns `(level-split ps a b)`, which decides `a ≤ b` by (1).

(3) `(equal a b)` implies `∀ V, [a]V = [b]V`; otherwise `(and (level<= a b) (level<= b a))` decides `a ≤ b ∧ b ≤ a`, i.e., `a == b`, by (2). ∎

---

## 4. Obligation status

Every function listed under `O-LVL-1` and `O-LVL-2` in `CORRECTNESS.md` (`kernel/level.kc`: `level<=`, `level-equiv`, `level-split`, `nf<=`, `normal-form`, `zero-status`, `zero-relevant-params`, `imax-rhs-params`, `level-instantiate`; `kernel/subst.kc`: `instantiate-levels`, `subst-levels`, `levels-instantiate`, `zip-pairs`) has been proved against its CONTRACT header and `SPECIFICATION.md §3.2–§3.3` under A-HOST and O-INT-1. No contract gap or discrepancy was found.
