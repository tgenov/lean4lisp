# O-ENV-1: soundness of the name order and the AVL environment tree

Status: mechanised sorry-free in Lean 4 v4.36.0 (`meta/proofs/O_ENV_1.lean`, composed in `meta/proofs/O_END_TO_END.lean`, self-verified across CL, KC-Lisp, and `kc/ref/interp.c`); written proof 2026-12-13. Obligation O-ENV-1 of `CORRECTNESS.md`.
Code: `kernel/name.kc` (`int-compare`, `codepoints-compare`, `name-rank`, `name-compare`) and `kernel/env.kc` (`empty-env`, `env-mode`, `env-with-mode`, `env-insert`, `env-lookup`, `tree-height`, `make-node`, `rotate-right`, `rotate-left`, `balance-factor`, `rebalance`, `tree-insert`, `tree-lookup`), plus `int-max` in `kernel/level.kc`.
Invariants: ENC-1, ENC-5, ENC-7 (`kernel/encoding.md`), ENV-2 (`SOUNDNESS.md`).
Assumptions used: A-HOST (`CORRECTNESS.md §5`, mathematical integers `<`, `=`, `+`, `-`) and O-INT-1 (KC semantics of `doc/design/calculus.md §4`).

Note on aborts: by `CORRECTNESS.md §1`, every claim below is for terminating non-aborting evaluations; fuel exhaustion (`OutOfFuel`) never produces a value and never produces ACCEPTED.

---

## 1. Total order on names and extension IDs (`kernel/name.kc`)

Let **D** be the set of KC values that are either:
- a name of shape ENC-1: `(Anon)`, `(Str p cs)` with `p ∈ Name` and `cs` a finite list of integers, or `(Num p k)` with `p ∈ Name` and `k` an integer `k ≥ 0`; or
- an extension ID `(Ext op)` with `op ∈ Name`.

A relation `cmp : D × D → {(LT), (EQ), (GT)}` is a *strict total order with equality* if for all `a, b, c ∈ D`:
1. **Totality:** `cmp(a, b) ∈ {(LT), (EQ), (GT)}`.
2. **Identity:** `cmp(a, b) = (EQ)` iff `equal a b`.
3. **Antisymmetry (duality):** `cmp(a, b) = (LT)` iff `cmp(b, a) = (GT)`.
4. **Transitivity:** if `cmp(a, b) = (LT)` and `cmp(b, c) = (LT)`, then `cmp(a, c) = (LT)`.

We write `a < b` for `cmp(a, b) = (LT)`. By (2)–(4), `<` is irreflexive, asymmetric, transitive, and trichotomous (for any `a, b`, exactly one of `a < b`, `equal a b`, `b < a` holds).

### Lemma 1.1 (`int-compare`)
For all integers `a, b`, `(int-compare a b)` returns `(LT)` if `a < b`, `(EQ)` if `a = b`, and `(GT)` if `a > b`. It is a strict total order with equality on integers.

**Proof.** Direct from the three branches of `int-compare` (`(< a b)`, `(= a b)`, `else`) and trichotomy of mathematical integers (A-HOST). ∎

### Lemma 1.2 (`codepoints-compare`)
For all finite integer lists `xs, ys`, `(codepoints-compare xs ys)` is a strict total order with equality on finite integer lists (lexicographic order).

**Proof.** By structural induction on `xs`.
- **Totality:** if `xs = (Nil)`, `(EQ)` when `ys = (Nil)` and `(LT)` otherwise; if `xs = (Cons x rest)`, `(GT)` when `ys = (Nil)`, and when `ys = (Cons y more)` either `int-compare x y` is `(LT)`/`(GT)` or it is `(EQ)` and the recursive call on `(rest, more)` returns an `Ordering` by IH.
- **Identity:** `codepoints-compare xs ys = (EQ)` iff either both are `(Nil)` or `xs = (Cons x rest)`, `ys = (Cons y more)`, `x = y` (Lemma 1.1), and `codepoints-compare rest more = (EQ)` (by IH, `equal rest more`), which is structural `equal xs ys`.
- **Duality:** swapping `xs` and `ys`: `(Nil)/(Nil)` gives `(EQ)`; `(Nil)/(Cons …)` gives `(LT)` vs `(GT)`; `(Cons x rest)/(Cons y more)` flips `int-compare x y` by Lemma 1.1, and if `x = y` flips the recursive result by IH.
- **Transitivity:** assume `xs < ys` and `ys < zs`. Since `xs < ys`, `ys` cannot be `(Nil)`, so `ys = (Cons y more)` and since `ys < zs`, `zs = (Cons z tail)`.
  - If `xs = (Nil)`, then `xs < zs` immediately since `zs = (Cons z tail)`.
  - If `xs = (Cons x rest)`, compare `x, y, z`:
    - `x < y` and `y ≤ z` ⇒ `x < z` (Lemma 1.1) ⇒ `xs < zs`.
    - `x = y` and `y < z` ⇒ `x < z` ⇒ `xs < zs`.
    - `x = y` and `y = z`: then `rest < more` and `more < tail`, so `rest < tail` by IH, hence `xs < zs`. ∎

### Theorem 1.3 (`name-compare`)
On **D**, `(name-compare a b)` is a strict total order with equality.

**Proof.** Define the structural size `|·|` on **D**: `|(Anon)| = 1`, `|(Str p cs)| = 1 + |p|`, `|(Num p k)| = 1 + |p|`, `|(Ext op)| = 1 + |op|`. Note `name-rank` maps `(Anon) ↦ 0`, `(Str _ _) ↦ 1`, `(Num _ _) ↦ 2`, `(Ext _) ↦ 3`, so two elements of **D** have the same `name-rank` iff they have the same top-level constructor.

By induction on `|a|`:
- **Totality:** every constructor of **D** is matched in `name-compare`; unequal constructors delegate to `int-compare (name-rank a) (name-rank b)` (Lemma 1.1); equal constructors delegate to `(EQ)` (`Anon`), `codepoints-compare` + IH (`Str`), `int-compare` + IH (`Num`), or IH (`Ext`).
- **Identity:**
  - If `name-rank a ≠ name-rank b`, `int-compare` returns `(LT)` or `(GT)` (never `(EQ)`), and different constructors are not `equal`.
  - If `name-rank a = name-rank b`:
    - Rank 0: both `(Anon)`, returns `int-compare 0 0 = (EQ)` and `equal (Anon) (Anon)`.
    - Rank 1: `(Str p cs)` vs `(Str q ds)`: returns `(EQ)` iff `codepoints-compare cs ds = (EQ)` (Lemma 1.2: `equal cs ds`) and `name-compare p q = (EQ)` (IH: `equal p q`), iff `equal (Str p cs) (Str q ds)`.
    - Rank 2: `(Num p k)` vs `(Num q m)`: returns `(EQ)` iff `int-compare k m = (EQ)` (Lemma 1.1: `k = m`) and `name-compare p q = (EQ)` (IH: `equal p q`), iff `equal (Num p k) (Num q m)`.
    - Rank 3: `(Ext op)` vs `(Ext oq)`: returns `(EQ)` iff `name-compare op oq = (EQ)` (IH: `equal op oq`), iff `equal (Ext op) (Ext oq)`.
- **Duality:** if `name-rank a ≠ name-rank b`, `int-compare (name-rank a) (name-rank b)` is dual to `int-compare (name-rank b) (name-rank a)` (Lemma 1.1). If equal ranks, duality follows from Lemma 1.2 (Rank 1), Lemma 1.1 (Rank 2), and IH (Ranks 1, 2, 3).
- **Transitivity:** assume `a < b` and `b < c`. Then `name-rank a ≤ name-rank b ≤ name-rank c`.
  - If either rank inequality is strict, `name-rank a < name-rank c`, so `name-compare a c = int-compare (name-rank a) (name-rank c) = (LT)`.
  - If `name-rank a = name-rank b = name-rank c`:
    - Rank 0: impossible (`(Anon) < (Anon)` is false).
    - Rank 1: `(Str p cs) < (Str q ds) < (Str r es)`. Either `cs < ds ≤ es`, or `cs = ds < es` (so `cs < es` by Lemma 1.2), or `cs = ds = es` and `p < q < r` (so `p < r` by IH). In all cases `a < c`.
    - Rank 2: same lexicographic argument using Lemma 1.1 on the integers and IH on the prefixes.
    - Rank 3: `(Ext op) < (Ext oq) < (Ext or)` reduces directly to `op < oq < or`, so `op < or` by IH. ∎

**Remark (export reader keys).** `kernel/export.kc` uses `tree-insert` and `tree-lookup` with keys `(Num (Anon) i)` for natural numbers `i ≥ 0`. Every such key is a valid ENC-1 name in **D**, so Theorem 1.3 and Section 2 apply directly to the reader's index tables.

---

## 2. AVL tree invariant and operations (`kernel/env.kc`)

For a `Tree` value `t`, define its key set `K(t) ⊆ D`, its actual height `H(t) ∈ ℕ`, and its entry relation `E(t) ⊆ D × Val` by structural recursion:
- `K(Leaf) = ∅`, `H(Leaf) = 0`, `E(Leaf) = ∅`.
- `K(Node h l k v r) = K(l) ∪ {k} ∪ K(r)`, `H(Node h l k v r) = 1 + max(H(l), H(r))`, `E(Node h l k v r) = E(l) ∪ {(k, v)} ∪ E(r)`.

Write `S < k` for `∀ x ∈ S, x < k` and `k < S` for `∀ y ∈ S, k < y` (where `<` is `name-compare = (LT)`).

Define the predicate **BST(t)** (search order):
- `BST(Leaf)` holds.
- `BST(Node h l k v r)` holds iff `BST(l)`, `BST(r)`, `K(l) < k`, and `k < K(r)`.

Define the predicate **HOK(t)** (stored heights accurate):
- `HOK(Leaf)` holds.
- `HOK(Node h l k v r)` holds iff `HOK(l)`, `HOK(r)`, and `h = H(Node h l k v r) = 1 + max(H(l), H(r))`.

Define the predicate **AVL(t)** (ENC-5):
- `AVL(Leaf)` holds.
- `AVL(Node h l k v r)` holds iff `BST(Node h l k v r)`, `HOK(Node h l k v r)`, `AVL(l)`, `AVL(r)`, and `|H(l) - H(r)| ≤ 1`.

**Consequence of BST.** If `BST(t)`, then at every node `(Node h l k v r)` the sets `K(l)`, `{k}`, `K(r)` are pairwise disjoint (by irreflexivity and transitivity of `<`, Theorem 1.3). Therefore `E(t)` is a finite partial function `M(t) : D ⇀ Val` with domain `K(t)`.

### Lemma 2.1 (`int-max`, `tree-height`, `make-node`, `balance-factor`)
1. `(int-max a b) = max(a, b)` for all integers `a, b` (`kernel/level.kc:61`).
2. If `HOK(t)`, then `(tree-height t) = H(t)`.
3. If `HOK(l)` and `HOK(r)`, then `t = (make-node l k v r)` satisfies `HOK(t)`, `H(t) = 1 + max(H(l), H(r))`, `K(t) = K(l) ∪ {k} ∪ K(r)`, and `E(t) = E(l) ∪ {(k, v)} ∪ E(r)`. If moreover `BST(l)`, `BST(r)`, `K(l) < k`, and `k < K(r)`, then `BST(t)`.
4. If `HOK(t)`, then `(balance-factor t) = 0` for `t = (Leaf)` and `H(l) - H(r)` for `t = (Node h l k v r)`.

**Proof.** Immediate from the definitions of the four functions. ∎

### Lemma 2.2 (`rotate-right` and `rotate-left`)
1. Let `t = (Node _ (Node _ a x vx b) y vy c)` with `BST(t)` and `HOK(a), HOK(b), HOK(c)`. Then `t' = (rotate-right t) = (Node _ a x vx (Node _ b y vy c))` satisfies `BST(t')`, `HOK(t')`, `K(t') = K(t)`, and `M(t') = M(t)`.
2. Let `t = (Node _ a x vx (Node _ b y vy c))` with `BST(t)` and `HOK(a), HOK(b), HOK(c)`. Then `t' = (rotate-left t) = (Node _ (Node _ a x vx b) y vy c)` satisfies `BST(t')`, `HOK(t')`, `K(t') = K(t)`, and `M(t') = M(t)`.

**Proof.**
For (1): `BST(t)` gives `BST(a)`, `BST(b)`, `BST(c)`, `K(a) < x < K(b)`, and `K(a) ∪ {x} ∪ K(b) < y < K(c)`. Hence `K(b) < y < K(c)`, so `r' = (make-node b y vy c)` satisfies `BST(r')` and `HOK(r')` (Lemma 2.1). Next, `K(r') = K(b) ∪ {y} ∪ K(c)`; we have `x < K(b)`, `x < y`, and (by transitivity with `y`) `x < K(c)`, so `K(a) < x < K(r')`. By Lemma 2.1, `t' = (make-node a x vx r')` satisfies `BST(t')` and `HOK(t')`. Key sets and entry maps are identical by associativity of union.
(2) is the exact mirror image. ∎

### Lemma 2.3 (`rebalance`)
Assume `AVL(l)`, `AVL(r)`, `K(l) < k < K(r)`, and `|H(l) - H(r)| ≤ 2`. Then `t' = (rebalance l k v r)` satisfies:
1. `AVL(t')`, `K(t') = K(l) ∪ {k} ∪ K(r)`, and `M(t') = M(l) ∪ {(k, v)} ∪ M(r)`.
2. `max(H(l), H(r)) ≤ H(t') ≤ max(H(l), H(r)) + 1`.
3. More sharply, if `H(l) - H(r) = 2` (resp. `-2`) and `(balance-factor l) ≠ 0` (resp. `(balance-factor r) ≠ 0`), then `H(t') = max(H(l), H(r))`.

**Proof.** Let `diff = H(l) - H(r) ∈ {-2, -1, 0, 1, 2}` (accurate by Lemma 2.1 since `HOK(l), HOK(r)`).

- **Case `diff ∈ {-1, 0, 1}`** (`else` branch): `t' = (make-node l k v r)`. By Lemma 2.1, `BST(t')`, `HOK(t')`, `|H(l) - H(r)| ≤ 1`, so `AVL(t')` holds, with `H(t') = 1 + max(H(l), H(r))`.

- **Case `diff = 2`** (`(< 1 diff)`): let `h = H(r) ≥ 0`, so `H(l) = h + 2 ≥ 2`. Since `H(l) > 0`, `l` is a `Node`, say `l = (Node hl a x vx b)` with `AVL(a)`, `AVL(b)`, `max(H(a), H(b)) = h + 1`, and `|H(a) - H(b)| ≤ 1`. Note `max(H(l), H(r)) = h + 2`.
  - **Subcase LL (`balance-factor l ≥ 0`, i.e., `H(a) - H(b) ∈ {0, 1}`):**
    Then `H(a) = h + 1` and `H(b) ∈ {h, h + 1}`.
    `t' = (rotate-right (make-node l k v r)) = (Node _ a x vx r')` where `r' = (Node _ b k v r)`.
    By Lemmas 2.1 and 2.2, `BST(t')`, `HOK(t')`, and `M(t') = M(l) ∪ {(k, v)} ∪ M(r)`.
    Check balance:
    - For `r'`: `H(b) - H(r) = H(b) - h ∈ {0, 1}`, so `AVL(r')`, and `H(r') = 1 + H(b) ∈ {h + 1, h + 2}`.
    - For `t'`: `H(a) - H(r') = (h + 1) - (1 + H(b)) = h - H(b) ∈ {0, -1}`, so `AVL(t')`.
    - Height: `H(t') = 1 + max(h + 1, 1 + H(b))`, which is `h + 2` when `H(b) = h` (i.e., `balance-factor l = 1 ≠ 0`) and `h + 3` when `H(b) = h + 1`.
  - **Subcase LR (`balance-factor l < 0`, i.e., `H(a) - H(b) = -1`):**
    Then `H(a) = h` and `H(b) = h + 1 ≥ 1`. Since `H(b) ≥ 1`, `b` is a `Node`, say `b = (Node hb b1 z vz b2)` with `AVL(b1)`, `AVL(b2)`, `max(H(b1), H(b2)) = h`, and `|H(b1) - H(b2)| ≤ 1`, so `H(b1), H(b2) ∈ {h - 1, h}`.
    `rotate-left l` matches `b` as a `Node` and returns `l' = (Node _ (Node _ a x vx b1) z vz b2)`.
    `rotate-right (make-node l' k v r)` returns `t' = (Node _ l'' z vz r'')` where `l'' = (Node _ a x vx b1)` and `r'' = (Node _ b2 k v r)`.
    By Lemmas 2.1 and 2.2, `BST(t')`, `HOK(t')`, and `M(t') = M(l) ∪ {(k, v)} ∪ M(r)`.
    Check balance:
    - For `l''`: `H(a) - H(b1) = h - H(b1) ∈ {0, 1}`, so `AVL(l'')` and `H(l'') = h + 1`.
    - For `r''`: `H(b2) - H(r) = H(b2) - h ∈ {-1, 0}`, so `AVL(r'')` and `H(r'') = h + 1`.
    - For `t'`: `H(l'') - H(r'') = 0`, so `AVL(t')` and `H(t') = h + 2 = max(H(l), H(r))`.

- **Case `diff = -2`** (`(< diff -1)`): exact mirror image of `diff = 2`, with `h = H(l) ≥ 0`, `H(r) = h + 2 ≥ 2`, `r = (Node hr b y vy c)`, Subcase RR (`balance-factor r ≤ 0`) giving `H(t') ∈ {h + 2, h + 3}` (and `h + 2` when `balance-factor r = -1`), and Subcase RL (`balance-factor r > 0`) matching `b` as a `Node` and giving `H(t') = h + 2`. ∎

### Theorem 2.4 (`tree-insert`)
Assume `AVL(t)` and `name ∈ D` with `name ∉ K(t)`. Then `t' = (tree-insert t name c)` satisfies:
1. `AVL(t')`;
2. `K(t') = K(t) ∪ {name}` and `M(t') = M(t) ∪ {(name, c)}`;
3. `H(t) ≤ H(t') ≤ H(t) + 1`.

Furthermore, if `name ∈ K(t)` (precondition violated), `tree-insert` aborts with `(MatchFailure)` and never replaces an existing entry (ENV-2).

**Proof.** By structural induction on `t`.
- **Base `t = (Leaf)`:** `t' = (make-node (Leaf) name c (Leaf))`. `AVL(t')` holds with `K(t') = {name}`, `M(t') = {(name, c)}`, and `H(t') = 1 = H(Leaf) + 1`.
- **Step `t = (Node h l k v r)`:** compare `name` and `k` by `name-compare`:
  - **`(LT)` (`name < k`):** since `BST(t)`, `k < K(r)` and `name ≠ k`, so `name ∉ K(l)`. By IH, `l' = (tree-insert l name c)` satisfies `AVL(l')`, `K(l') = K(l) ∪ {name}`, `M(l') = M(l) ∪ {(name, c)}`, and `H(l) ≤ H(l') ≤ H(l) + 1`.
    - Search order: `K(l') = K(l) ∪ {name} < k < K(r)`.
    - Height difference: since `-1 ≤ H(l) - H(r) ≤ 1` and `H(l') ∈ {H(l), H(l) + 1}`, we have `-1 ≤ H(l') - H(r) ≤ 2`, so `|H(l') - H(r)| ≤ 2`.
    - By Lemma 2.3, `t' = (rebalance l' k v r)` satisfies `AVL(t')`, `K(t') = K(t) ∪ {name}`, and `M(t') = M(t) ∪ {(name, c)}`.
    - Height bound:
      - If `H(l') - H(r) ∈ {-1, 0, 1}`, then `H(t') = 1 + max(H(l'), H(r))`. Since `max(H(l), H(r)) ≤ max(H(l'), H(r)) ≤ max(H(l), H(r)) + 1`, we have `H(t) ≤ H(t') ≤ H(t) + 1`.
      - If `H(l') - H(r) = 2`, then `H(l) = H(r) + 1` and `H(l') = H(l) + 1 = H(r) + 2`, so `H(t) = 1 + H(l) = H(r) + 2 = max(H(l'), H(r))`. By Lemma 2.3(2), `H(t) ≤ H(t') ≤ H(t) + 1`.
  - **`(GT)` (`k < name`):** exact mirror image of `(LT)`.
  - **`(EQ)` (`equal name k`):** impossible under `name ∉ K(t)`; if called with `name ∈ K(t)`, the `(LT)`/`(GT)` branches follow the unique BST path to the node with key `k` equal to `name` and abort with `(MatchFailure)`. ∎

### Theorem 2.5 (`tree-lookup`)
Assume `BST(t)` (in particular `AVL(t)`) and `name ∈ D`. Then `(tree-lookup t name)` returns `(Some v)` iff `(name, v) ∈ M(t)`, and `(None)` iff `name ∉ K(t)`.

**Proof.** By structural induction on `t`.
- **`t = (Leaf)`:** `K(Leaf) = ∅`, returns `(None)`.
- **`t = (Node h l k v r)`:**
  - **`(EQ)`:** `equal name k` (Theorem 1.3), so `M(t)(name) = v`, returns `(Some v)`.
  - **`(LT)`:** `name < k`. Since `k < K(r)`, by irreflexivity and transitivity of `<`, `name ≠ k` and `name ∉ K(r)`. Thus `M(t)(name) = M(l)(name)`, and the recursive call `(tree-lookup l name)` is correct by IH.
  - **`(GT)`:** symmetric; `name ∉ K(l)` and `name ≠ k`, so `M(t)(name) = M(r)(name)`, correct by IH. ∎

### Corollary 2.6 (`empty-env`, `env-insert`, `env-lookup`, `env-mode`, `env-with-mode`)
Let `⟦(Env t m)⟧ = M(t)`.
1. `(empty-env) = (Env (Leaf) (NatValidated))` satisfies ENC-5 with `⟦empty-env⟧ = ∅`.
2. If `env = (Env t m)` satisfies ENC-5 and `name ∉ dom(⟦env⟧)`, then `env' = (env-insert env name c)` satisfies ENC-5, `⟦env'⟧ = ⟦env⟧ ∪ {name ↦ c}`, and `(env-mode env') = m`.
3. If `env` satisfies ENC-5, then `(env-lookup env name)` returns `(Some c)` iff `⟦env⟧(name) = c`, and `(None)` otherwise.
4. By induction on a sequence of `env-insert` calls starting from `empty-env` with pairwise distinct names `n₁, …, nₖ`, the resulting environment satisfies ENC-5 and `env-lookup` finds `nᵢ ↦ cᵢ` for every `i` and `(None)` for every other name.

**Proof.** Direct from Theorems 2.4 and 2.5 and the definitions in `kernel/env.kc:233-263`. ∎

---

## 3. Obligation status

Every function listed under `O-ENV-1` in `CORRECTNESS.md` (`name-compare` in `kernel/name.kc`; `env-insert`, `env-lookup`, `tree-insert`, `tree-lookup`, `rebalance`, `rotate-left`, `rotate-right` in `kernel/env.kc`) and their helpers (`int-compare`, `codepoints-compare`, `name-rank`, `int-max`, `tree-height`, `make-node`, `balance-factor`, `empty-env`) have been proved against their CONTRACT headers under A-HOST and O-INT-1. No contract gap or discrepancy was found.
