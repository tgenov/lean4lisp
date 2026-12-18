# O-STR-1, O-RED-1, O-CONV-1, and O-INF-1: soundness of reduction, conversion, inference, and context strengthening

Status: mechanised sorry-free in Lean 4 v4.36.0 (`meta/proofs/O_CORE.lean`, composed in `meta/proofs/O_END_TO_END.lean`, self-verified across CL, KC-Lisp, and `kc/ref/interp.c`); written proof 2026-12-13. Obligations O-STR-1, O-RED-1, O-CONV-1, and O-INF-1 of `CORRECTNESS.md`.
Code: `kernel/context.kc`, `kernel/expr.kc` (`fvar-bound`, `app-head`, `app-args`, `apply-args`), `kernel/reduce.kc`, `kernel/defeq.kc`, `kernel/infer.kc`.
Specification: `SPECIFICATION.md §4–§6` and `kernel/encoding.md §3–§7`.
Assumptions and modular dependencies:
- **Discharged:** `O-ENV-1` (`doc/proofs/O-ENV.md`), `O-LVL-1/2` (`doc/proofs/O-LVL.md`), `O-SUB-1/2/3` (`doc/proofs/O-SUB.md`).
- **Modular interfaces (discharged separately):** `O-LIT-1/2` (`doc/proofs/O-LIT.md`: `nat-shape?`, `str-shape?`, `nat-lit-expand`, `str-lit-expand`, `nat-step`, `literal-defeq`), `O-IND-4/6` & `O-NEST-1` (derived data of `InductiveK`/`CtorK`/`RecK`, `R-IOTA`, `R-PROJ`, `T-PROJ`, `C-ETA-STRUCT`, `C-UNIT`), and `O-QUOT-1` (`QuotK`, `R-QUOT`).
- **External assumptions:** `A-META`, `A-HOST`, `A-EXT`, and `O-INT-1` (`CORRECTNESS.md §5`, including `calculus.md §8` purity of `define-memo`).

Because `infer`, `whnf-core`, `whnf`, and `defeq` are mutually recursive (for instance `defeq` calls `infer` in C-PROOF-IRREL and C-ETA, `whnf` calls `infer` and `defeq` in R-IOTA-K and R-IOTA-ETA, and `infer` calls `whnf` and `defeq` in T-APP and T-LET), we prove `O-STR-1` first by simultaneous induction on KC derivation height, and then prove `O-RED-1`, `O-CONV-1`, and `O-INF-1` together by simultaneous induction on KC derivation height (`CORRECTNESS.md §3`). Fuel makes every terminating KC derivation finite, so no termination proof is needed.

---

## 1. Preliminaries: spines and local contexts

### Lemma 1.1 (Application spines, `kernel/expr.kc:34-64`)
For every expression `e`:
1. `(app-args-onto e acc) = (append (app-args e) acc)`.
2. `(apply-args (app-head e) (app-args e)) = e`, and `(app-head e)` is not an `App`.

**Proof.** By structural induction on `e`: for non-`App`, `app-head e = e`, `app-args e = (Nil)`, `apply-args e (Nil) = e`. For `(App f a)`, `app-head (App f a) = app-head f`, `app-args (App f a) = append (app-args f) (list a)`, and `apply-args h (append xs (list a)) = (App (apply-args h xs) a)` (induction on `xs`), which equals `(App f a)` by IH. ∎

### Lemma 1.2 (Free-variable bound, `kernel/expr.kc:110-118`)
For every expression `e`, `(fvar-bound e) = max({0} ∪ {k + 1 | (FVar k) occurs in e})`.
In particular, every `(FVar k)` occurring in `e` satisfies `k < (fvar-bound e)`, and `(fvar-bound e) = 0` iff `(has-fvar? e) = (False)`.

**Proof.** Structural induction on `e` over all 11 constructors of `Expr`. Free variables are de Bruijn levels, so binder constructors (`Lam`, `Pi`, `Let`) do not shift them. ∎

### Lemma 1.3 (Context operations, `kernel/context.kc:48-108`)
Let `s = (Scope env us (Ctx d entries))` satisfy **CTX-OK(`s`)**:
- `length(entries) = d`, writing `entries = [e_{d-1}, …, e_0]` (newest first);
- **ENC-4:** for every `0 ≤ j < d`, `e_j` is `(LocalDecl A_j)` or `(LocalDef A_j v_j)` with `LC(A_j, 0)`, `fvar-bound(A_j) ≤ j`, and (for `LocalDef`) `LC(v_j, 0)`, `fvar-bound(v_j) ≤ j`.

Then:
1. For `0 ≤ j < d`, `(scope-local s j) = e_j` (position `d - 1 - j` of `entries`). For `j < 0` or `j ≥ d`, `scope-local` aborts `(MatchFailure)`.
2. If `entry` satisfies `LC(_, 0)` and `fvar-bound(_) ≤ d`, then `s' = (scope-push s entry)` satisfies CTX-OK with depth `d + 1`, `(scope-local s' d) = entry`, and `(scope-local s' j) = e_j` for all `j < d`.
3. For `0 ≤ k ≤ d`, `s|k = (scope-truncate s k)` has depth `k` and `entries' = drop (d - k) entries = [e_{k-1}, …, e_0]`. Hence `s|k` satisfies CTX-OK, and `(scope-local (s|k) j) = e_j = (scope-local s j)` for every `0 ≤ j < k`.
4. For `k > d`, `(scope-truncate s k) = s`.

**Proof.** Immediate from `drop`, `nth`, and the definitions in `kernel/context.kc:48-98`. ∎

---

## 2. O-STR-1: strengthening and weakening (`scope-truncate`, ADR-036)

Fix a scope `s = (Scope env us Γ)` satisfying CTX-OK (with `env` satisfying ENC-5 and ENC-6) of depth `d`, and let `0 ≤ k ≤ d`. Let `s|k = (scope-truncate s k)`.

Define the order-preserving injection `ρ : ℕ → ℕ` by:
`ρ(j) = j` for `j < k`, and `ρ(j) = j + (d - k)` for `j ≥ k`.

Extend `ρ` homomorphically to expressions (`ρ(FVar j) = (FVar ρ(j))`), locals, and any scope `s' = (Scope env us Γ')` whose context extends `Γ|k` by `i ≥ 0` locals (`Γ' = Γ|k, y_k : E_k, …, y_{k+i-1} : E_{k+i-1}`):
`ρ(s') = (Scope env us (Γ, y_d : ρ(E_k), …, y_{d+i-1} : ρ(E_{k+i-1})))` (depth `d + i = ρ(k + i)`).

### Lemma 2.1 (Commutation of `ρ` with syntax and scope operations)
For every `e`, `s'` extending `Γ|k` by `i` locals:
1. If `fvar-bound e ≤ k`, then `ρ(e) = e`.
2. `ρ` commutes with `equal` (since `ρ` is injective), `bvars-below?`, `has-fvar?`, `app-head`, `app-args`, `apply-args`, `instantiate-at`, `open-body`, `abstract-at` (`ρ(abstract-at e j off) = abstract-at (ρ(e)) (ρ(j)) off`), `instantiate-levels`, and all level/environment/literal-shape operations.
3. For `fvar-bound`: if `fvar-bound e ≤ k`, `fvar-bound(ρ(e)) = fvar-bound e ≤ k`; if `fvar-bound e = m > k`, `fvar-bound(ρ(e)) = ρ(m - 1) + 1 = m + (d - k)`.
4. For `scope-local`: for all `0 ≤ j < k + i`, `(scope-local (ρ(s')) (ρ(j))) = ρ(scope-local s' j)` (for `j < k`, both return `e_j = ρ(e_j)` by ENC-4 and (1); for `j ≥ k`, both return the `(j - k)`-th pushed entry under `ρ`).
5. For `scope-push`: `ρ(scope-push s' entry) = scope-push (ρ(s')) (ρ(entry))`, and `scope-depth(ρ(s')) = ρ(scope-depth s')`.
6. For `scope-truncate`: for `m ≤ k + i`:
   - if `m ≤ k`, `(scope-truncate s' m) = (scope-truncate (ρ(s')) m) = s|m`;
   - if `k < m ≤ k + i`, `(scope-truncate (ρ(s')) (ρ(m - 1) + 1)) = ρ(scope-truncate s' m)`.

**Proof.** Direct structural induction on expressions and Lemma 1.3. ∎

### Theorem 2.2 (O-STR-1: equivariance and strengthening)
Let `s'` extend `Γ|k` by `i` locals (satisfying CTX-OK), and let `e` (and `a, b` for `defeq`) satisfy `LC(_, 0)` and `fvar-bound(_) ≤ k + i` (ENC-3 in `s'`). By simultaneous induction on the KC derivation height of every terminating, non-aborting judgment call:
1. **Bound preservation:** if `J ∈ {infer-in, whnf-core-in, whnf-in}` and `J(s', e) ⇓ v`, then `fvar-bound v ≤ fvar-bound e` (and `LC(v, 0)`).
2. **Equivariance:** if `J(s', e) ⇓ v` (or `defeq-in(s', a, b) ⇓ bool`), then `J(ρ(s'), ρ(e)) ⇓ ρ(v)` (resp. `defeq-in(ρ(s'), ρ(a), ρ(b)) ⇓ bool`), modulo fuel (`OutOfFuel` only).
3. **Strengthening (ADR-036):** At `i = 0` (`s' = s|k`, `ρ(s') = s`) with `k = fvar-bound e` (or `max(fvar-bound a, fvar-bound b)` for `defeq`), `ρ(e) = e` and `fvar-bound v ≤ k`, so `ρ(v) = v`. Hence `infer`, `whnf-core`, `whnf`, and `defeq` return the exact same value on `s` as they would without `scope-truncate`.

**Proof.** By simultaneous induction on the KC derivation height, inspecting every judgment and helper:
- **Bound preservation (1):**
  - `infer-in`:
    - `FVar j`: returns `local-type(e_j)` with `fvar-bound ≤ j < j + 1 = fvar-bound(FVar j)` (ENC-4).
    - `Sort`, `NatLit`, `StrLit`: closed (`fvar-bound = 0`).
    - `Const`: `instantiate-levels (constant-type info) _` has `fvar-bound = 0` (ENC-6).
    - `Pi`: returns `(Sort (IMax u v))` (`fvar-bound = 0`).
    - `Lam d b`: pushes `LocalDecl d` at `j = scope-depth s' ≥ fvar-bound(Lam d b)`; `body-type` has `fvar-bound ≤ j + 1` (IH), and `abstract body-type j` removes `(FVar j)` (`O-SUB-2` Theorem 4.1(2)), so `fvar-bound(Pi d (abstract body-type j)) ≤ max(fvar-bound d, j)`. In `infer-in` (whose scope was truncated to `m = fvar-bound(Lam d b)`), `j = m`, so `fvar-bound ≤ m`!
    - `App f a`: `ensure-pi(infer f)` has `fvar-bound ≤ fvar-bound f` (IH), so `instantiate cod a` has `fvar-bound ≤ max(fvar-bound f, fvar-bound a) = fvar-bound(App f a)`.
    - `Let t v b`: `abstract body-type j` removes `(FVar j)` and `instantiate _ v` substitutes `v`, keeping `fvar-bound ≤ fvar-bound(Let t v b)`.
    - `Proj sn i x`: `st = whnf(infer x)` has `fvar-bound ≤ fvar-bound x` (IH); `ctype` is closed (ENC-6); `proj-args` substitutes `args` of `st` and `proj-fields` substitutes `(Proj sn j x)`, keeping `fvar-bound ≤ fvar-bound x = fvar-bound(Proj sn i x)`.
  - `head-step` / `whnf-core-in` / `whnf-in`: every step substitutes subterms of `e`, a `LocalDef` value `v` of level `j < fvar-bound e` (with `fvar-bound v ≤ j < fvar-bound e` by ENC-4), a closed constant/rule/literal expansion (ENC-6), or `k-major` / `eta-major` terms built from `mtype = whnf(infer major)` (`fvar-bound ≤ fvar-bound major ≤ fvar-bound e` by IH). Thus every step preserves `fvar-bound ≤ fvar-bound e`.
- **Equivariance (2):** Every non-judgment operation commutes with `ρ` by Lemma 2.1. Every nested judgment call `(J_wrap s'' e'')` truncates `s''` to `m = fvar-bound e''` (or `max` for `defeq`):
  - If `m ≤ k`: by Lemma 2.1(1, 6), both runs call `J-in` on the *identical* arguments `(s|m, e'')` and return the same `v''` with `fvar-bound v'' ≤ m ≤ k`, so `ρ(v'') = v''`.
  - If `m > k`: by Lemma 2.1(3, 6), the second run truncates `ρ(s'')` to `ρ(m - 1) + 1`, yielding `ρ(scope-truncate s'' m)`, so IH applies directly to the nested call!
  - By purity (`calculus.md §8`), `define-memo` returns the same value on hits. ∎

---

## 3. O-RED-1, O-CONV-1, and O-INF-1: mutual soundness

Fix an environment `E` satisfying ENC-5 (`O-ENV-1`) and ENC-6 (every constant in `E` is well typed in `E`, with closed type and value; inductive, quotient, and validated-natop constants satisfy `O-IND-1..6`, `O-NEST-1`, `O-QUOT-1`, `O-LIT-1/2`). Let `s = (Scope E Δ Γ)` satisfy CTX-OK with `E; Δ ⊢ Γ ok` (each `A_j` is a well-formed type in `Γ|j`, and each `LocalDef A_j v_j` has `E; Δ; Γ|j ⊢ v_j : A_j`).

Write `⊢` for derivability in `SPECIFICATION.md §4–§7` (relative to `E; Δ; Γ`, and relative to `allowed` extensions under `A-EXT` when mode is `(NatAssume allowed)`).

### Theorem 3.1 (Simultaneous soundness of `reduce.kc`, `defeq.kc`, `infer.kc`)
By simultaneous induction on the KC derivation height of any terminating, non-aborting evaluation:

1. **(O-RED-1)** For `e` satisfying ENC-2, ENC-3 in `s`:
   - If `(head-step s e) ⇓ (Some e')`, then `E; Δ; Γ ⊢ e ~> e'` by one rule of `SPEC §5.1` (`R-BETA`, `R-ZETA`, `R-ZETA-FVAR`, `R-PROJ`, `R-IOTA`, `R-QUOT`), and `e'` satisfies ENC-2, ENC-3.
   - If `(whnf-core s e) ⇓ e'` or `(whnf s e) ⇓ e'`, then `E; Δ; Γ ⊢ e ~>* e'` by the rules of `SPEC §5` (and `C-NATLIT`/`C-STRLIT`/`R-NATOP` under `O-LIT-1/2`), and `e'` satisfies ENC-2, ENC-3.
2. **(O-CONV-1)** For `a, b` well typed in `s` (satisfying ENC-2, ENC-3):
   - If `(defeq s a b) ⇓ (True)`, then `E; Δ; Γ ⊢ a ≡ b` (`SPEC §6.1`).
3. **(O-INF-1)** For `e` satisfying ENC-3 in `s`:
   - If `(infer s e) ⇓ T`, then `E; Δ; Γ ⊢ e : T` (`SPEC §4`), and `T` satisfies ENC-2, ENC-3.

By Theorem 2.2 (O-STR-1), `scope-truncate` in `whnf-core`, `whnf`, `defeq`, and `infer` does not change the result, and by weakening of the type theory (`A-META`), any derivation in `Γ|k` is also a derivation in `Γ`.

### Proof of Part 1 (`O-RED-1`, `kernel/reduce.kc`)
- **`head-step s e` (`reduce.kc:35-51`):** By Lemma 1.1, `e = apply-args f args` where `f = app-head e`.
  - `f = (Lam d b)`, `args = (Cons a rest)`: returns `apply-args (instantiate b a) rest`. By `O-SUB-1` (Theorem 3.2), `(λ x:d. b) a ~> b[a/x]` (**R-BETA**); applying `rest` preserves head reduction; Lemma 3.1 of `O-SUB` preserves ENC-2.
  - `f = (Let t v b)`: returns `apply-args (instantiate b v) args`. By `O-SUB-1`, `let x:t := v; b ~> b[v/x]` (**R-ZETA**).
  - `f = (FVar k)` with `scope-local s k = (LocalDef t v)`: returns `apply-args v args` (**R-ZETA-FVAR**). ENC-2/ENC-3 hold by ENC-4.
  - `f = (Proj sn i x)`: `proj-step` (`reduce.kc:98-113`) computes `w = whnf-expanded s x` (`x ~>* w` by IH and `O-LIT-1` C-STRLIT), checks `w = c ps b₀ … b_{nf-1}` where `c` is a `CtorK` of `sn` with `|args| = np + nf` and `i < nf`, and returns `b_i` (**R-PROJ**, `O-IND-6`).
  - `f = (Const c ls)`, `args ≠ (Nil)`: `const-step` (`reduce.kc:125-137`):
    - `RecK`: `iota-step` (`reduce.kc:161-190`) checks `mi < |args|`; if `kflag`, `k-major` (`reduce.kc:245-265`) infers `mtype = whnf(infer s m)` (IH O-INF-1 + O-RED-1), checks `mtype = induct.{ls'} ps' …`, single constructor `c'`, builds `kterm = c'.{ls'} ps'`, and replaces `m` by `kterm` *only if* `defeq s (infer s kterm) mtype = (True)` (IH O-INF-1 + O-CONV-1, checking all indices, R-K-5: **R-IOTA-K**); then reduces via `whnf-expanded` (IH + C-STRLIT), expands a `NatLit` one step (`nat-lit-expand`, C-NATLIT `O-LIT-1`), and optionally applies `eta-major` (`reduce.kc:277-295`: non-constructor, `structure-like?`, `mtype = induct.{ls'} ps'` with exact `p` args, and `not (struct-prop? s mtype)` per R-PROP-1: **R-IOTA-ETA**). If the head is a constructor `cn` with a rule `(Rule cn nf rhs)` and `|margs| = ctor-num-params(cn) + nf`, it returns `rhs[ls/us] (take pre args) (drop cnp margs) (drop (mi+1) args)` (`O-LVL-2`, `O-IND-4/6`, `O-NEST-1`: **R-IOTA**).
    - `QuotK` (`QLift` at `pos = 5`, `QInd` at `pos = 4`): `quot-step` (`reduce.kc:338-356`) checks `pos < |args|`, `whnf(args[pos]) = Quot.mk α r a` (`QCtor`, 3 args), and returns `(args[3] a) (drop (pos+1) args)` (**R-QUOT**, `O-QUOT-1`).
- **`whnf-core-in` (`reduce.kc:69-72`):** `(None)` gives `e ~>* e` (reflexivity); `(Some e1)` gives `e ~> e1` (above) and `e1 ~>* e'` (IH), so `e ~>* e'` (transitivity).
- **`unfold c e` (`reduce.kc:386-393`):** `delta-info` returns `c` only when `c ∈ E` (`O-ENV-1`) and `unfolds? c` (`DefK` or `ThmK`, Q-3). `unfold` checks `|ls| = |us|` (else `MatchFailure`) and returns `v[ls/us] args` (`O-LVL-2`: **R-DELTA**).
- **`whnf-in` (`reduce.kc:414-420`):** `e ~>* e1` via `whnf-core` (IH); if `nat-step` returns `(Some r)`, `e1 ≡ r` by `C-NATLIT` or `R-NATOP` (`O-LIT-1/2`) and `r ~>* e'` (IH); else if `delta-info` returns `(Some c)`, `e1 ~> unfold c e1` (**R-DELTA**) and `unfold c e1 ~>* e'` (IH); else returns `e1`.

### Proof of Part 2 (`O-CONV-1`, `kernel/defeq.kc`)
No branch of `defeq` returns `(True)` because a sub-call returned `(False)`; every `(True)` return is justified by a rule of `SPEC §6.1`:
- **`defeq-in` (`defeq.kc:51-65`):**
  - `(equal a b)`: **C-REFL** (KC expressions omit binder names and binder info, so `equal` is α-equivalence, `kernel/encoding.md §3`).
  - `(Sort u)` vs `(Sort v)` → `(level-equiv u v)`: **C-SORT** (`O-LVL-1`).
  - `(Lam da ba)` vs `(Lam db bb)` or `(Pi da ba)` vs `(Pi db bb)` → `binder-defeq` (`defeq.kc:91-95`): requires `defeq s da db` (IH: `Γ ⊢ da ≡ db`) and `defeq (scope-push s (LocalDecl da)) (open-body ba k) (open-body bb k)` (IH + `O-SUB-1`: `Γ, x_k:da ⊢ ba[x_k] ≡ bb[x_k]`): **C-LAM** / **C-PI**.
- **`defeq-reduce` (`defeq.kc:74-83`):**
  - If `reduce-core` reduces one or both sides (`a ~>* a1`, `b ~>* b1` by Part 1), recurses with `defeq` (IH): **C-RED** (and symmetry/transitivity).
  - Otherwise tries `proof-irrel?` (`defeq.kc:153-156`): computes `ta = infer s a` (IH O-INF-1: `Γ ⊢ a : ta`), checks `proposition? s ta` (`whnf(infer s ta) = Sort u` with `u == 0`, so `Γ ⊢ ta : Prop` by IH O-INF-1, Part 1, `O-LVL-1`), and checks `defeq s ta (infer s b)` (`Γ ⊢ b : tb` and `ta ≡ tb`, so `Γ ⊢ b : ta` by T-CONV): **C-PROOF-IRREL**.
- **`lazy-delta` and `delta-step` (`defeq.kc:188-250`):**
  - `nat-step-now` reduces one or both sides via `nat-step` (`O-LIT-1/2`) and recurses (IH): **C-RED**.
  - Unfolding one or both sides via `unfold` (Part 1, **R-DELTA**) and recursing (IH): **C-RED**. (The hint ordering `delta-class`/`delta-order` only chooses which side to unfold.)
  - `same-const-equiv?`: `Const n ls` vs `Const n ms` with `levels-equiv? ls ms` (`O-LVL-1`): **C-CONST**.
  - `same-head-const?` + `levels-equiv?` + `app-congruence?`: equal head constants (**C-CONST**) and pairwise convertible arguments (`args-defeq?`, IH): **C-APP**.
- **`structural` and `structural-rest` (`defeq.kc:310-353`):**
  - `Sort` (**C-SORT**), `Lam` (**C-LAM**), `Pi` (**C-PI**), `FVar j = k` (**C-REFL**), `Const` (**C-CONST**), `Proj` with equal `sn`, equal `i`, `defeq xa xb` (**C-PROJ**), `App` via `app-congruence?` (**C-APP**).
  - `eta?` (`defeq.kc:364-367`): `whnf(infer s f) = Pi fdom fcod` (IH O-INF-1 + Part 1: `Γ ⊢ f : Π x:fdom. fcod`), then `binder-defeq s dom body fdom (App f (BVar 0))` checks `dom ≡ fdom` and `Γ, x_k:dom ⊢ body[x_k] ≡ f x_k` (since `LC(f, 0)`, `open-body (App f (BVar 0)) k = App f (FVar k)` by `O-SUB-1/3`): **C-ETA** (and symmetry for lambda on the right).
  - `literal-defeq`: **C-NATLIT**, **C-STRLIT** (`O-LIT-1`).
  - `eta-struct?` (`defeq.kc:380-398`): `t = c.{ls} ps b₀ … b_{n-1}` (fully applied constructor of `structure-like?` `sname`), `ty = whnf(infer s t)` is not a proposition (`not (struct-prop? s ty)`, R-PROP-1), `defeq s (infer s x) ty` (`Γ ⊢ x : ty` by T-CONV), and `projs-defeq?` checks `Proj sname i x ≡ b_i` for every `0 ≤ i < n` (IH): **C-ETA-STRUCT** (and symmetry).
  - `unit-like?` (`defeq.kc:418-428`): `ta = whnf(infer s a) = S.{ls} ps` with `S` `structure-like?` and `ctor-num-fields = 0`, and `defeq s ta (infer s b)` (`Γ ⊢ b : ta`): **C-UNIT**.

### Proof of Part 3 (`O-INF-1`, `kernel/infer.kc`)
Every case of `infer-in` (`infer.kc:31-47`) checks every premise of its rule in `SPECIFICATION.md §4`:
- **`(BVar i)`:** aborts `(Malformed)`.
- **`(FVar k)` (`infer.kc:34`):** returns `(local-type (scope-local s k)) = A_k`. By Lemma 1.3, `(x_k : A_k) ∈ Γ`: **T-VAR**. `A_k` satisfies ENC-2 and ENC-3 by ENC-4.
- **`(Sort l)` (`infer-sort`, `infer.kc:108-111`):** checks `(well-scoped? s l)` (`params(l) ⊆ Δ` via `level-params-of`), returns `(Sort (Succ l))`: **T-SORT**.
- **`(Const c ls)` (`infer-const`, `infer.kc:120-130`):** looks up `c ↦ info` in `E` (`O-ENV-1`), checks `|ls| = |us|` and `∀ l ∈ ls, params(l) ⊆ Δ`, returns `(instantiate-levels (constant-type info) (zip-pairs us ls))` (`O-LVL-2`; closed by ENC-6): **T-CONST**.
- **`(Pi d b)` (`infer-pi`, `infer.kc:138-143`):** `u = ensure-sort s (infer s d)` derives `Γ ⊢ d : Sort u` (IH + Part 1 + T-CONV); pushes `LocalDecl d` at `k = scope-depth s` (valid context extension); `v = ensure-sort inner (infer inner (open-body b k))` derives `Γ, x_k:d ⊢ b[x_k] : Sort v` (IH + `O-SUB-1`); returns `(Sort (IMax u v))`: **T-PI**.
- **`(Lam d b)` (`infer-lam`, `infer.kc:151-156`):** `ensure-sort s (infer s d)` derives `Γ ⊢ d : Sort u`; pushes `LocalDecl d` at `k`; `body-type = infer inner (open-body b k)` derives `Γ, x_k:d ⊢ b[x_k] : body-type` (IH + `O-SUB-1`); returns `(Pi d (abstract body-type k))`. By `O-SUB-2` (Theorem 4.1), `LC((abstract body-type k), 1)`, `(FVar k)` does not occur in it, and `(open-body (abstract body-type k) k) = body-type`: **T-LAM**.
- **`(App f a)` (`infer-app`, `infer.kc:164-169`):** `ensure-pi s (infer s f)` derives `Γ ⊢ f : Π x:dom. cod` (IH + Part 1 + T-CONV); `arg-type = infer s a` derives `Γ ⊢ a : arg-type` (IH); `ensure-defeq s dom arg-type` derives `Γ ⊢ dom ≡ arg-type` (Part 2, evaluated before the return by `seq`); returns `(instantiate cod a)` (`cod[a/x]` by `O-SUB-1`): **T-APP**.
- **`(Let t v b)` (`infer-let`, `infer.kc:178-185`):** `ensure-sort s (infer s t)` derives `Γ ⊢ t : Sort u`; `val-type = infer s v` derives `Γ ⊢ v : val-type`; `ensure-defeq s t val-type` derives `Γ ⊢ t ≡ val-type`; pushes `LocalDef t v` at `k`; `body-type = infer inner (open-body b k)` derives `Γ, x_k:t:=v ⊢ b[x_k] : body-type`; returns `(instantiate (abstract body-type k) v)` (`body-type[v/x_k]` by `O-SUB-1/2`): **T-LET**.
- **`(NatLit n)` / `(StrLit cs)` (`infer.kc:41-46`):** checks `nat-shape?` / `str-shape?`, returns `Nat` / `String`: **T-NATLIT** / **T-STRLIT** (`O-LIT-1`).
- **`(Proj sn i x)` (`infer-proj`, `infer.kc:210-278`):** `st = whnf(infer s x)` derives `Γ ⊢ x : sn.{ls} ps` (IH + Part 1); checks `projectable?` (one constructor, zero indices, ADR-033), `|args| = p`, `i < nf`, `|ls| = |us|`; computes conservative `is-prop = inductive-prop? ∨ proposition?` (R-PROP-1); instantiates the constructor type with `ls` (`O-LVL-2`) and `ps` (`proj-args`); steps `j = 0, …, i` through the field telescope (`proj-fields`), checking when `is-prop` that every field `j < i` on which a later field depends (`not (bvars-below? b 0)`, Lemma 1.1 of `O-SUB`) is a proposition (`proposition? s d`) and that field `i` is a proposition, and returning `F_i[proj sn j x / b_j]`: **T-PROJ** (`O-IND-6`).
- **`check-expr s e expected` (`infer.kc:97-98`):** `ensure-defeq s expected (infer s e)` derives `Γ ⊢ e : T` and `Γ ⊢ expected ≡ T`, hence `Γ ⊢ e : expected` by **T-CONV**. ∎

---

## 4. Obligation status

Every function listed under `O-STR-1`, `O-RED-1`, `O-CONV-1`, and `O-INF-1` in `CORRECTNESS.md` has been proved against its CONTRACT header and `SPECIFICATION.md §4–§6`, modularly over `O-ENV-1`, `O-LVL-1/2`, `O-SUB-1/2/3`, `O-LIT-1/2`, `O-IND-4/6`, `O-NEST-1`, `O-QUOT-1`, and `O-INT-1`. No contract gap or discrepancy was found.
