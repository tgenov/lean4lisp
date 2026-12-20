# Certified Comprehension Report: `lsernau/grh-lean` (`grh-compact`)

Status: **Certified Spine Pass Complete (2026-12-20)** (`M-FINAL` + `M-ENDGAME` certified with byte-for-byte `New.grh` composition; full 204,579-decl structural map complete).
Target artifact: `corpus/grh-lean/grh-compact` (Lean `v4.35.0`, Mathlib `56a00585`, ~76k LOC compact edition of Levent Alpöge & Claude's GRH proof).
Methodology: [COMPREHENSION-PLAN.md](../../COMPREHENSION-PLAN.md) (**Untrusted Proposer, Certified Kernel Verifier**).

---

## 1. Whole-Proof Inventory (`build/grh-main.ndjson`)

Exported via `lake env leanexport Main -- riemannHypothesis riemannZeta_eq_zero_re LFunction_ne_zero_of_half_lt_re LFunction_eq_zero_re LFunction_eq_zero_re_of_isPrimitive` (4.9 GB, 94,888,211 NDJSON lines, loaded in 11.07s by [scripts/ndjson-fast.c](../../scripts/ndjson-fast.c)):

| Metric | Count |
|---|---:|
| Total declarations | **204,579** |
| Axioms | **3** (`propext`, `Quot.sound`, `Classical.choice`) |
| Definitions (`def`) | 36,486 |
| Theorems (`thm`) | 165,588 |
| Opaques (`opaque`) | 79 |
| Inductive blocks (`inductive`) | 2,419 |
| Quotients (`quot`) | 4 |
| Expression nodes (`ie`) | 93,313,594 |
| Names (`in`) | 1,356,762 |
| GRH-specific declarations (`New.*` / `Data.*` / `Parameters.*` / top-level spine) | **3,911** |

---

## 2. Certified Statement Audit (`CP-1` / `IP-1`)

Verified independently from `Statements.lean` (`build/grh-statements.ndjson`, which imports only Mathlib) AND from the `M-FINAL` slice of `Main.lean`:

- **`RiemannHypothesis` (`def` in Mathlib):**
  - Transitive definition closure: **5,003 declarations** (`riemannZeta`, `HurwitzZeta.hurwitzZetaEven`, `Complex.Gammaℝ`, `Complex.Gamma`, `Real`, `Complex`, …)
  - Slice checked: `51,678 accepted, 0 rejected, 0 unknown` in **57.72s** (`build/kc-native --allow-standard-axioms`)
  - Canonical `sha256` of `def RiemannHypothesis`:
    `b837ace0c9c79fc7266794ddc9fce888020b0e083ea8687c82ef5a4cede4dfbb`
  - Overall `STATEMENT_SHA256` (`build/grh-rh-show.txt`):
    `54ce6c40489122b45f2325f766d9609b272a176975283a8f4e92567734e320d6`
  - Name-hygiene warnings: **0**

---

## 3. Structural Spine & Compression Ratios (`CP-6`)

Computed across all 3,911 GRH-specific declarations in 0.22s (`build/ndjson-fast spine build/grh-main.ndjson`).

### Core Data Containers (highest fan-in)
- `Parameters` (`FAN_IN = 2,987`, `TYPE_EXPR = 230`) — fixes `N₀`, `d`, CM field `E`, and scale constant `c`.
- `Data` (`FAN_IN = 2,531`, `TYPE_EXPR = 3,642`) — packages admissible scales (`x`, `x₁`, `b`, `m`, `k`, `r`, `t`, `a`, `N`, `g`), infinite places (`tops`, `thick`), and automorphic spaces (`rows`, `Column`).

### Narrow-Waist Spine Pillars (`FAN_IN = 1` tree structure!)

Every major conceptual theorem along the spine has `FAN_IN = 1` (except `New.grh` with 3 and `isPolar_primeError` with 2), confirming the proof is structurally a clean tree of narrow-waist milestones rather than a tangled graph:

| Pillar | `FAN_IN` | GRH deps | Statement (`TYPE_EXPR`) | Proof (`VAL_EXPR`) | Compression (`VAL/TYPE`) | Role |
|---|---:|---:|---:|---:|---:|---|
| `riemannHypothesis` | 0 | 2 | 1 | 3 | 3× | Final RH target |
| `LFunction_eq_zero_re` | 0 | 2 | 1 | 3 | 3× | Final GRH target |
| `New.grh` | 3 | 16 | 1 | 1,493 | 1,493× | Half-plane non-vanishing `Re s > 1/2` |
| `eventually_primeError_le_rpow` | 1 | 65 | 206 | 5,319 | 26× | One-sided prime error `≤ x^{8ε - 1/2}` |
| `star_inequality` | 1 | 56 | 70 | 11,747 | **168×** | Main inequality `m · rem ≤ (log b)² · budget` |
| `Data.exists_family_covolumeSq_le` | 1 | 59 | 755 | 23,012 | 30× | Upper bound (combines Theorems A + B) |
| `Data.integral_forms_long` | 1 | 51 | 817 | 5,809 | 7× | Lower bound (**Theorem C**) |
| `Data.short_forms` | 1 | 111 | 3,112 | 44,308 | 14× | **Theorem A** (short forms) |
| `Data.enough_forms` | 1 | 80 | 1,984 | 15,247 | 8× | **Theorem B** (enough forms) |
| `Data.heightPerRow_le` | 1 | 61 | 67 | 9,282 | **139×** | Level `N` pays excess of `m` lifts |
| `Data.abs_mainHeight_add_remainder_le` | 1 | 67 | 98 | 3,602 | 37× | Crude bound on `h_main` and `remainder` |
| `Data.remainder_eq` | 1 | 50 | 123 | 15,160 | **123×** | Prime-sum decomposition |
| `exists_data` | 1 | 27 | 223 | 69,022 | **310×** | Admissible `Data` exists for large `x` |
| `IsPolar.exists_window_sub_mul_le` | 1 | 12 | 130 | 36,779 | **283×** | Windowing lemma |
| `entireL_ne_zero_of_primeError_le` | 1 | 2 | 244 | 4,910 | 20× | Landau's lemma |
| `isPolar_primeError` | 2 | 1 | 242 | 35,849 | **148×** | Polarity of `primeError` |

---

## 4. Certified Modular Spine Slices (`CP-4`)

Outline encoded in [examples/grh-outline.sexp](../../examples/grh-outline.sexp):

| Milestone | Exports | Assumed interfaces (replaced by `axiom`) | Slice decls (of 204,579) | Slice size | Certification status |
|---|---|---|---:|---:|---|
| **`M-FINAL`** | `riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive` | `New.grh` | **61,863** (-70%) | 433 MB | **CERTIFIED** (`build/kc-native`, 74.07s, `0 rejected, 0 unknown`; `RiemannHypothesis` hash matches `Statements.lean` byte-for-byte; `New.grh` hash `c0bbb3656e3da4f51c1a5e3d2a7aa98ec71681f905728a172f463dbfd84e40b4`) |
| **`M-ENDGAME`** | `New.grh` | `star_inequality`, `exists_data`, `Data.remainder_eq`, `IsPolar.exists_window_sub_mul_le`, `entireL_ne_zero_of_primeError_le`, `isPolar_primeError` | **120,429** (-41%) | 1.2 GB | **CERTIFIED** (`build/kc-native`, 16,325.11s / 4h32m, `0 rejected, 0 unknown`; proves `theorem New.grh : (const DirichletLNonvanishingRightOfHalf)` matching `M-FINAL`'s assumed interface byte-for-byte; `STATEMENT_SHA256: 2deab46de20cfaa7a25334546dbbc901ccb6e7de73bf898b1331d447fad48276`) |
| **`M-UPPER`** | `Data.exists_family_covolumeSq_le` | `Data.short_forms`, `Data.enough_forms`, `Data.heightPerRow_le` | **144,575** (-29%) | 2.2 GB | Sliced |
| **`M-STAR`** | `star_inequality` | `Data.exists_family_covolumeSq_le`, `Data.integral_forms_long`, `Data.abs_mainHeight_add_remainder_le` | **191,297** (-6%) | 3.9 GB | Sliced *(reveals that `Data.rows`/`Data.covolumeSq` in the **types** of A/B/C pull in the adelic/automorphic definition tower even when proof bodies are cut!)* |

### Certified `M-ENDGAME` Interface Hashes (`build/grh-slices/M-ENDGAME-show.txt`)

Every interface assumed by `M-ENDGAME` to prove `New.grh` is pinned by a certified SHA-256 hash:

| Interface Axiom | Role | Certified Canonical `sha256` |
|---|---|---|
| `star_inequality` | Main inequality $m \cdot \text{rem} \le (\log b)^2 \cdot \text{budget}$ | `a79ca74e128e526d48b70a80a0421d79d5ab7f78130e8717c46909ffe5beb7c0` |
| `Data.remainder_eq` | Prime-sum decomposition of `Data.remainder` | `db73dc4ec99930085b369662f498c40ca1f277ca95941304723dcda5c93b6436` |
| `exists_data` | Admissible `Data` exists for all large $x$ | `7814e880551134cf12d59530e592e7cff379cb9574329bd0c032328a52f2ee9f` |
| `IsPolar.exists_window_sub_mul_le` | Windowing lemma for polar error functions | `eedaa2497d12509305c885b700494282e2ef83c311472b58d44bf83738ec82b2` |
| `isPolar_primeError` | Polarity of `primeError` | `acb3ea07015ce2d0f3afbb98279f3614a8804c275952190498b0f309d30a6d46` |
| `entireL_ne_zero_of_primeError_le` | Landau's lemma (non-vanishing from one-sided bound) | `3977ffabe044e4a3d93d3b1e4d9e25f50730f27b019c94f9b78513b036fcfda9` |

### Key Architectural Findings from Slicing, `opaque-slice` (`OP-1`), and GPU/C11 Dominator Analysis (`OP-6`)

- **`M-FINAL` decoupling & internal sub-bottlenecks (`OP-2` / `OP-6`):** `M-FINAL` completely decouples the 5 target theorems from all 142,716 declarations of `New.*` / `Lib.*` / automorphic machinery—only Mathlib's functional equation is needed once `New.grh` holds. Running `build/ndjson-fast bottlenecks` on `M-FINAL.ndjson` (0.37s) reveals its exact internal deduction chain: `New.zeros_on_line` (`DOM_SUBTREE = 8,889`, `FAN_IN = 1`) $\leftarrow$ `jacobiTheta₂_functional_equation` (`DOM_SUBTREE = 3,101`) + `LFunction_one_sub_eq_zero` (`DOM_SUBTREE = 3,048`).
- **Why `M-STAR` retains 191,297 declarations & what `OP-1` (`opaque-candidates`) uncovers:**
  Running `build/ndjson-fast opaque-candidates` across `M-STAR` (`star_inequality` with Theorems A, B, and C replaced by `axiom`s) uncovers two distinct structural couplings:
  1. `structure Data (P : Parameters)` is a kernel **`inductive` (`DK_IND`)**, not a `def`: its single constructor `Data.mk` carries 30+ field types that directly mention Mathlib's adelic, automorphic, and measure-theoretic types. Because an `inductive` constructor signature cannot be sealed `opaque` without rewriting the type of `Data` itself, sealing only GRH-namespace `def`s (`Data.*`, `Parameters.*`, `New.*`, `Lib.*`) barely moves the slice (`191,297` $\rightarrow$ `191,011` declarations).
  2. By contrast, sealing **all-namespace `def`s** (specifically Mathlib algebraic and analytic **typeclass instances** such as `Parameters.instFieldE`, `Real.instField`, `Complex.instField`, and ring/module/topology instances whose `def` *values* bundle dozens of proof fields!) drops the `M-STAR` reachability floor by **54,313 declarations** (`191,297` $\rightarrow$ `136,984`, **-28.4%**). In Lean 4's kernel export, typeclass instance `def` records act as "dependency hubs": a theorem statement mentioning `(Field E)` pulls in the entire constructive proof tower of the `Field` instance unless that instance `def` is sealed `opaque` (`OP-1`, paired with a certified provider slice proving the instance is inhabited).
- **Full-graph 204,579-declaration dominator tree & 93.3M-node GPU SoA verification (`OP-6`):**
  - `build/ndjson-fast bottlenecks build/grh-main.ndjson riemannHypothesis` computes the exact Cooper-Harvey-Kennedy dominator tree over all `204,570` reachable declarations in **3.35s** (after 20.2s load):
    - `New.grh`: `DOM_SUBTREE = 151,603` (`FAN_IN = 1`)
    - `eventually_primeError_le_rpow`: `DOM_SUBTREE = 130,102` (`FAN_IN = 1`)
    - `star_inequality`: `DOM_SUBTREE = 82,048` (`FAN_IN = 1`)
    - `sphericalCompat_of_odd`: `DOM_SUBTREE = 32,967` (`FAN_IN = 2`)
    - `sphericalCompat_of_split`: `DOM_SUBTREE = 32,684` (`FAN_IN = 1`)
    - `exists_rep_of_cuspidal_type`: `DOM_SUBTREE = 32,104` (`FAN_IN = 1`)
    - `Model.exists_galois_rep`: `DOM_SUBTREE = 14,028` (`FAN_IN = 1`)
    - `Data.integral_forms_long`: `DOM_SUBTREE = 8,028` (`FAN_IN = 1`)
    - `exists_isFitFamily`: `DOM_SUBTREE = 4,757` (`FAN_IN = 1`)
    - `Data.exists_family_covolumeSq_le`: `DOM_SUBTREE = 2,653` (`FAN_IN = 1`)
  - `build/l4l-gpu build/grh-main.ndjson --verify` (NVIDIA RTX 2000E Ada Generation, zero-dependency PTX over `libcuda.so.1`) parses all **93,313,595 expression nodes** into VRAM SoA arrays in **1.51s** (`3.2 GB/s`), computes bottom-up `bvar_range` and saturated `subtree_size` in **3.03s**, and verifies top-down wavefront expression reachability + constant extraction (Kernel 4) in **12.07ms** with **`expr_mismatches=0`, `const_mismatches=0`, `bvar_mismatches=0`**.
