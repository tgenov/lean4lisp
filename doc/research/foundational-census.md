# Certified Foundational Census of Lean 4 (`OP-7`)

Status: **Complete & Reproducible (`make census` / `lean4lisp census`)** — 2026-12-20.
Tools: [`meta/variant.lisp`](../../meta/variant.lisp), [`scripts/build-variants.lisp`](../../scripts/build-variants.lisp), [`scripts/census.py`](../../scripts/census.py) (**0 LOC** added to `kernel/*.kc` or `src/kernel/`).
Machine-readable artifact: `build/census-report.json`.

---

## 1. Methodology & Compiled Parametric Kernel Variants

Rather than guessing foundational dependencies by scanning syntax trees, `lean4lisp` generates **6 standalone parametric KC kernel variants** via `meta/variant.lisp` and compiles each directly through [`scripts/kc-compile-c.lisp`](../../scripts/kc-compile-c.lisp) into a native C11 binary (`build/kc-variant-<name>`). Because no C fast-path in `kc/ref/interp.c` bypasses KC judgment predicates, every compiled variant binary faithfully enforces the exact modified calculus at `kc-native` throughput:

| Variant | Disabled KC Predicate(s) | Specification Rule | Control Fixture Verified |
|---|---|---|---|
| `no-proof-irrel` | `(proof-irrel? s a b) -> (False)` | `C-PROOF-IRREL` (§6.4) | `p1 = p2` for `p1 p2 : P : Prop` |
| `no-eta` | `(eta? s a b) -> (False)` | `C-ETA` (§6.3) | `(fun x => f x) = f` |
| `no-k-iota` | `(k-major s induct np major) -> major` | `R-IOTA-K` (§5.1) | `tutorial/099_ruleK.ndjson` (while accepting pure MLTT $J$-elim) |
| `no-struct-eta` | `(eta-struct? ...) -> (False)`, `(eta-major ... major) -> major` | `C-ETA-STRUCT` / `R-IOTA-ETA` | `tutorial/112_structEta.ndjson` |
| `no-unit-eta` | `(unit-like? s a b) -> (False)` | `C-UNIT` (§6.3) | `a = b` for `a b : MyUnit` |
| `no-natop` | `(natop-step ...) -> (None)` | `R-NATOP` (§5.3) | `Nat.mul 400 400 = 160000` (25k fuel) |
| `no-quot-reduce` | `(quot-step s env head rev-args) -> (None)` | `R-QUOT` (§5.1) | `Quot.lift f h (Quot.mk r a) = f a` |
| `no-impredicative-prop` | `infer-pi` `(IMax -> Max)`, predicative `check-kind`, `ctor-fields-for` `(level<= sl lvl)` | `T-PI` / `I-UNIV` | `(∀ P : Prop, P -> P) : Prop` |
| `no-prop-singleton-elim` | `infer-const` forbids 1-ctor `Prop` `RecK` at `l_elim != 0` | `I-ELIM` (§7.7) | `Eq.rec.{1, 1}` transport into `Nat` (while accepting `Eq.rec.{0, 1}`) |

Every variant passes positive pure Martin-Löf polymorphic control (`test/data/export/poly-id.ndjson`, `4/4 ACCEPTED`) and rejects its targeted negative control while baseline `build/kc-native` accepts all 6 controls.

Users can profile any theorem slice or Referee Packet directly via:
```sh
./build/lean4lisp census my-slice.ndjson -o my-profile.json
```

---

## 2. Certified Axiom Strata Across `init-prelude`, `O_LVL_2`, and Full `Init`

Measured via `--certify-export --jobs 16 --shelve-theorems` on `build/kc-native`:

| Corpus | Total Decls | Axiom-Free (`∅`) | `propext` Only | `propext + Quot.sound` | `+ Classical.choice` | Other (`sorryAx`) |Choice-Free Share |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`init-prelude`** | **1,840** | 1,828 (99.35%) | 0 (0.00%) | 5 (0.27%) | 6 (0.33%) | 1 (`sorryAx`) | **99.62%** |
| **`O_LVL_2`** (Lean4Lisp proof) | **4,207** | 2,103 (49.99%) | 1,116 (26.53%) | 669 (15.90%) | 319 (7.58%) | 0 | **92.42%** |
| **`Init`** (Lean `v4.36.0`) | **58,547** | 19,524 (33.35%) | 14,171 (24.20%) | 13,246 (22.62%) | 11,605 (19.82%) | 1 (`sorryAx`) | **80.18%** |

*(In `grh-compact`, top-level `riemannHypothesis` uses all 3 standard axioms `{propext, Quot.sound, Classical.choice}` and `0` non-standard axioms across `204,579` declarations.)*

---

## 3. Definitional Rule Census & Root Choke Points

For each variant, `rej` counts **direct root kernel rejections** (the exact declarations where the disabled rule is load-bearing), `dep` counts downstream declarations skipped solely because an upstream dependency failed, and `res` counts per-declaration fuel timeouts (`2,000,000` fuel cap on `no-natop` and `Init` variants):

### A. `init-prelude` (`1,840` declarations)

| Variant | Accepted | Direct Root `REJECTED` (`rej`) | Transitive (`dep`) | Fuel (`res`) | Exact Root Choke-Point Declarations |
|---|---:|---:|---:|---:|---|
| **`no-unit-eta`** | **1,840 (100.00%)** | **0** | 0 | 0 | *(none)* |
| **`no-eta`** | **1,836 (99.78%)** | **1** | 3 | 0 | `funext` *(sole direct user in entire prelude!)* |
| **`no-struct-eta`** | **1,786 (97.07%)** | **4** | 50 | 0 | `BitVec.decEq._proof_1`, `ULift.up_down`, `PULift.up_down`, `PLift.up_down` |
| **`no-natop`** | **1,767 (96.03%)** | **22** | 43 | 8 | `Lean.Name.hasMacroScopes._f`, `_private.Init.Prelude.0.Lean.assembleParts._f`, `Lean.MacroScopesView.review`, `Lean.numLitKind`, … *(plus fuel on `isValidChar_UInt32`)* |
| **`no-proof-irrel`** | **1,383 (75.16%)** | **3** | 454 | 0 | `And.casesOn`, `Fin.eq_of_val_eq`, `Char.ext` |
| **`no-k-iota`** | **849 (46.14%)** | **4** | 987 | 0 | `Eq`, `HEq`, `True`, `Quot` *(via `Eq` prereq)* |

### B. `O_LVL_2` (`4,207` declarations — Lean4Lisp's self-verified level soundness proof)

| Variant | Accepted | Direct Root `REJECTED` (`rej`) | Transitive (`dep`) | Fuel (`res`) | First Root Choke Points |
|---|---:|---:|---:|---:|---|
| **`no-unit-eta`** | **4,207 (100.00%)** | **0** | 0 | 0 | *(none)* |
| **`no-struct-eta`** | **3,796 (90.23%)** | **12** | 399 | 0 | `BitVec.decEq._proof_1`, `ULift.up_down`, … |
| **`no-natop`** | **3,196 (75.97%)** | **113** | 889 | 9 | `Lean.Name.hasMacroScopes._f`, … |
| **`no-eta`** | **3,191 (75.85%)** | **8** | 1,008 | 0 | `funext`, … |
| **`no-proof-irrel`** | **2,321 (55.17%)** | **26** | 1,860 | 0 | `And.casesOn`, `dite_eq_left`, `dite_eq_right`, `Classical.em`, `instSubsingletonDecidable`, … |
| **`no-k-iota`** | **893 (21.23%)** | **4** | 3,310 | 0 | `Eq`, `HEq`, `True`, `Quot` |

### C. Full Lean 4 `Init` (`58,547` declarations, `v4.36.0`)

| Variant | Accepted | Direct Root `REJECTED` (`rej`) | Transitive (`dep`) | Fuel (`res`) | First Root Choke Points |
|---|---:|---:|---:|---:|---|
| **`no-unit-eta`** | **52,401 (89.50%)** | **3** | 6,038 | 105 | Only **3** direct rejections in all 58,547 declarations! |
| **`no-struct-eta`** | **44,754 (76.44%)** | **428** | 13,270 | 95 | `WellFounded.extrinsicFix₂`, `Std.IterM.Step.toPure._proof_1`, `Array.toArray_toList`, … |
| **`no-eta`** | **33,014 (56.39%)** | **77** | 25,454 | 2 | `funext`, `Std.Iterators.Finite.of_finitenessRelation`, `Std.le_trans`, … |
| **`no-natop`** | **32,941 (56.26%)** | **804** | 24,513 | 289 | `String.instInhabited`, `LawfulGetElem.getElem?_def._autoParam`, `LawfulMonad.mk'._auto_1`, … |
| **`no-proof-irrel`** | **20,889 (35.68%)** | **266** | 37,353 | 39 | `And.casesOn`, … |
| **`no-k-iota`** | **5,874 (10.03%)** | **7** | 52,666 | 0 | `Eq`, `HEq`, `True`, `Quot`, `Std.LeftIdentity`, `Std.RightIdentity`, `Lean.Meta.CheckTactic.CheckGoalType` |

---

## 4. Actionable Findings & Architectural Consequences

1. **`R-NATOP` extends closed definitional equality on `WellFounded.fix` operations (justifying `NATOP-VALID` + `OP-9`):**
   Disabling `natop-step` produces **804 hard `REJECTED [KERNEL-RULE]` failures** across `Init` (and 22 in `init-prelude`, starting at `Lean.Name.hasMacroScopes._f`), not merely fuel exhaustion. In Lean 4 `v4.36.0`, `Nat.div`, `Nat.mod`, `Nat.gcd`, and `Nat.bitwise` are defined via `WellFounded.fix` whose accessibility proofs contain `theorem` (`ThmK`) lemmas. Because Lean 4's kernel never $\delta$-unfolds `theorem` bodies, closed expressions like `10 / 2` get stuck on opaque proof terms without `R-NATOP`. Consequently:
   - Every Lean 4 checker *must* implement all 14 `R-NATOP` hooks (simplifying `kernel/literal.kc` to `add`/`mul` alone would reject `Init`).
   - Because `R-NATOP` adds closed equations beyond pure $\delta\beta\iota$-reduction, accelerating `Nat.*` by name without `NATOP-VALID` allows zero-axiom proofs of `False`—as demonstrated empirically by [`test/data/no-trusted-prelude/`](../../test/data/no-trusted-prelude/README.md) (`OP-9`), where `leanchecker --from-export` (`v4.36.0`) erroneously accepts 11 forged-`Nat.*` zero-axiom `False` proofs that `lean4lisp` rejects.
2. **HoTT / Rocq / Agda / Dedukti translation choke points are tiny and explicit:**
   Across all `58,547` declarations of `Init`, `K`-like elimination (`I-K`) is claimed by only **7** inductive blocks (`Eq`, `HEq`, `True`, `Std.LeftIdentity`, `Std.RightIdentity`, `Lean.Meta.CheckTactic.CheckGoalType`, plus `Quot` via `Eq`), unit $\eta$ (`C-UNIT`) is used directly in only **3** declarations, and function $\eta$ (`C-ETA`) is used directly in only **77** declarations (`funext` alone in `init-prelude`). External proof translators can target these exact `root_chokepoints` emitted by `lean4lisp census`.
3. **Avoids premature `C-UNIT` removal:**
   While `no-unit-eta` shows `0` rejections on `init-prelude` (`1,840` decls) and `O_LVL_2` (`4,207` decls), full `Init` uncovers `3` load-bearing uses cascading to `6,038` dependents—confirming `unit-like?` in `kernel/defeq.kc` must remain in the kernel.

---

## 5. Multi-Round What-If Shim Surgery (`ndjson-fast port-plan`, Product Phase 2)

Refining `no-k-iota` in [`meta/variant.lisp`](../../meta/variant.lisp) from `(k-like? blk) -> (False)` (which rejected `Eq`'s exported `"k": true` JSON claim header before any proof term ran) to `(k-major s induct np major) -> major` (disabling `R-IOTA-K` reduction on non-constructor majors while preserving HoTT-valid Martin-Löf $J$-elimination on `Eq.refl`), and running the pure C11 iterative shim planner (`./build/ndjson-fast port-plan`, [`scripts/ndjson-fast.c`](../../scripts/ndjson-fast.c)) across all `1,840` declarations of `init-prelude.ndjson` yields certified portability slices in seconds:

| Target Profile | Initial Decls | Ported Decls Certified | Peeling Rounds | Total Shims | Exact Minimal Interface Shims Discovered |
|---|---:|---:|---:|---:|---|
| **`no-k-iota`** | 1,840 | **1,840 (100.00%)** | 2 | **1** | `eq_of_heq` *(sole `R-IOTA-K` root in `Init.Prelude`, unblocking 730 dependents!)* |
| **`constructive`** | 1,840 | **1,838 (99.89%)** | 1 | **1** | `Classical.ofNonempty` *(severs `Classical.choice`)* |
| **`hott`** (`profile-hott`) | 1,840 | **1,837 (99.84%)** | 4 | **8** | R0: `funext` (`Quot.sound`), `Classical.ofNonempty` (`Classical.choice`); R1: `eq_of_heq` (`R-IOTA-K`), `And.casesOn` (`C-PROOF-IRREL`); R2: `Nat.modCore_lt`, `Fin.eq_of_val_eq`, `Char.ext` (`C-PROOF-IRREL`); R3: `String.decEq` (`C-PROOF-IRREL`) |
| **`rocq`** (`profile-rocq`) | 1,840 | **1,838 (99.89%)** | 4 | **9** | Same 8 declarations (`funext` failing `R-QUOT` on Round 1 instead of Round 0) **+ `True.casesOn`** *(3-way joint redundancy: only fails when `C-PROOF-IRREL`, `R-IOTA-K`, and `C-UNIT` are all disabled simultaneously!)* |
| **`no-quot-reduce`** | 1,840 | **1,840 (100.00%)** | 2 | **1** | `funext` *(sole direct computational `R-QUOT` user in `Init.Prelude`, blocking 3 dependents)* |
| **`no-prop-singleton-elim`** | 1,840 | **1,840 (100.00%)** | 5 | **33** | R1 (8): `Eq.ndrec`, `cast`, `Eq.casesOn`, `Eq.recOn`, `HEq.casesOn`, `HEq.recOn`, `instTransEq`, `instTransEq_1`; R2 (1): `eq_of_heq` (`+707` decls!); R3–R4 (24): `Lean.{ParserDescr,Syntax,Name,SourceInfo}.*.noConfusion` |
