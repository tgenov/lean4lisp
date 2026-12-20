# Product Spec: Certified Foundational Census, Badges & Cross-Assistant Portability Planner

Status: **All 4 Phases Shipped (`lean4lisp census`, pure C11 `ndjson-fast port-plan` & `ndjson-fast badge`, 13 compiled KC variants, `action.yml` CI Action)** (2026-12-20).
Baseline Artifacts: [`meta/variant.lisp`](../meta/variant.lisp), [`scripts/build-variants.lisp`](../scripts/build-variants.lisp), [`scripts/ndjson-fast.c`](../scripts/ndjson-fast.c), [`scripts/census.py`](../scripts/census.py), [`scripts/test-port-plan.py`](../scripts/test-port-plan.py), [`action.yml`](../action.yml), [`doc/research/foundational-census.md`](../doc/research/foundational-census.md).

---

## 1. The Core Product Insight

Until now, foundational compatibility questions in Lean 4 ("Is this proof constructive?", "Does this theorem actually depend on UIP/`K`?", "Can this formalization be ported to Cubical Agda, HoTT, Rocq, or Dedukti?", "Does this proof rely on `R-NATOP` hardware evaluation axioms?") were answered either by:
- **Coarse `#print axioms`** (which is completely blind to **definitional rules** baked into conversion: `K`-like $\iota$-reduction, definitional proof irrelevance `C-PROOF-IRREL`, function/structure/unit $\eta$, and `R-NATOP` hardware evaluation over $\delta$-opaque `WellFounded.fix`), or
- **Folklore / guesswork** ("Lean uses proof irrelevance and `K`, so Lean libraries can't move to HoTT").

Lean4Lisp's parametric compiled kernel variants (`build/kc-variant-*`, generated from zero-TCB overlays on `kernel/*.kc`) turn foundational dependence into **fast, kernel-certified ground truth**—and our 9-variant C11 sweep of Lean 4 `Init` (`58,547` declarations) immediately revealed a striking power-law structure:
- **41,036** declarations fail under `no-k-iota` (`R-IOTA-K`, preserving Martin-Löf $J$-elimination), yet **only 2 (`eq_of_heq` and `cast_eq`)** are direct root `REJECTED [KERNEL-RULE]` failures (`41,034` are pure transitive fallout!).
- **6,400** declarations fail under `no-unit-eta`, yet **only 3** are direct root failures!
- **24,738** declarations fail under `no-quot-reduce` (`R-QUOT`), yet **only 8** are direct root failures!
- **46,599** declarations fail under `no-prop-singleton-elim` (`Prop -> Type`), yet **only 22** are direct root failures (exclusively `Eq`/`HEq` transport & `Acc`/`WellFounded.fixF` recursion)!
- **25,531** declarations fail under `no-eta`, yet **only 77** are direct root failures!
- **804** declarations fail with hard type errors under `no-natop` because `Nat.div`/`mod`/`gcd`/bitwise rely on `R-NATOP` across $\delta$-opaque `ThmK` accessibility proofs.

**Product Thesis:** Don't just tell a mathematician or proof engineer *whether* a 50,000-declaration slice fails `no-k-iota` or `no-proof-irrel`—give them:
1. **Cryptographically Verifiable Foundational Badges** embedded directly into every theorem certificate and `OP-2` Referee Packet, and
2. **An Automated Portability Surgery Plan (`lean4lisp port-plan`)** combining `census` (`OP-7`) + `opaque-slice` (`OP-1`) to sever non-portable implementation bodies and isolate the exact 1–15 root declarations that need shims or constructive replacements.

---

## 2. Target Users & Concrete Use Cases

| User Segment | Pain Point Today | What This Product Delivers |
|---|---|---|
| **Univalent / HoTT & Constructive Math Researchers** (e.g. `univalent-symbolic-computation`, Cubical Agda, HoTT-Lean) | Want to reuse algebraic/combinatorial/number-theoretic slices of Lean 4 / Mathlib without silently importing UIP (`K`) or `Classical.choice` | `lean4lisp census --target <thm>` + `port-plan --profile hott`: prunes `K`-using helper bodies via `opaque-slice` and lists the exact remaining root `K` / `proof-irrel` chokepoints |
| **Cross-System Proof Translators** (Dedukti / Lambdapi, Lean $\rightarrow$ Rocq, Lean $\rightarrow$ Isabelle/HOL) | Translators crash 40,000 declarations deep when hitting `C-ETA-STRUCT`, `C-UNIT`, `K`-iota, or `R-NATOP` over opaque `WellFounded.fix` | Exact per-declaration foundational rule matrix (`--certify-export` TSV across all 6 variants) telling the translator *which* encoding is required per module—avoiding heavy encodings on the 76% of declarations that don't use `C-ETA-STRUCT` |
| **Journal Editors & Formalized-Paper Authors** | `#print axioms` says "no axioms" or "`propext`, `Quot.sound`", hiding whether a "constructive" or "elementary" proof secretly used kernel `R-NATOP` reflection or impredicative `Prop` eliminations | Embeds a machine-verifiable **Foundational Scorecard** in `REFEREE.md` & `manifest.json` (`OP-2` Referee Packets) |

---

## 3. Product Roadmap & Concrete Deliverables

### Phase 1: Target-Scoped `census` + `opaque-slice` Integration (`lean4lisp census --target NAME`)
Right now `lean4lisp census FILE.ndjson` sweeps the whole export file. Combine `CP-2` (`slice`), `OP-1` (`opaque-slice`), and `OP-7` (`census`):
- [x] **`lean4lisp census FILE.ndjson --target THM [--opaque-prune]`**:
  1. Slices `FILE.ndjson` down to `THM`'s transitive cone first (`204k -> 3k` decls, running in `< 1s`).
  2. Compares foundational badges **before** vs **after** `opaque-slice` (`opaque_prune_comparison.badges_unlocked` in JSON output): seals non-unfolded definitions via conservative two-slice provider verification (`OP-1`) to reveal whether `THM`'s *actual mathematical argument* is `axiom-free` / `K`-free / `natop`-free vs. merely importing a foundational rule through dead definitional baggage.
- [x] **Embed Foundational Badges into `lean4lisp referee-packet` (`OP-2`)**:
  - Added `--with-census` to `referee-packet` so each milestone in `REFEREE.md` and `manifest.json` automatically displays its certified 8-badge foundational profile (`axiom-free`, `choice-free`, `hott-k-free`, `proof-irrel-free`, `fun-eta-free`, `struct-eta-free`, `unit-eta-free`, `natop-free`) plus any root chokepoints in that milestone.

### Phase 2: Chokepoint Impact Ranking & Automated Shim Surgery (`lean4lisp port-plan`)
A root `REJECTED` declaration like `eq_of_heq` or `And.casesOn` blocks hundreds to tens of thousands of downstream declarations (`cascade_size`).
- [x] **Pure C11 Chokepoint Dominator Attribution (`ndjson-fast port-plan`, zero Python runtime dependency)**:
  - Implemented directly inside [`scripts/ndjson-fast.c`](../scripts/ndjson-fast.c) (`0 LOC` Soundness TCB delta; compiles under `-std=c11 -O3 -Wall -Wextra -Werror`) and wired directly to `lean4lisp port-plan` in [`src/shell/cli.lisp`](../src/shell/cli.lisp) and `bin/l4l-port-plan` in [`scripts/package-certifier.py`](../scripts/package-certifier.py) (`4.19 MiB` standalone bundle, self-tested with `python3`, `sbcl`, `lean`, and `cc` absent from `PATH`).
  - Uses 64-bit word bitset post-order DAG propagation (`compute_dag_cascade_c`) + shortest-path BFS from `--target` to compute `total_cascade_count`, `exclusive_unblock_count` (single-root dominator unblocks), and `path_from_target` on every round, plus optional Step 0 Cooper-Harvey-Kennedy `--opaque-prune` conservative two-slice sealing in pure C11.
- [x] **"What-If Axiom Shim" Simulator (`ndjson-fast port-plan --profile {hott,rocq,constructive,pure-mltt,no-*} FILE.ndjson`)**:
  - Performs Round-0 forbidden-axiom boundary surgery (severing `Classical.choice`, `propext`, `Quot.sound`, or non-standard axioms by shimming body-only entry-point lemmas), iterative conversion layer peeling over compiled `build/kc-variant-*` C11 kernels (`profile-hott`, `profile-rocq`, `profile-pure-mltt`, and all 7 single-rule `no-*` variants), adversarial self-axiomatization honesty guarding (`TARGET_BODY_NEEDS_REWRITE`, `exit 2`), `TYPE_SHA256` / `STATEMENT_SHA256` pinning, and final dual certification on both the target-profile kernel and canonical `kc-native`.
  - **Empirical Discovery on Lean 4 `Init.Prelude` (`1,840` declarations)**:
    - Refining `no-k-iota` in [`meta/variant.lisp`](../meta/variant.lisp) from `(k-like? blk) -> (False)` (which rejected `Eq`'s `"k": true` JSON claim header) to `(k-major s induct np major) -> major` (disabling `R-IOTA-K` reduction while preserving HoTT-valid Martin-Löf $J$-elimination on `Eq.refl`) revealed that **1 single theorem shim (`eq_of_heq`)** unblocks all **730** blocked declarations (`1,840 / 1,840` accepted under `no-k-iota` in `3.15s`)!
    - Under `--profile hott`, **8 shims across 4 peeling rounds** (`funext`, `Classical.ofNonempty` $\rightarrow$ `eq_of_heq`, `And.casesOn` $\rightarrow$ `Nat.modCore_lt`, `Fin.eq_of_val_eq`, `Char.ext` $\rightarrow$ `String.decEq`) certify **`1,837 / 1,837` declarations (`99.57%`)** on `profile-hott` (`10.99s`).
    - Under `--profile rocq`, **9 shims across 4 peeling rounds** certify **`1,838 / 1,838` declarations (`99.51%`)** on `profile-rocq` (`15.42s`), uncovering a 3-way kernel rule redundancy in `True.casesOn` (`C-PROOF-IRREL ∨ R-IOTA-K ∨ C-UNIT`).

### Phase 3: Additional High-Value Foundational Profiles in `meta/variant.lisp`
Extend `*standard-variants*` (`0 LOC` kernel TCB delta!) with three profiles requested by type theorists:
- [x] **`no-impredicative-prop`** (`infer-pi` `(IMax u v) -> (Max u v)` + predicative `check-kind` + `ctor-fields-for` `(level<= sl lvl)` in [`meta/variant.lisp`](../meta/variant.lisp); also bundled into composite **`--profile agda`** in `ndjson-fast port-plan`! On `Init.Prelude`, `892 / 1,840` (`48.48%`) declarations are already predicative out of the box, with `101` direct impredicative roots).
- [x] **`no-prop-singleton-elim`** (disable large elimination from 1-constructor `Prop` subsingletons `Eq`/`HEq`/`Acc`/`True`/`And` into non-`Prop` `Sort u` while preserving `Prop -> Prop` elimination and 0-constructor `False.rec` ex-falso elimination! On `Init.Prelude`, `1,037 / 1,840` (`56.36%`) pass directly with only **8** Round-1 root rejections (`Eq.ndrec`, `cast`, `Eq.casesOn`, `Eq.recOn`, `HEq.casesOn`, `HEq.recOn`, `instTransEq`, `instTransEq_1`), and peeling **33 shims** (`9` equality-transport combinators + `24` `Lean.*.noConfusion` discriminators) certifies **`1,840 / 1,840` (`100%`)** without `Prop -> Type` singleton elimination!).
- [x] **`no-quot-reduce`** (disable `R-QUOT` computational $\beta$-reduction on `Quot.lift` via `("quot-step" "(None)")` in [`meta/variant.lisp`](../meta/variant.lisp); on `Init.Prelude`, **`1,836 / 1,840` (`99.78%`)** pass directly with `funext` as the sole root rejection).

### Phase 4: Standalone CI Action / Badge Generator (`lean4lisp-badge` GitHub Action)
- [x] **Pure C11 `ndjson-fast badge` (`lean4lisp badge` / `bin/l4l-badge`) + Root Composite GitHub Action [`action.yml`](../action.yml)**:
  - Implemented `ndjson-fast badge` in pure C11 inside [`scripts/ndjson-fast.c`](../scripts/ndjson-fast.c) (`7.84s` for all 10 parallel kernel sweeps across `Init.Prelude`), emitting `scorecard.json`, `BADGES.md`, and 6 standalone SVG badges (`kernel.svg`, `axioms.svg`, `hott.svg`, `rocq.svg`, `agda.svg`, `large-elim.svg`) with zero network calls or Python runtime dependency:
    - Certified No-Trusted-Prelude verdict (`--strict-names` + `--no-axioms` / `--allow-standard-axioms` / `--allow-axioms`),
    - Certified `STATEMENT_SHA256` / `TYPE_SHA256` Pollack spoof protection (`--expect-statement-sha256`, plus optional `OP-3` `check-spec` probes in `action.yml`), and
    - Certified 11-property + 3-assistant (`hott_ready`, `rocq_ready`, `agda_ready`) Foundational Portability Badges (`5.27 MiB` standalone 16-binary `dist/` tarball self-tested in [`scripts/package-certifier.py`](../scripts/package-certifier.py) with `python3`, `sbcl`, `lean`, and `cc` absent from `PATH`).
