# Product Spec: Certified Foundational Census, Badges & Cross-Assistant Portability Planner

Status: **Baseline CLI Shipped (`lean4lisp census`); Product Extensions Scoped** (2026-12-20).
Baseline Artifacts: [`meta/variant.lisp`](../meta/variant.lisp), [`scripts/build-variants.lisp`](../scripts/build-variants.lisp), [`scripts/census.py`](../scripts/census.py), [`doc/research/foundational-census.md`](../doc/research/foundational-census.md).

---

## 1. The Core Product Insight

Until now, foundational compatibility questions in Lean 4 ("Is this proof constructive?", "Does this theorem actually depend on UIP/`K`?", "Can this formalization be ported to Cubical Agda, HoTT, Rocq, or Dedukti?", "Does this proof rely on `R-NATOP` hardware evaluation axioms?") were answered either by:
- **Coarse `#print axioms`** (which is completely blind to **definitional rules** baked into conversion: `K`-like $\iota$-reduction, definitional proof irrelevance `C-PROOF-IRREL`, function/structure/unit $\eta$, and `R-NATOP` hardware evaluation over $\delta$-opaque `WellFounded.fix`), or
- **Folklore / guesswork** ("Lean uses proof irrelevance and `K`, so Lean libraries can't move to HoTT").

Lean4Lisp's parametric compiled kernel variants (`build/kc-variant-*`, generated from zero-TCB overlays on `kernel/*.kc`) turn foundational dependence into **fast, kernel-certified ground truth**—and our first sweep of Lean 4 `Init` (`58,547` declarations) immediately revealed a striking power-law structure:
- **52,673** declarations fail under `no-k-iota`, yet **only 7** are direct root `REJECTED [KERNEL-RULE]` failures (`52,666` are pure transitive fallout!).
- **6,041** declarations fail under `no-unit-eta`, yet **only 3** are direct root failures!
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
A root `REJECTED` declaration like `Eq.ndrec` or `And.casesOn` blocks tens of thousands of downstream declarations (`cascade_size`).
- [ ] **Chokepoint Dominator Attribution (`cascade_count` per root failure)**:
  - Using the `ndjson-fast` DAG / dominator engine (`OP-6`), attribute every `UNKNOWN [DEPENDENCY]` declaration in a variant run to its exact upstream `REJECTED [KERNEL-RULE]` root(s), ranking root chokepoints by how many blocked declarations would turn `ACCEPTED` if that single declaration were shimmed!
- [ ] **"What-If Axiom Shim" Simulator (`lean4lisp port-plan --profile {hott,rocq,constructive,pure-mltt} FILE.ndjson`)**:
  - Automatically rewrite the top-$k$ root-rejected definitions/theorems into interface `axiom`s (preserving their exact type SHA-256) and re-run `build/kc-variant-<v>` to certify **whether the rest of the library passes** once those $k$ shims are provided!
  - *(Why this is killer)*: Without What-If shimming, fixing root failure #1 (`Eq` / `And.casesOn`) might uncover hidden root failure #2 downstream that was previously masked as `UNKNOWN [DEPENDENCY]`. Iterative What-If shimming peels every layer automatically in seconds and outputs the **exact, complete, minimal shim interface** needed to port the proof!

### Phase 3: Additional High-Value Foundational Profiles in `meta/variant.lisp`
Extend `*standard-variants*` (`0 LOC` kernel TCB delta!) with three profiles requested by type theorists:
- [ ] **`no-impredicative-prop`** (forbid quantifying over `Sort u` with `u > 0` into `Prop` in `imax`, testing predicative MLTT / Agda portability).
- [ ] **`no-prop-singleton-elim`** (disable large elimination from `Prop` subsingletons like `Eq`/`Acc`/`True` into `Type`, pinpointing where `WellFounded.fix` and `Eq.rec` cross the `Prop -> Type` boundary!).
- [ ] **`no-quot-reduce`** (disable `R-QUOT` computational $\beta$-reduction on `Quot.lift`, testing whether quotients are used purely axiomatically via `Quot.ind`/`Quot.sound` vs. computationally—crucial for Rocq / Isabelle porting where quotients do not compute definitionally!).

### Phase 4: Standalone CI Action / Badge Generator (`lean4lisp-badge` GitHub Action)
- [ ] Ship a zero-SBCL container / binary release bundling `build/kc-interp`, `build/kc-native`, `build/kc-variant-*`, `build/ndjson-fast`, and `comprehension.py` + `census.py` so any Lean 4 repository can add one GitHub Actions step to publish:
  - Certified No-Trusted-Prelude verdict,
  - Certified Statement SHA-256 + Pollack spec-check (`OP-3`), and
  - Certified Foundational Portability Badges (`OP-7`).
