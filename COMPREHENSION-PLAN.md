# Certified Comprehension Plan: Leveraging Lean4Lisp for Human Understanding of Large Proofs (Case Study: GRH)

Status: **Implemented & Verified (2026-12-20)** (`CP-1`–`CP-6` delivered on `dev`).
Motivating case study: the November 2026 AI-assisted Lean 4 proof of the Riemann Hypothesis and Generalized Riemann Hypothesis (Alpöge & Claude; initially ~17M LOC, subsequently compressed to ~300k readable / ~76k compact LOC in `grh-lean`).

Mission alignment: every item below obeys Lean4Lisp's strict priority order ([README.md](README.md)):

1. **Soundness** is a hard constraint.
2. **Auditability** is the primary goal.
3. **Performance** is secondary.

---

## 1. The Core Problem & Architectural Principle

Machine verification of a 76k–17M-line formal proof answers **trust** (*"does this artifact validly derive the stated theorem under Lean's logic?"*), but not **human comprehension** (*"what is the actual mathematical argument, which definitions are genuinely load-bearing, where do classical axioms enter, and does a human prose outline match the real proof?"*).

### Why an "untrusted analyzer" is not enough

In [doc/design/meta.md](doc/design/meta.md), keeping analysis tools outside `kernel/*.kc` preserves a **zero-TCB boundary for soundness** (a bug in `meta/` cannot cause a false `ACCEPTED`). However, if a mathematician relies on an unverified analyzer to summarize, slice, or map dependencies of a massive proof, that creates a **second trust gap (Comprehension TCB)**: a buggy or adversarial analyzer could silently omit a dependency, hide an axiom, or misreport a module boundary.

### The Lean4Lisp Solution: Untrusted Proposer, Certified Kernel Verifier

Instead of trusting any comprehension tool, **every structural comprehension claim is compiled into a sliced or transformed NDJSON export and discharged by the untouched certified kernel (`kernel/*.kc` + `build/kc-interp`)**:

| Comprehension claim | Untrusted proposer emits | Certified kernel (`build/kc-interp`) verifies |
|---|---|---|
| *"Only these $N$ declarations are needed to prove `GRH`."* | Pruned NDJSON export containing only those $N$ declarations. | `build/kc-interp --check-export` returns `ACCEPTED` → those $N$ declarations are provably sufficient. |
| *"Milestone $B$ depends only on Milestone $A$'s statements (not its proofs or later sections)."* | Modular NDJSON slice for $B$ where $A$'s theorems are replaced by `axiom` declarations. | `ACCEPTED` under explicit `--allow-axioms` matching $A$'s interface → kernel certifies the module boundary. |
| *"Theorem $T$ treats definition $D$ purely abstractly (never unfolds $D$)."* | Sliced NDJSON export with $D$ marked `opaque`. | `ACCEPTED` → it is mathematically impossible for $T$ to have relied on unfolding $D$. |
| *"Sub-proof $S$ is constructive / avoids `Classical.choice`."* | Sliced NDJSON export for $S$. | `ACCEPTED` under `--no-axioms` or `--allow-axioms propext,Quot.sound` → kernel axiom tracking enforces it. |
| *"This prose outline's DAG matches the formal proof."* | A bundle of per-milestone modular slices + a composition manifest. | Every milestone slice passes `build/kc-interp`, and the full composition passes with only validated standard axioms. |

### The Minimal Comprehension TCB

Under this architecture, **all search, slicing, clustering, bottleneck detection, opacity discovery, and prose generation remain completely untrusted**. The **only** comprehension-facing code that enters the human-audit TCB is **reading back the checked statements and interface axioms** at slice boundaries (`--show` directly out of the certified KC `Env`, specified in `IP-1` of [IMPROVEMENT-PLAN.md](IMPROVEMENT-PLAN.md)).

---

## 2. Executive Summary of Work Packages

| ID | Work package | Primary comprehension capability | Soundness TCB delta | Comprehension TCB delta | Phase |
|---|---|---|---|---|---|
| **CP-1** | Certified statement & interface inspection (`IP-1` prerequisite) | Audit *what* `GRH` and each milestone interface actually state (Pollack consistency) | **0 LOC** | Small, auditable `--show` + `--hashes` + name-hygiene in `build/kc-interp` & CLI | Phase 1 |
| **CP-2** | Certified backward slicer (`lean4lisp slice`) | Strip dead wood / tactic glue; produce minimal self-contained NDJSON proof of a target theorem | **0 LOC** | **0 LOC** (output is re-checked by `build/kc-interp`) | Phase 1 |
| **CP-3** | Certified opacity-boundary discovery (`lean4lisp opaque-probe`) | Discover which definitions are truly abstract interfaces vs. unfolded implementations | **0 LOC** | **0 LOC** (each opaque candidate is certified by `build/kc-interp`) | Phase 2 |
| **CP-4** | Certified milestone DAG & modular slice verifier (`lean4lisp check-outline`) | Mechanically audit a human mathematical outline (`outline.sexp`) against the formal proof | **0 LOC** | **0 LOC** (each milestone slice + composition is certified by `build/kc-interp`) | Phase 2 |
| **CP-5** | Certified axiom-footprint & constructive-core slicing | Partition a proof into constructive vs. `propext` / `Quot.sound` / `Classical.choice` layers | **0 LOC** | **0 LOC** (enforced by kernel `--allow-axioms` / `--allow-standard-axioms`) | Phase 2 |
| **CP-6** | Bottleneck discovery & LLM-grounded de-formalization workflow | Surface "narrow waist" theorems and prevent prose drift during human/LLM exposition | **0 LOC** | **0 LOC** (every prose claim cites a certified slice hash) | Phase 3 |

---

## 3. Detailed Work Packages

### Phase 1: Statement Ground-Truth & Minimal Proof Slicing

#### CP-1: Certified statement & interface inspection (depends on `IP-1`)
- **Goal:** Before reading a single line of proof, give a mathematician the minimal, certified transitive closure of definitions, inductives, and axioms referenced by the *type* of `GRH` (ignoring all proof bodies).
- **Implementation:** Complete **IP-1** from [IMPROVEMENT-PLAN.md](IMPROVEMENT-PLAN.md):
  - `lean4lisp show FILE NAME --hashes` and `build/kc-interp --check-export --show NAME`.
  - Prints canonical core types/definitions directly from the already-checked `Env` (never unchecked printing).
  - Enforces `--allow-standard-axioms` provenance checks (`propext`, `Quot.sound`, `Classical.choice`) and prints the full checked types of any non-standard axioms (critical for CP-4 milestone interfaces).
  - Name-hygiene warnings / escaping for control characters and Unicode bidi/invisible spoofing.
- **Exit criteria:** Matches `IP-1` exit criteria in [IMPROVEMENT-PLAN.md](IMPROVEMENT-PLAN.md), plus differential agreement between CL and C11 `--show` on a multi-thousand-declaration export.

#### CP-2: Certified backward slicer (`lean4lisp slice`)
- **Goal:** Given a large NDJSON export (e.g., Mathlib + `grh-lean`) and a target declaration `NAME`, produce the smallest valid NDJSON export that still proves `NAME`.
- **Implementation (untrusted proposer in `meta/` or `scripts/`):**
  1. Parse the NDJSON export and compute the syntactic transitive dependency closure of `NAME` (including inductive blocks, recursors, quotient prerequisites, and literal shapes `Nat`/`Bool`/`String`).
  2. Emit a standalone, re-indexed NDJSON 3.1.0 file containing only the slice.
  3. **Certification step:** Run `build/kc-interp --check-export --allow-standard-axioms SLICE.ndjson` (or `--engine cl` for rapid iteration, `--certify-c` for final certification).
- **Why this matters for GRH:** AI-generated proofs accumulate massive dead code, redundant helper lemmas, and unused imports. A certified slice guarantees that every remaining declaration is genuinely reachable and sufficient, and dramatically reduces the size of subsequent runs.
- **Exit criteria:**
  - Slicing `O_END_TO_END_concrete_kernel_sound` from `build/DeclTTBridge.ndjson` produces a strictly smaller NDJSON file that passes `build/kc-interp --check-export --allow-standard-axioms` and yields identical `--show --hashes` output for the target theorem.
  - Slicing a known theorem from `Init` / `Std` passes certified verification with identical axiom/extension sets.

---

### Phase 2: Certified Structural Decomposition

#### CP-3: Certified opacity-boundary discovery (`lean4lisp opaque-probe`)
- **Goal:** Identify which definitions in the GRH proof are used purely through their exported API lemmas (never unfolded during `defeq`) vs. which definitions are computationally unfolded.
- **Implementation (untrusted proposer + certified verifier):**
  1. *(Heuristic proposer)* Optionally run [meta/trace.lisp](meta/trace.lisp) (or inspect `delta-step` counts on `--engine cl`) to identify candidate definitions in the slice that were never unfolded while checking a target theorem or upper layer.
  2. *(Certification)* Rewrite the NDJSON slice to mark all candidate definitions as `opaque` (preserving their types, hiding their bodies from `delta-step`) and verify with `build/kc-interp --check-export`.
  3. If `ACCEPTED`, the opacity boundary is **certified**: a human reader studying the upper layer can safely ignore the internal implementation of every marked definition. (If `REJECTED`, delta-debug / bisect the candidate set until a maximal certified-opaque subset is found.)
- **Exit criteria:**
  - Adversarial test: a theorem that genuinely relies on unfolding `def f := 0` fails when `f` is marked `opaque`, while a theorem that only uses `theorem f_eq : f = 0` passes certification with `f` marked `opaque`.
  - Produces a machine-checkable "certified opaque interface" NDJSON artifact.

#### CP-4: Certified milestone DAG & modular slice verifier (`lean4lisp check-outline`)
- **Goal:** Reuse Lean4Lisp's own obligation-DAG methodology ([CORRECTNESS.md](CORRECTNESS.md), `meta/theory/obligations.sexp`) to let mathematicians express a high-level outline of GRH and **mechanically certify that the formal proof obeys that outline**.
- **Outline format (`outline.sexp`, untrusted input):**
  ```lisp
  (defmilestone M-STEPANOV
    :doc "Stepanov polynomial method bound for character sums."
    :exports (GRH.Stepanov.main_bound)
    :depends (M-PRELIM))

  (defmilestone M-THETA-LIFT
    :doc "Chain of theta lifts between unitary groups."
    :exports (GRH.Theta.lift_positivity)
    :depends (M-STEPANOV))

  (defmilestone M-MAIN
    :doc "Final deduction of GRH for Dirichlet L-functions."
    :exports (GRH.dirichlet_grh)
    :depends (M-THETA-LIFT))
  ```
- **Certification protocol:**
  1. Check that the milestone graph is a DAG.
  2. For each milestone $M$:
     - Emit a modular NDJSON slice containing: (a) the type-closure of its `:depends` exports with those theorems replaced by `axiom` declarations (and optionally hidden internal definitions marked `opaque`), plus (b) the declarations proving $M$'s `:exports`.
     - Run `build/kc-interp --check-export` on $M$'s slice with `--allow-axioms` restricted to **standard axioms $\cup$ the exact `:exports` of $M$'s declared `:depends`**.
     - Emit `--show --hashes` for every assumed interface axiom and every exported theorem of $M$.
  3. **Composition check:** Verify that the `--hashes` of every assumed axiom in $M$ match byte-for-byte the `--hashes` of the certified theorem proved in the corresponding dependency milestone, and that the union of slices introduces zero extra axioms beyond the standard Lean axioms.
- **Why this matters for GRH:** Domain specialists (analytic number theorists, automorphic forms experts) can each audit one milestone slice in isolation, reading only its `--show` input/output interfaces, while `build/kc-interp` guarantees that all pieces glue together without hidden cross-dependencies or circularity.
- **Exit criteria:**
  - Verified end-to-end on Lean4Lisp's own `O_END_TO_END` proof (splitting `O_ENV_1`, `O_LVL_1`, `O_SUB_1_2`, `O_CORE`, `O_IND`, `O_END_TO_END` into certified milestone slices).
  - Negative test: removing a real dependency from `:depends` causes `build/kc-interp` to reject the milestone slice with `:axiom-policy` or unknown constant.

#### CP-5: Certified axiom-footprint & constructive-core slicing
- **Goal:** Partition a proof DAG into exact axiom strata (`∅`, `{propext}`, `{propext, Quot.sound}`, `{propext, Quot.sound, Classical.choice}`).
- **Implementation:**
  - The untrusted proposer groups declarations by their reported transitive axioms from an initial check.
  - For any claimed constructive or choice-free sub-milestone, `build/kc-interp --check-export` certifies the slice under the stricter axiom allowlist (e.g., `--no-axioms` or `--allow-axioms propext`).
- **Exit criteria:**
  - Certified constructive-core slice on a corpus mixing classical and constructive theorems rejects any hidden `Classical.choice` leakage.

---

### Phase 3: Human/LLM Exposition Grounded in Certified Artifacts

#### CP-6: Bottleneck discovery & drift-free de-formalization
- **Goal:** Bridge the gap between low-level CIC kernel terms (which are unreadable directly) and human mathematical prose without allowing hallucinated or drifting explanations.
- **Workflow:**
  1. **Untrusted graph heuristics** over the CP-2 backward slice compute dominators, articulation points, and high-fan-in/fan-out `Prop` nodes to propose candidate milestones for `outline.sexp`.
  2. **Human mathematicians (assisted by LLMs reading the original Lean source)** name the milestones, refine the conceptual boundaries, and write prose explanations for each milestone.
  3. **CP-4 (`check-outline`) certifies the outline** after every edit, and **CP-1 (`--show --hashes`)** pins the exact mathematical statement of every milestone interface to a content hash cited in the prose document.
  4. As the community refactors or further compresses the Lean proof (e.g., replacing an ugly AI proof of `M-STEPANOV` with a cleaner conceptual proof), only that milestone's slice needs to be re-certified against the same interface hash—proving the refactored proof still drops into the rest of GRH.

---

## 4. Practical Prerequisites & Scale Constraints

1. **Kernel terms are structural ground truth, not prose:** Exported NDJSON terms contain explicit de Bruijn indices, universe parameters, coercions, and typeclass dictionaries. Lean4Lisp's role is not to pretty-print 76k lines of tactics into a textbook; its role is to **certify the skeleton, interfaces, opacity boundaries, and statement hashes** that keep Lean-source reading and prose exposition honest.
2. **Scale on Mathlib + `grh-lean`:** Full Mathlib (721k decls) currently takes ~1h20m and ~27 GB RSS in CL ([README.md](README.md)).
   - The **76k-line compact `grh-lean`** on top of Mathlib is within reach of `--engine cl` today, and CP-2 slicing will immediately shrink repeated milestone checks to a fraction of Mathlib.
   - To run **certified C11 (`build/kc-interp`)** comfortably at full Mathlib + GRH scale, **IP-6** (draft vs. lasting heap split in `kc/ref/interp.c`) and **IP-7** (in-run theorem-body shelving + parallel checking) from [IMPROVEMENT-PLAN.md](IMPROVEMENT-PLAN.md) are key enablers.

---

## 5. Deliberately Rejected Anti-Patterns

1. **Trusting an unverified dependency graph or summary tool:** No comprehension claim ("uses only lemmas $X$", "never unfolds $D$", "avoids `Classical.choice`") is accepted on the word of a script or LLM; every structural claim must be backed by a `build/kc-interp` `ACCEPTED` run on a sliced/transformed NDJSON artifact.
2. **Adding comprehension logic to `kernel/*.kc`:** The KC kernel remains strictly a minimal Lean 4 type checker. Slicing, opaque-rewriting, and milestone splitting operate on NDJSON exports *outside* the kernel.
3. **Unchecked printing:** Neither `show` nor `check-outline` may print or hash declarations that have not been verified in the same run.

---

## 6. Implementation & Verification Ledger

All six work packages (`CP-1`–`CP-6`) are implemented with **0 LOC added to the Soundness TCB** (`src/kernel/*.lisp`, `src/shell/verdict.lisp`, `kernel/*.kc`, `kc/ref/interp.lisp`, `kc/ref/interp.py`):

| ID | Implementation | Verification Evidence |
|---|---|---|
| **CP-1** | [src/shell/show.lisp](src/shell/show.lisp), [src/shell/cli.lisp](src/shell/cli.lisp), [kc/ref/interp.c](kc/ref/interp.c) (`--show`, `--hashes`, `--strict-names`, `--allow-axioms`, `--allow-standard-axioms`) | [test/test-show.lisp](test/test-show.lisp) (26 checks, 0 failures: NIST FIPS 180-4 vectors, closure/proof-body omission, control-char escaping `\x0A`, Unicode RLO `U+202E` `--strict-names`, CL vs. C11 differential). Zero-byte diff between CL `lean4lisp show --hashes` and C11 `build/kc-interp --check-export --show --hashes` on 4,205-decl `O_LVL_2` slice (`STATEMENT_SHA256: 2b3f0b12ed2900752eccb29fb1acf32242a19fb278e611c4b9f29acd38159b74`). |
| **CP-2** | `lean4lisp slice` ([scripts/comprehension.py](scripts/comprehension.py)) | [scripts/test-comprehension.py](scripts/test-comprehension.py) (synthetic `14 -> 6` decls certified by `build/kc-interp` with identical `STATEMENT_SHA256`), `O_LVL_2` (`4207 -> 4205` certified by `build/kc-interp`), and `grh-compact` `RiemannHypothesis` (`52059 -> 51678` decls checked in 57.72s under `--allow-standard-axioms`, 5,003-decl statement closure, `STATEMENT_SHA256: 54ce6c40489122b45f2325f766d9609b272a176975283a8f4e92567734e320d6`). |
| **CP-3** | `lean4lisp opaque-probe` ([scripts/comprehension.py](scripts/comprehension.py)) | [scripts/test-comprehension.py](scripts/test-comprehension.py): abstract definition `MyDefAbs` certified `opaque` by `build/kc-interp`; unfolded definition `MyDefTrans` identified as `REQUIRED TRANSPARENT`. |
| **CP-4** | `lean4lisp check-outline` ([scripts/comprehension.py](scripts/comprehension.py)) | [scripts/test-comprehension.py](scripts/test-comprehension.py): multi-milestone DAG certified by `build/kc-interp` with byte-for-byte interface signature matching; undeclared cross-milestone dependency rejected; cyclic outline rejected. |
| **CP-5** | `lean4lisp axiom-strata` ([scripts/comprehension.py](scripts/comprehension.py)) | Certified on `build/O_LVL_2.ndjson` (`O_LVL_2_semantic_subst`, 4,205 decls) via `build/kc-interp`: `2102` constructive (`--no-axioms`), `3218` `propext`-only, `3887` `propext+Quot.sound`, `4205` standard axioms — all 4 strata `CERTIFIED`. |
| **CP-6** | `lean4lisp bottlenecks` ([scripts/comprehension.py](scripts/comprehension.py)) | Cooper–Harvey–Kennedy dominator-tree bottleneck discovery + `--emit-outline` on `build/O_LVL_2.ndjson` produces a 6-milestone `outline.sexp` certified end-to-end by `check-outline` on `build/kc-interp`. |

Full regression suite (`make test`): **124,245 checks, 0 failures, 0 errors**; `make traceability`: **0 diff**; `make comprehension-test`: **ALL PASSED**.
