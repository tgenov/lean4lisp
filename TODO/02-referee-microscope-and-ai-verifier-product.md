# Product Spec: Certified Referee's Microscope & Zero-Trust AI Proof Grader

Status: **Shipped (`lean4lisp grade`, `lean4lisp propose-outline`, upgraded `referee-packet`, and `make dist-certifier` 2.50 MiB portable tarball)** (2026-12-20).
Baseline Artifacts: [`scripts/comprehension.py`](../scripts/comprehension.py), [`scripts/ndjson-fast.c`](../scripts/ndjson-fast.c), [`scripts/package-certifier.py`](../scripts/package-certifier.py), [`scripts/arena-kc-c.sh`](../scripts/arena-kc-c.sh), [`build/referee-o-lvl-2/`](../examples/o-lvl-2-outline.sexp), [`test/data/no-trusted-prelude/`](../test/data/no-trusted-prelude/README.md).

---

## 1. Two Immediate Market Needs Solved by One Architecture

Two urgent problems have converged in 2026 formal mathematics:

1. **Zero-Trust Grading of Untrusted AI / Contest Formal Proofs:**
   - Autonomous theorem-proving agents (AlphaProof-class RL provers, FrontierMath / PutnamBench / Kimina / SafeVerify pipelines, Lean contest platforms) evaluate thousands of untrusted proof submissions automatically.
   - Stock verification pipelines frequently rely on surface `#print axioms`, `.olean` module replay (`lean4checker`), or name-trusting export checkers (`leanchecker --from-export`, which our `OP-9` corpus proved accepts **20 prelude-spoofing attacks including 11 zero-axiom proofs of `False`**), plus remain vulnerable to **Pollack-inconsistent target spoofing** (proving a vacuously true or subtly weakened definition) and Unicode/macro obfuscation.

2. **Human Peer Review of 100k–1M+ Line Formalized Proofs:**
   - Landmark AI-assisted formalizations (`grh-lean` at 204,579 declarations / 4.93 GB NDJSON; PFR; FLT; Carleson) outstrip what any single human referee can read end-to-end, while monolithic kernel `ACCEPTED` says nothing about whether intermediate mathematical interfaces match prose papers or contain dead/spoofed definitions.

Lean4Lisp's **"Untrusted Proposer, Certified Kernel Verifier"** stack uniquely solves both with a **zero-SBCL, zero-Lean-runtime C11 certifier** (`kc/ref/interp.c` + `kernel/*.kc`).

---

## 2. Product Packaging: Two Concrete Offerings

### Offering A: `l4l-grade` — Zero-Trust AI Proof Submission Grader
A single static C11 + Python wrapper designed as a drop-in replacement/second-opinion gate behind `lean` / Kimina / SafeVerify for AI math benchmarks:
- [x] **Pinned Problem-Statement Handshake (`statement_sha256` + `closure_sha256`):**
  - Benchmark organizers pre-compute canonical `--show --hashes` (`STATEMENT_SHA256` and full transitive definition-closure hash via `lean4lisp grade --problem official.ndjson --theorem THM --pin-out pin.json`) on the official problem statement `.ndjson` (even when `official.ndjson` uses `sorryAx` or `axiom`/`def` placeholders).
  - Candidate AI submissions are exported via `leanexport` and checked from scratch by `build/kc-native` + `build/kc-interp` with `--strict-names` and `--allow-standard-axioms` (verified AST shapes, never by axiom name alone).
  - Verifies byte-identical `target_type_sha256` and transitive statement-definition `closure_sha256`, mathematically defeating:
    1. Prelude / `Nat.*` / literal / `Quot` spoofing (`OP-9`),
    2. Custom axiom or `sorryAx` smuggling,
    3. Unicode homoglyph / bidi identifier spoofing (`--strict-names`),
    4. Helper-definition tampering in the problem statement's dependency cone (`R-POLLACK-1`) and target-kind downgrading (`theorem` $\rightarrow$ `axiom`/`opaque`), and
    5. Vacuous-hypothesis bugs via `OP-3` (`check-spec`) non-vacuity and negative-probe bundles (`--spec-probes`).

### Offering B: `l4l-referee` — Journal & Collaboration Referee Packet Generator
Turns a monolithic `.olean` / `.ndjson` formalization + an author's 50-line milestone outline (`.sexp` or `.yaml`) into a self-contained archive (`REFEREE.md` + `manifest.json` + pruned `milestones/*.ndjson` + standalone C11 `verify.sh` requiring only a POSIX C11 compiler `cc`):
- [x] **Automated Outline Discovery (`lean4lisp propose-outline FILE.ndjson TARGET -o OUTLINE.sexp`):**
  - Implemented in both C11 ([`scripts/ndjson-fast.c`](../scripts/ndjson-fast.c)) and Python ([`scripts/comprehension.py`](../scripts/comprehension.py)) with byte-identical milestone selection via balanced Cooper-Harvey-Kennedy dominator partitioning (`--certify` verifies all milestones immediately).
  - Verified on `O_LVL_2.ndjson` (`4,271` decls $\rightarrow$ 5 certified milestones in `0.04s`), `Init.ndjson` (`58,547` decls in `0.52s`), and `grh-main.ndjson` (`204,579` decls / `5.17 GB` $\rightarrow$ 9 `FAN_IN = 1` mathematical milestones `Model.exists_galois_rep` $\rightarrow$ `sphericalCompat_of_split` $\rightarrow$ `Data.integral_forms_long` $\rightarrow$ `star_inequality` $\rightarrow$ `eventually_primeError_le_rpow` $\rightarrow$ `New.grh` $\rightarrow$ `riemannHypothesis` in `8.24s`).
- [x] **Auto-Applied `opaque-slice` Interface Sealing inside Referee Packets (`--auto-opaque`):**
  - Automatically seals non-unfolded lower-layer definitions in upper milestones and emits per-milestone conservative `provider.ndjson` slices re-verified from scratch inside `verify.sh`.
- [x] **Integrated Spec Probes (`OP-3`, `--spec-probes`) & Foundational Scorecard (`OP-7`, `--with-census`):**
  - Bundles positive instantiations, non-vacuity witnesses, negative rejection controls, Mermaid milestone DAG, and the 8-badge Foundational Census Scorecard directly into `verify.sh`, `manifest.json`, and `REFEREE.md`.

---

## 3. Immediate Next Engineering Milestones

- [x] **M1 — `lean4lisp grade` CLI subcommand:** Accepts `--problem official.ndjson` (or `--pin pin.json`) `--submission candidate.ndjson --theorem THM [--spec-probes probes.sexp]` and emits a single deterministic JSON grading certificate (`PASS` / `SPOOF_DETECTED` / `KERNEL_REJECTED` / `AXIOM_VIOLATION` / `SPEC_PROBE_FAILED`), verified against 9 adversarial attack classes in [`scripts/test-comprehension.py`](../scripts/test-comprehension.py).
- [x] **M2 — `lean4lisp propose-outline` auto-decomposer:** Implemented in `ndjson-fast` + `comprehension.py` with byte-for-byte Python/C11 agreement and verified on `O_LVL_2.ndjson`, `Init.ndjson` (`58,547` decls), and `grh-main.ndjson` (`204,579` decls).
- [x] **M3 — Static Portable Distribution (`make dist-certifier` $\rightarrow$ `dist/lean4lisp-certifier-linux-x86_64.tar.gz`):** `2.50 MiB` deterministic tarball bundling `kc-interp`, `kc-native`, all 6 `kc-variant-*`, `ndjson-fast`, `kernel/*.kc`, `kc/ref/interp.c`, and zero-dependency CLI entry points (`bin/l4l-grade`, `bin/l4l-referee`, `bin/l4l-propose-outline`, `bin/l4l-census`, `bin/l4l-certify`), self-tested in an isolated environment with zero SBCL / zero Lean / zero `elan` on `PATH`.
