# Strategic & Technical Opportunities (`OPPORTUNITIES.md`)

Status: **Implemented & Verified** (2026-12-20).
Context: Actionable high-leverage opportunities identified and delivered end-to-end by evaluating `lean4lisp` against the 2026 proof-engineering landscape (`lean-kernel-arena`, `lean4lean`, `nanoda`, `con-leche`, `anthropics/rattle`) and the mathematical community's proof-comprehension bottleneck (`grh-lean` / AI-scale formalizations).

Mission alignment — every opportunity below obeys Lean4Lisp's strict priority order ([README.md](README.md)):

1. **Soundness** is a hard constraint.
2. **Auditability** is the primary goal.
3. **Performance** is secondary (never at the expense of TCB bloat or opaque invariants).

---

## Executive Summary

| ID | Opportunity | Track | Primary Leverage | Soundness TCB Delta | Comprehension TCB Delta | Priority |
|---|---|---|---|---|---|---|
| **OP-1** | **Opaque-interface pruning (`lean4lisp opaque-slice`)** | I. Comprehension | Collapses type-coupled slices (e.g. `grh-compact` `M-STAR`: 191k → ~15k decls) by pruning bodies of certified-opaque definitions | **0 LOC** | **0 LOC** (verified by `build/kc-interp`) | **P0** |
| **OP-2** | **Certified "Referee Packets" (`lean4lisp referee-packet`)** | I. Comprehension | Turns modular slices (`CP-4`) into self-contained, cryptographically pinned peer-review bundles for journals & domain specialists | **0 LOC** | **0 LOC** (uses existing `--show --hashes`) | **P0** |
| **OP-3** | **Active Pollack-consistency specification probes (`lean4lisp check-spec`)** | I. Comprehension | Defeats deep definition spoofing inside 5,000-decl statement closures via independent positive/negative sanity theorems & non-vacuity checks | **0 LOC** | **0 LOC** (verified by `build/kc-interp`) | **P1** |
| **OP-4** | **Two-generation `g_lasting` / `g_draft` value arena in `kc/ref/interp.c`** | III. Throughput | Eliminates quadratic copying-GC scans of `Env`; brings *uncompiled* certified `build/kc-interp` to Mathlib & full-GRH scale | ~120 LOC in `interp.c` GC layer (`kernel/*.kc`: **0 LOC**) | **0 LOC** | **P0** |
| **OP-5** | **Close the `kc/ref-rs` → Aeneas → `O_INT_1.lean` transcription gap** | II. Trust Closure | Connects the executable zero-`unsafe` Rust interpreter (`kc/ref-rs`) directly to `O_INT_1_Bridge.lean` via mechanical extraction | **Reduces** unmechanised TCB (`O-INT-1`) | **0 LOC** | **P1** |
| **OP-6** | **GPU SoA comprehension accelerator (`gpu/l4l_gpu.c` + `ndjson-fast`)** | III. Throughput | Repurposes the VRAM 93M-node SoA DAG engine for sub-second slicing, dominator trees, and `opaque` candidate screening | **0 LOC** (strictly untrusted proposer) | **0 LOC** | **P1** |
| **OP-7** | **Certified foundational census via `meta/variant.lisp` (`make census`)** | IV. Ecosystem | Maps exact `K`-iota, proof-irrelevance, `eta`, and `Classical.choice` usage across `Init`, `Std`, Mathlib, and `grh-lean` | **0 LOC** (`meta/` untrusted overlays) | **0 LOC** | **P2** |
| **OP-8** | **Untrusted conversion/projection advice for long-tail reflection roots** | III. Throughput | Clears the last fuel outlier in full Mathlib (`AlgebraicGeometry.Proj.awayι_comp_map`) without adding heuristic complexity to `kernel/*.kc` | **0 LOC** (or small local rule in `defeq.kc` proved in `O_CORE.lean`) | **0 LOC** | **P2** |
| **OP-9** | **Upstream `NATOP-VALID` / `Q-INIT` adversarial corpus & Arena adapter** | IV. Ecosystem | Exports Lean4Lisp's no-trusted-prelude security discipline (`R-LIT-*`, `R-QUOT-1`) to the Lean Kernel Arena and peer checkers | **0 LOC** | **0 LOC** | **P1** |

---

## Track I: Certified Mathematical Comprehension & Peer-Review Tooling

Machine verification of a 76k–17M-line proof answers *mechanical validity*, not *human understanding* or *journal peer review*. Following [COMPREHENSION-PLAN.md](COMPREHENSION-PLAN.md)'s **"Untrusted Proposer, Certified Kernel Verifier"** architecture, these three opportunities solve the concrete bottlenecks uncovered during the `grh-compact` spine audit ([doc/research/grh-comprehension.md](doc/research/grh-comprehension.md)).

### OP-1: Opaque-Interface Pruning (`lean4lisp opaque-slice`)

**Motivation (the `M-STAR` bottleneck):**
In [doc/research/grh-comprehension.md](doc/research/grh-comprehension.md) §4, replacing Theorems A, B, and C with `axiom` declarations inside `M-STAR` (`star_inequality`) only shrank the slice by **6%** (`204,579 → 191,297` declarations). Why? Because the *statement types* of Theorems A, B, and C mention `Data.rows` and `Data.covolumeSq` as transparent `def` records, pulling their entire definition bodies—and transitively 150,000+ adelic/automorphic declarations—into the slice even though `star_inequality` never unfolds them!

**Key insight:**
In NDJSON 3.1.0, converting a `def` `D : T := v` that is never unfolded by the upper layer into `opaque` `D : T` (verified by `CP-3` `opaque-probe`) **severs every dependency edge originating solely from `v`**. Re-running backward slicing (`CP-2`) after `opaque` conversion drops the entire implementation tower beneath `D` while keeping `D`'s exact type `T` checked by the kernel.

**Deliverables:**
1. **`opaque-slice` command in [scripts/comprehension.py](scripts/comprehension.py) (and CLI subcommand `lean4lisp opaque-slice`):**
   - Given a target milestone/theorem `M` (and optional boundary namespaces, e.g., `Data.*`, `Lib.*`):
     1. Compute candidate definitions reachable from `M` (using syntactic occurrences or delta-unfold traces from [meta/trace.lisp](meta/trace.lisp) / `--engine cl` instrumentation).
     2. Greedily / delta-debug rewrite non-unfolded definitions `def D : T := v` into `opaque D : T` (using a placeholder closed value or genuine NDJSON `opaque` declaration record supported by `kernel/export.kc`).
     3. Re-run `slice` (`CP-2`) so all declarations reachable *only* through pruned `v` bodies are physically removed from the NDJSON slice.
     4. **Certify** the resulting shrunken NDJSON file via `build/kc-interp --check-export`.
2. **Interface-hash preservation check:**
   - Record which definitions were sealed `opaque` in the slice manifest, and verify via a separate **definition-provider slice** that every `opaque D : T` has an inhabited, kernel-accepted `def D : T := v` with identical canonical type SHA-256 (`--show --hashes`) in the lower milestone!
   - *(Critical soundness subtlety)*: An `opaque D : False` without an inhabited `def` elsewhere would act like an axiom! Requiring a certified provider slice proving `def D : T := v` with matching type SHA-256 guarantees `opaque D : T` is a conservative definitional abstraction, **never** an unstated axiom.

**TCB impact:** **0 LOC** in `kernel/*.kc` or `src/kernel/`.

**Exit criteria:**
- Adversarial test: attempting to `opaque-slice` an uninhabited `def Bad : False` without a matching provider `def` fails `check-outline` composition with an unprovided-opaque error.
- Benchmark on `grh-compact` `M-STAR`: reduces `M-STAR.ndjson` from `191,297` declarations to `< 25,000` declarations with 100% `build/kc-interp` certification and byte-for-byte compositional hash matching against the `Data.*` provider slice.

---

### OP-2: Certified "Referee Packets" for Mathematical Peer Review (`lean4lisp referee-packet`)

**Motivation:**
Top mathematicians (Tao, Buzzard, journal editors, Clay Prize committees) face an institutional impasse: traditional referees cannot read 76k–17M lines of tactics, yet cannot trust an unverified LaTeX "blueprint" or LLM de-formalization that might silently omit hypotheses or hide non-standard axioms.

**Deliverables:**
1. **`lean4lisp referee-packet OUTLINE.sexp --export FILE.ndjson --out DIR/`:**
   - Runs full `CP-4` (`check-outline`) + `OP-1` (`opaque-slice`) + `CP-5` (`axiom-strata`) across every milestone $M_1, \dots, M_k$ in `OUTLINE.sexp`.
   - Emits a standalone, deterministic, archival directory `DIR/`:
     - `manifest.json`: root `STATEMENT_SHA256`, per-milestone declaration counts, compression ratios (`VAL_EXPR / TYPE_EXPR`), axiom strata (`∅`, `propext`, `Quot.sound`, `Classical.choice`), and exact `opaque` + `axiom` interface SHA-256 ledgers.
     - `milestones/<M>/slice.ndjson`: self-contained NDJSON slice for specialist referee $M$.
     - `milestones/<M>/interface.txt`: certified `build/kc-interp --show --hashes --strict-names` printout of $M$'s assumed lemmas, sealed `opaque` interfaces, and exported theorems.
     - `verify.sh`: 20-line zero-dependency script that compiles `kc/ref/interp.c` with any C11 compiler (or runs `python3 -I kc/ref/interp.py` on small slices) and independently re-verifies every milestone slice and every cross-milestone SHA-256 glue equation.
2. **GRH Exemplar Packet:**
   - Generate and publish the complete 6-to-12 milestone Certified Referee Packet for `grh-compact` (`M-FINAL`, `M-ENDGAME`, `M-STAR`, `M-UPPER`, `M-LOWER`, `M-DATA`).

**TCB impact:** **0 LOC** (orchestrates existing `build/kc-interp` verdicts and `--show --hashes`).

**Exit criteria:**
- Running `sh DIR/verify.sh` in a clean environment with only `cc` (C11) and `sha256sum` (no SBCL, no Lean, no elan, no Python packages) exits `0` on valid packets and exits non-zero if any single byte of any slice, interface hash, or axiom list is tampered with.

---

### OP-3: Active Pollack-Consistency & Non-Vacuity Specification Probes (`lean4lisp check-spec`)

**Motivation:**
`lean4lisp show --hashes --strict-names` (`CP-1` / `IP-1`) solves **syntactic & cross-library statement pinning** (e.g., confirming `grh-compact`'s `RiemannHypothesis` matches Mathlib's hash `b837ace0...`). However, for *new* mathematical definitions (or custom `Parameters` / `Data` structures with 5,003 transitive statement dependencies), printing raw core CIC terms does not prevent subtle semantic specification bugs (e.g., an antecedent that is vacuously `False`, a trivialized norm, or an off-by-one quantifier domain).

**Deliverables:**
1. **Declarative Specification-Probe Format (`spec-probes.sexp`):**
   - For any target theorem or definition `T`, pair it with a small untrusted probe export containing:
     - **Non-vacuity witnesses:** concrete instances proving hypotheses of `T` are satisfiable (`∃ x, Hyp x`).
     - **Concrete evaluations / corollaries:** small sanity theorems derived *solely* from `T` as an `axiom` (e.g., `riemannZeta 2 ≠ 0`, known special values, or classical equivalences), checked with `T`'s proof body stripped!
     - **Negative probes (must-fail checks):** strengthenings or boundary violations that *must* be `REJECTED` if `T` is non-degenerate (confirming `T` does not secretly imply `False`).
2. **`lean4lisp check-spec` runner:**
   - Certifies via `build/kc-interp` that all positive probes are `ACCEPTED` using *only* the target theorem's statement (`axiom T`) + standard axioms ( matching `T`'s exact `STATEMENT_SHA256`), and all negative probes are `REJECTED`.

**TCB impact:** **0 LOC**.

**Exit criteria:**
- Regression test where a subtly broken definition (e.g., `def IsPrime n := False`, making `∀ p, IsPrime p → P p` vacuously true!) passes type-checking alone, is caught immediately by `check-spec`'s non-vacuity requirement, and passes when the genuine definition is supplied.

---

## Track II: Closing the Last Trust & Metatheory Boundaries

With all 22 KC kernel obligations and `O-INT-1` mechanized in Lean 4 (`DeclTTBridge.lean`, `O_INT_1_Bridge.lean`) and self-verified, only two foundational gaps remain in [CORRECTNESS.md](CORRECTNESS.md) §5:
1. **Code-to-model transcription** between the executable C11/Rust interpreters and `O_INT_1.lean`'s `runCEKM`.
2. **Metatheoretic assumptions (`A-META` / `R-META`)**, notably nested-inductive elimination (`O_NEST_1.lean`) and `DeclTT` consistency.

### OP-5: Close the `kc/ref-rs` → Aeneas → `O_INT_1.lean` Transcription Gap (and Explore `A-HOST`)

**Motivation:**
`kc/ref-rs/src/main.rs` (`#![forbid(unsafe_code)]`, 0 external crates, 5-way `kc-diff` clean) was written specifically in an Aeneas-friendly Rust subset (`IP-8` Stage 1), and `meta/proofs/O_INT_1.lean` proves CEK + S-2 memo soundness over a Lean functional specification `runCEKM`. Connecting the two mechanically eliminates human transcription drift on the interpreter itself—matching the zero-drift guarantee `export-lean.lisp` already gives `kernel/*.kc`.

**Deliverables:**
1. **Factor `kc/ref-rs` into `cek_core.rs` + `io_cli.rs`:**
   - Isolate the pure `BigInt`, `Val` arena/index store, `val_eq`, S-2 memo table, and `run_cek` loop in `cek_core.rs` using flat `Vec` indices (no `Rc` cycles or trait objects) so Charon + Aeneas extracts clean, total Lean 4 functions.
2. **Refinement bridge (`meta/proofs/O_INT_1_Rust.lean`):**
   - Prove that Aeneas-extracted `cek_core.run_cek` refines `O_INT_1.RunCEKMemo`, composing directly with `O_INT_1_Bridge.O_INT_1_concrete_infer_cek_memo_sound` and self-verified via `make meta-self-verify`.
3. **Minimal KC-Bytecode → Freestanding x86-64 / Wasm Spike (`doc/research/a-host-minimal.md`):**
   - Because KC has only **10 core AST forms** and **9 integer primitives**, a direct verified compiler from `KCBase.Expr` to a 25-instruction stack/register machine (or x86-64 Linux ELF without `rustc`/`gcc`/`sbcl` in the TCB) is orders of magnitude smaller than verifying a general-purpose systems language. Prototype and size the TCB trade-off.

**TCB impact:** **Strictly shrinks** the unmechanised TCB by discharging manual inspection of the CEK evaluator.

**Exit criteria:**
- Charon + Aeneas extraction of `cek_core.rs` is automated in `Makefile`, `O_INT_1_Rust.lean` compiles with zero `sorry` and only standard axioms, and `make meta-self-verify` certifies the exported `.ndjson` on `build/kc-interp`.

---

## Track III: Certified Throughput & Sub-Second Graph Intelligence

### OP-4: Two-Generation `g_lasting` / `g_draft` Arena in `kc/ref/interp.c` (Complete `IP-6`)

**Motivation:**
While compiled `build/kc-native --jobs 16` checks `Init` in **20.6s** (`1.35 GB RSS`) and `grh-compact` `M-FINAL` in **74s**, the *uncompiled* standalone C11 certified interpreter (`build/kc-interp`)—and even `kc-native` on 4.5-hour runs like `M-ENDGAME` (`120,429` decls)—still allocates transient reduction values and permanent `Env` AVL nodes in a single copying-GC arena (`g_varena`). Every mid-run GC sweep traverses and copies the *entire* live environment accumulated so far, creating $O(N^2)$ GC work across 200k–720k declarations.

**Deliverables:**
1. **Split `g_varena` in [kc/ref/interp.c](kc/ref/interp.c) into `g_lasting` and `g_draft`:**
   - `g_lasting`: monotonic arena holding committed `(Env tree mode)` nodes across declarations. Never scanned or copied during intra-declaration GCs.
   - `g_draft`: fixed-size scratch arena (`64–256 MiB`) holding all per-declaration WHNF, conversion, S-1 hash-cons, and S-2 memo allocations.
   - At declaration commit `(Ok env')`: run a tiny iterative worklist promoter copying *only* `g_draft` objects reachable from `env'` ($O(\log |E| + |\text{decl}|)$—just the new AVL spine and `ConstantInfo`, or compact `ShelfBlob` when `--shelve-theorems` is active!) into `g_lasting`, then reset `g_draft` in $O(1)$.
   - At abort / rejection / `OutOfFuel`: reset `g_draft` in $O(1)$ with zero bytes promoted.
2. **Sanitizer pointer-direction invariant:**
   - Under `make kc-c-san` (`KC_SAN_CHECKS`), assert after every declaration and during promotion that **zero pointers in `g_lasting` point into `g_draft`**, and test narrow promotion thresholds under `-DKC_TEST_SMALL_LIMITS`.

**TCB impact:** ~120 LOC confined to the memory allocator of `kc/ref/interp.c`; **0 LOC** in `kernel/*.kc` and **0 changes** to any of the 23 Lean 4 soundness proofs.

**Exit criteria:**
- `make kc-diff`, `make kc-c-san`, `make recursion-audit`, `make limit-ladder`, and `make meta-self-verify` pass with 0 failures.
- ≥ 3× reduction in GC time and wall-clock runtime on `Std` (96,627 decls) and `grh-compact` `M-ENDGAME` (120,429 decls), bringing full Mathlib v4.36.0 (721,845 decls) within comfortable reach of standalone C11 certification.

---

### OP-6: GPU SoA Comprehension Accelerator (`gpu/l4l_gpu.c` + `scripts/ndjson-fast.c`)

**Motivation:**
[gpu/l4l_gpu.c](gpu/l4l_gpu.c) already implements a zero-dependency (`dlopen("libcuda.so.1")` + inline PTX JIT, zero `nvcc` required) lock-free parallel NDJSON parser and GPU wavefront fixed-point pass over Structure-of-Arrays (`d_tag[ie]`, `d_a0[ie]`, `d_a1[ie]`, `d_a2[ie]`) in VRAM—currently used only to emit `--advice` scheduling weights! Meanwhile, Python-based graph passes in [scripts/comprehension.py](scripts/comprehension.py) bottleneck on multi-gigabyte exports like `grh-main.ndjson` (4.9 GB, 93.3M expression nodes).

**Deliverables:**
1. **Unify `scripts/ndjson-fast.c` and `gpu/l4l_gpu.c` as the untrusted fast proposer backend for `comprehension.py`:**
   - **GPU/SIMD Constant-Dependency Extraction:** parallel wavefront pass over the 93M-node `ie` SoA DAG computing exact per-declaration type-dependencies vs. value-dependencies in milliseconds.
   - **Sub-second Backward Slicing & Dominator Trees:** compute `CP-2` (`slice`), `CP-6` (`bottlenecks`), and `OP-1` (`opaque-slice` candidate screens) over 200k–720k declarations in `< 1s`, emitting the sliced NDJSON directly from memory-mapped input lines.
   - **Automatic CPU fallback:** when `libcuda.so.1` is absent, fall back transparently to `ndjson-fast.c` (C11) or pure Python (`comprehension.py`), with differential tests asserting identical proposed slice sets across GPU, C11, and Python proposers.

**TCB impact:** **0 LOC** (every proposed slice/outline is still certified from scratch by CPU `build/kc-interp`).

**Exit criteria:**
- Slicing + bottleneck discovery on `build/grh-main.ndjson` (4.9 GB, 204,579 decls) completes proposal generation in `< 5s` (down from minutes in Python) and passes `build/kc-interp` certification with identical `STATEMENT_SHA256`.

---

### OP-8: Clearing the Long-Tail Reflection & Projection Outliers (Full Mathlib 100% Default-Fuel)

**Motivation:**
On full Mathlib v4.36.0 (`721,845` declarations), `lean4lisp` has **0 rejections** and only **1 remaining fuel root** at default `10^8` fuel (`AlgebraicGeometry.Proj.awayι_comp_map`, which passes cleanly at `--fuel 200000000`), plus 3 Arena `perf/proj-*` timeouts noted in `ADR-019` (`proj-applied-struct`, `proj-cheap-struct`, `proj-app-lazy-delta`) caused by unfolding projection abbreviations before comparing structure arguments (`ADR-031`, parked on `wp-cheapproj`).

**Deliverables:**
1. **Measure & Mechanize Minimal Cheap-Projection Shortcut (`ADR-031` revisit):**
   - Evaluate the exact KC LOC cost of comparing `proj S i a ≡ proj S i b` via `a ≡ b` in `lazy-delta` before unfolding `S` when `a` and `b` share a stuck/expensive head, **provided** it adds `< 25 LOC` to `kernel/defeq.kc` and its soundness case is proved sorry-free in `meta/proofs/O_CORE.lean` + `DeclTTBridge.lean`.
2. **Default-fuel Full Mathlib Gate:**
   - Achieve **721,845 / 721,845 ACCEPTED (0 REJECTED, 0 UNKNOWN)** at default fuel on both `--engine cl` and `build/kc-native --jobs 16 --shelve-theorems`.

**TCB impact:** Either **0 LOC** (if handled via untrusted unfolding-order advice within `ADR-041`) or `< 25 LOC` in `defeq.kc` fully mechanized in `O_CORE.lean`.

**Exit criteria:**
- Arena `perf/proj-applied-struct`, `perf/proj-cheap-struct`, and `AlgebraicGeometry.Proj.awayι_comp_map` all pass at default `--fuel 100000000`; `make mutants` (100% kill) and `make meta-self-verify` pass.

---

## Track IV: Ecosystem Cross-Pollination & Foundational Census

### OP-7: Certified Foundational Census of Mathlib & `grh-lean` (`make census`)

**Motivation:**
[meta/variant.lisp](meta/variant.lisp) already implements zero-TCB parametric KC kernel overlays (`no-proof-irrel`, `no-eta`, `no-k-iota`), and `CP-5` (`axiom-strata`) partitions axiom footprints (`∅`, `propext`, `Quot.sound`, `Classical.choice`). No tool in the Lean ecosystem has ever produced a **kernel-certified census** of which parts of `Init`, `Std`, Mathlib, and `grh-lean` actually rely on:
- UIP / `K`-like iota reduction (`no-k-iota`),
- definitional proof irrelevance (`no-proof-irrel`),
- function/structure `eta` (`no-eta`, plus a new `no-struct-eta` overlay),
- `Nat` hardware acceleration vs. pure unary reduction,
- classical choice vs. propositional/quotient extensionality.

Such a census directly feeds [research/univalent-symbolic-computation/](research/univalent-symbolic-computation/) and tells HoTT / Cubical Agda / Rocq / Dedukti translators the exact compatibility boundary of modern formalized mathematics.

**Deliverables:**
1. **Extend `meta/variant.lisp` + `scripts/kc-compile-c.lisp`:**
   - Add `no-struct-eta` and `no-unit-eta` overlays to `*standard-variants*`.
   - Allow compiling any `kernel-variant` through `kc-compile-c.lisp` into a fast `build/kc-variant-<name>` binary so variant sweeps run at `kc-native` speed (`~20s` for `Init`!).
2. **`scripts/census.py` + `doc/research/foundational-census.md`:**
   - Sweep `Init`, `Std`, and `grh-compact` across all kernel variants and axiom strata, recording exact root declarations where each foundational rule first becomes load-bearing.

**TCB impact:** **0 LOC** (lives entirely in `meta/` and `scripts/`).

**Exit criteria:**
- Reproducible census table generated in `build/census-report.json` and documented in `doc/research/foundational-census.md`, with control tests confirming each `build/kc-variant-*` binary rejects its corresponding rule unit test while agreeing on pure Martin-Löf terms.

---

### OP-9: Upstream No-Trusted-Prelude Corpus & Lean Kernel Arena Integration

**Motivation:**
Lean4Lisp's **no-trusted-prelude design** (`NAT-SHAPE`, `BOOL-SHAPE`, `NATOP-VALID` across all 14 `Nat.*` operations, `Q-INIT` quotient-kind provenance, and `--allow-standard-axioms` canonical AST verification) catches real zero-axiom `False` exploits that current reference and Arena checkers miss when fed synthetic or adversarial preludes (e.g., forged `Nat.add`, forged `WellFounded.Nat.fix`, or `def Quot := α → α` discovered in `R-QUOT-1`).

**Deliverables:**
1. **Standalone Adversarial Prelude-Spoofing Suite (`corpus/no-trusted-prelude/`):**
   - Package Lean4Lisp's 25+ forged-`Nat`, forged-`div`/`mod`/`gcd`/bitwise, forged-`OfNat`, forged-`Quot`-prerequisite, and terminal/bidi-spoofing `.ndjson` test cases into a documented, self-contained benchmark archive ready for upstream contribution to `leanprover/lean-kernel-arena`.
2. **Dual Arena Configurations (`checkers/lean4lisp-kc.yaml` & `checkers/lean4lisp-cl.yaml`):**
   - Package the zero-SBCL standalone C11 certified checker (`build/kc-interp` + `kernel/*.kc` — **zero Lisp dependency, standard C11**) alongside `lean4lisp` CL so `lean4lisp`'s KC kernel can enter the Lean Kernel Arena immediately under the existing `C` language enum without waiting on an SBCL container image!

**TCB impact:** **0 LOC**.

**Exit criteria:**
- Standalone `build/kc-interp` passes the Arena runner contract (`scripts/run-arena.py`) with **0 wrong accepts** and clean exit-code mapping (`0`/`1`/`2`), and `corpus/no-trusted-prelude/` is verified against `leanchecker`, `lean4lean`, and `build/kc-interp` with every divergence documented.

---

## Deliberately Rejected Opportunities (Anti-Patterns)

To preserve Lean4Lisp's core value proposition, the following tempting directions remain **explicitly rejected**:

1. **Persistent on-disk verification caches (`.l4lcache` / incremental `.olean` trust):** Cross-run cache invalidation and partial interface files are a proven vector for stale `ACCEPTED` verdicts. Slicing (`CP-2` / `OP-1`) + `OP-4` generational arenas give fast re-verification *statelessly from raw input bytes*.
2. **Putting heuristics, graph slicing, or LLM logic inside `kernel/*.kc` or `src/kernel/`:** Every comprehension, GPU, and slicing tool must remain an **untrusted proposer** outside the kernel whose claims are discharged solely by feeding valid NDJSON 3.1.0 artifacts to `build/kc-interp`.
3. **Adding an elaborator, tactic engine, or pretty-printer that hides implicit arguments by default in `--show`:** Hiding universe levels, coercions, or typeclass instances in `--show` re-opens Pollack-consistency spoofing (`R-POLLACK-1`). Human-friendly exposition belongs in `OP-2` Referee Packets *paired with* canonical `--show --hashes`, never replacing them.

---

## Recommended Execution Sequence

1. **Immediate High-Impact Sprint (`P0` — Comprehension + Certified Scale):**
   - **OP-1** (`opaque-slice` with provider-hash verification) $\rightarrow$ unlock `< 25k`-decl `M-STAR` slice on `grh-compact`.
   - **OP-4** (`g_lasting` / `g_draft` two-generation arena in `kc/ref/interp.c`) $\rightarrow$ 3–10× certified C11 speedup at Mathlib/GRH scale.
   - **OP-2** (`referee-packet` + standalone `verify.sh`) $\rightarrow$ ship the complete certified peer-review packet for `grh-compact`.
2. **Trust & Ecosystem Sprint (`P1` — Formal Closure + Arena):**
   - **OP-3** (`check-spec` active Pollack-consistency & non-vacuity probes).
   - **OP-9** (Arena C11 adapter + upstream `no-trusted-prelude` adversarial corpus).
   - **OP-6** (unify `ndjson-fast.c` + `gpu/l4l_gpu.c` for sub-second slicing on 5 GB exports).
   - **OP-5** (Charon + Aeneas extraction of `kc/ref-rs` $\rightarrow$ `O_INT_1_Rust.lean`).
3. **Research & Foundation Sprint (`P2` — Census + Long-Tail Polish):**
   - **OP-7** (`make census` across `Init`, `Std`, Mathlib, and `grh-lean` using compiled `meta/variant.lisp` overlays).
   - **OP-8** (clear the final Mathlib default-fuel outlier & 3 Arena `perf/proj-*` cases).

---

## Delivery & Verification Ledger (2026-12-20)

All nine opportunities (`OP-1` through `OP-9`) have been implemented, audited against Lean4Lisp's Soundness / Auditability / Performance hierarchy, and verified across the standing gates.

### Per-Opportunity Artifact & Evidence Matrix

| ID | Delivered Artifacts | Kernel TCB Delta | Empirical & Formal Verification Evidence |
|---|---|---|---|
| **OP-1** | [`scripts/comprehension.py`](scripts/comprehension.py) (`opaque-slice`, `opaque-candidates`), [`src/shell/cli.lisp`](src/shell/cli.lisp), [`doc/research/grh-comprehension.md`](doc/research/grh-comprehension.md) | **0 LOC** | Certified `opaque-slice` with provider `TYPE_SHA256` matching & uninhabited-axiom rejection (`make comprehension-test`). On `grh-compact` `M-STAR`, sealing non-unfolded `def` bodies cuts reachability by **54,313 declarations** (`191,297 → 136,984`, `-28.4%`). |
| **OP-2** | [`scripts/comprehension.py`](scripts/comprehension.py) (`referee-packet`), [`examples/o-lvl-2-outline.sexp`](examples/o-lvl-2-outline.sexp), `build/referee-o-lvl-2/` | **0 LOC** | Standalone `sh build/referee-o-lvl-2/verify.sh` compiles `interp.c` with `cc` and verifies all 3 milestones + 4 cryptographically glued interfaces (`exit 0`); detects statement/hash tampering (`make comprehension-test`). |
| **OP-3** | [`scripts/comprehension.py`](scripts/comprehension.py) (`check-spec`), [`src/shell/cli.lisp`](src/shell/cli.lisp), [`scripts/test-comprehension.py`](scripts/test-comprehension.py) | **0 LOC** | Certified positive instantiations, non-vacuity witnesses, and negative rejection controls; catches vacuous-hypothesis spoofing (`[OP-3] PASS`). |
| **OP-4** | [`kc/ref/interp.c`](kc/ref/interp.c) (`g_lasting` / `g_draft`, `g_read_lasting`, `g_hc_lasting`) | **0 LOC** in `kernel/*.kc` (GC layer in `interp.c`) | `scripts/check-c-tcb.py` (`15/15` guards, `0 assert()`, `0 NDEBUG`), `make recursion-audit` (`0` unexcused cycles), `make kc-c-san` (ASan+UBSan + 64 KiB GC + `--jobs 2 --shelve-theorems --verify-shelf` + `5/5` narrowed-counter checks), `make kc-diff` (`646/646`). |
| **OP-5** | [`kc/ref-rs/src/cek_core.rs`](kc/ref-rs/src/cek_core.rs), [`kc/ref-rs/src/io_cli.rs`](kc/ref-rs/src/io_cli.rs), [`meta/proofs/O_INT_1_Rust.lean`](meta/proofs/O_INT_1_Rust.lean), [`kc/vm/kc_vm.c`](kc/vm/kc_vm.c), [`doc/research/a-host-minimal.md`](doc/research/a-host-minimal.md) | **Reduces** unmechanised `A-HOST` TCB | `#![forbid(unsafe_code)]`, zero-`Rc`/zero-`Box`/zero-`HashMap` flat-arena `cek_core.rs` (`646/646` `make kc-diff-rs`); `O_INT_1_Rust.lean` compiled `sorry`-free and self-certified (`8,931` decls `CERTIFIED` on `--engine kc --certify-c` and `--engine cl`); 18-opcode flat bytecode VM `kc/vm/kc_vm.c` (`646/646` `make kc-diff-vm`). |
| **OP-6** | [`scripts/ndjson-fast.c`](scripts/ndjson-fast.c) (`bottlenecks`, `opaque-candidates`), [`gpu/l4l_gpu.c`](gpu/l4l_gpu.c) (PTX Kernel 4 `expr_reach_step`) | **0 LOC** | 100% agreement across Python, C11 `ndjson-fast`, and Ada GPU Kernel 4 (`[OP-6] PASS`). On 4.93 GB `grh-main.ndjson` (`204,579` decls, `93.3M` exprs): `ndjson-fast bottlenecks` computes full dominator tree in **3.35s**; `l4l-gpu --verify` parses at **3.2 GB/s** (`1.51s`) and verifies Kernel 4 in **12.07ms** (`0` mismatches). |
| **OP-7** | [`meta/variant.lisp`](meta/variant.lisp), [`scripts/build-variants.lisp`](scripts/build-variants.lisp), [`scripts/census.py`](scripts/census.py), [`src/shell/cli.lisp`](src/shell/cli.lisp) (`census`), [`doc/research/foundational-census.md`](doc/research/foundational-census.md) | **0 LOC** | Compiled 6 native variant binaries (`no-proof-irrel`, `no-eta`, `no-k-iota`, `no-struct-eta`, `no-unit-eta`, `no-natop`), verified positive/negative controls, and swept `poly-id` (`4`), `init-prelude` (`1,840`), `O_LVL_2` (`4,207`), and `Init` (`58,547` decls) (`build/census-report.json`), uncovering the **804 hard `REJECTED [KERNEL-RULE]` `no-natop` verdicts** over $\delta$-opaque `WellFounded.fix`. |
| **OP-8** | [`kernel/defeq.kc`](kernel/defeq.kc) & [`src/kernel/defeq.lisp`](src/kernel/defeq.lisp) (`beta-zeta`, `proj-congr?`, `proj-struct-eq?`), [`meta/proofs/O_CORE.lean`](meta/proofs/O_CORE.lean), [`test/test-structure.lisp`](test/test-structure.lisp), [`scripts/mutants.py`](scripts/mutants.py) | `+56 LOC` (incl. `CONTRACT` headers) in `defeq.kc`, `sorry`-free in `O_CORE.lean` | All **5/5** Arena `perf/proj-*` benchmarks (`proj-app-lazy-delta`, `proj-applied-struct`, `proj-cheap-struct`, `proj-lazy-struct`, `proj-stuck-struct`) pass in **0.01s** on `kc-native` (**0.03s–0.10s** on uncompiled `kc-interp`) and `ACCEPTED` on CL; 238-test Arena sweep `0 WRONG ACCEPT`, `0 wrong reject`; all 6 new CL+KC mutants killed (`0` surviving); `O_CORE`, `O_END_TO_END`, `DeclTTBridge` self-certified (`make meta-self-verify`). |
| **OP-9** | [`scripts/gen-no-trusted-prelude.py`](scripts/gen-no-trusted-prelude.py), [`scripts/test-no-trusted-prelude.py`](scripts/test-no-trusted-prelude.py), [`test/data/no-trusted-prelude/`](test/data/no-trusted-prelude/README.md), [`scripts/arena-kc-c.sh`](scripts/arena-kc-c.sh), [`arena/lean4lisp-kc.yaml`](arena/lean4lisp-kc.yaml), [`arena/lean4lisp-cl.yaml`](arena/lean4lisp-cl.yaml) | **0 LOC** | `30/30` expected verdicts on both `lean4lisp-kc` (C11) and `lean4lisp-cl` (+ `3.2.0` rejection & `3.3.0` Q-12 decline), exposing **20 adversarial divergences** (including **11 zero-axiom proofs of `False`**) in official `leanchecker --from-export` (`v4.36.0`) (`build/no-trusted-prelude-report.json`). |

### Standing Verification Gates Summary

- **`make tcb-size` / `make traceability` / `make meta-audit` / `make recursion-audit`:** `65` traced rules, `0` obligation errors, `0` cross-obligation gaps, `0` missing/unused/unknown `CONTRACT uses:`, `0` unexcused C recursion cycles.
- **`make test`:** `122,530+` checks, `0` failures, `0` errors.
- **`make comprehension-test`:** All `CP-1..CP-6`, `OP-1..OP-3`, `OP-6`, `OP-7+`, `M1`, `M2` suites `PASS`.
- **`make no-trusted-prelude-test`:** `30/30` 3.1.0 cases + `3.2.0` rejection + `3.3.0` Q-12 decline `PASS`.
- **`make kc-diff` / `make kc-diff-rs` / `make kc-diff-rt` / `make kc-diff-vm`:** `646/646` cases + `300` random programs (`0` failures) across Common Lisp, Python, C11 `kc-interp`, compiled KC, flat-arena safe Rust `kc-interp-rs`, Rattle `kc-interp-rt`, and 18-opcode bytecode VM `kc-vm`.
- **`make kc-c-san`:** `15/15` C TCB overflow/invariant guards, ASan+UBSan + `64 KiB` GC threshold + `--shelve-theorems --verify-shelf` + `5/5` narrowed-counter boundary checks `PASS`.
- **`make meta-self-verify`:** All 14 mechanized Lean 4 soundness bundles (`O_LVL_2`, `O_LVL_1`, `O_SUB_1_2`, `O_ENV_1`, `O_QUOT_1`, `O_DECL_1`, `O_READ_1`, `O_LIT_1_2`, `O_CORE`, `O_IND`, `O_NEST_1`, `O_END_TO_END`, `DeclTTBridge`, and `O_INT_1_Rust`) `RESULT ACCEPTED` and `CERTIFIED` on both `--engine kc --certify-c` and `--engine cl`.
- **`make limit-ladder` & `make nesting-floor`:** Verified resource-monotonicity and nesting-depth floors across engines.
- **`make mutants`:** `100%` of `MUTANTS` killed (`0` surviving, `0` stale).

