# Lean4Lisp

**An independent Lean 4 kernel designed to minimise the intellectual burden of trusting a machine-verified proof.**

Lean4Lisp checks Lean 4 declarations and proof terms without the official Lean kernel. It is written in Common Lisp (SBCL).

It is a kernel, not a Lean implementation: no parser, no elaborator, no tactics.

## Priorities

1. **Soundness** is a hard constraint. A false ACCEPTED is worse than any other failure.
2. **Auditability** is the primary goal. A type theorist must be able to match each inference rule in [SPECIFICATION.md](SPECIFICATION.md) to the code that implements it, without reverse-engineering.
3. **Performance** is secondary.

We measure success by:

- the size of the trusted computing base (`make tcb-size`);
- how directly the specification maps to the code ([doc/TRACEABILITY.md](doc/TRACEABILITY.md), generated from the code);
- the number of unverified assumptions ([SOUNDNESS.md](SOUNDNESS.md)).

## Status

The full Lean 4 kernel is implemented in both Common Lisp (`src/kernel/`) and the minimal kernel calculus KC (`kernel/*.kc`) — see the generated metrics table below for live TCB sizes and proof/mutant counts:

- sorts with universe polymorphism and a complete level decision procedure (ADR-037 zero-relevant `imax` splitting);
- dependent functions, lambda, application, let, and locally nameless binding;
- weak-head reduction (beta, zeta, delta, iota, K-iota, projections, quotients, validated Nat/String/ByteArray literals) with fuel;
- definitional equality (congruence, lazy delta, eta, structure/unit eta, proof irrelevance) with `expr-equal` term-table caches (ADR-040);
- axioms, definitions, theorems, opaques, mutual/reflexive/nested inductive types, quotients, and transitive axiom tracking;
- Lean export format 3.1.0 & 3.2.0 (NDJSON) reader in both CL (`src/shell/export.lisp`, streaming) and KC (`kernel/export.kc`).

<!-- GENERATED:STATUS:START (do not edit by hand; run `python3 scripts/gen-status.py`) -->
### Generated Metrics (live from source)

| Metric | Value | Source |
|---|---:|---|
| **KC kernel (`kernel/*.kc`, 15 files)** | **4,277 LOC** (583 `;; CONTRACT` functions) | `scripts/tcb-size.sh` |
| **Minimal certified path (`kernel/*.kc` + `interp.lisp`)** | **4,710 LOC** (`interp.lisp`: 433 LOC; +947 CL driver/verdict = **5,657 LOC**) | `scripts/tcb-size.sh` |
| **Python reference path (`kernel/*.kc` + `interp.py`)** | **4,728 LOC** (`interp.py`: 451 LOC) | `scripts/tcb-size.sh` |
| **Standalone C11 path (`kernel/*.kc` + `interp.c`, zero CL)** | **10,066 LOC** (`interp.c`: 5,789 LOC) | `scripts/tcb-size.sh` |
| **CL prototype TCB (`src/kernel/` + verdict/reader)** | **5,633 LOC** (`src/kernel/`: 4,451 LOC) | `scripts/tcb-size.sh` |
| **Spec-to-code traceability** | **66 kernel rules**, **51 `DeclTT` constructors** | [doc/TRACEABILITY.md](doc/TRACEABILITY.md) |
| **Mechanised Lean 4 proofs (`meta/proofs/`)** | **18 modules**, **0 `sorry`** | `meta/proofs/O_*.lean`, `DeclTT*.lean` |
| **Curated kernel & spec mutants** | **538 kernel** (+4 equiv), **28 `DeclTT` spec** | `scripts/mutants.py`, `scripts/mutate-decltt.py` |
<!-- GENERATED:STATUS:END -->

### No-trusted-prelude guarantee

Unlike the official Lean 4 kernel and the Lean Kernel Arena (which assume inputs carry a genuine prelude), Lean4Lisp **never grants privileged kernel rules or standard-axiom status by name alone**:

- **Literals & `Nat` acceleration (`NAT-SHAPE`, `BOOL-SHAPE`, `NATOP-VALID`):** `Nat` and `Bool` must be standalone checked inductives with exact constructor types. All 14 accelerated `Nat.*` operations (`add`, `sub`, `mul`, `pow`, `shiftLeft`, `beq`, `ble`, `div`, `mod`, `shiftRight`, `gcd`, `land`, `lor`, `xor`) are validated by proving their defining equations via core conversion with acceleration off (`--nat-extension validated`, default).
- **Quotient provenance (`Q-INIT`, `R-QUOT-1`):** `Quot.mk`, `Quot.lift`, and `Quot.ind` require `Eq`/`Eq.refl` to be a standalone checked inductive with exact types, and require genuine `:quot` / `QuotK` provenance for prerequisite `Quot` and `Quot.mk` (an impostor `def Quot := α → α` is rejected).
- **Strict standard-axiom policy (`--allow-standard-axioms`):** While `--allow-axioms A,B` is a name-only allowlist, `--allow-standard-axioms` validates exact universe parameters, exact canonical types, and exact standalone inductive/constructor/quotient provenance of `propext`, `Quot.sound`, `Classical.choice`, and their prerequisites (`Eq`/`Eq.refl`, `Iff`/`Iff.intro`, `Nonempty`/`Nonempty.intro`, `Quot`/`Quot.mk`).

### Verification & Benchmarks

| Suite | Result | Details |
|---|---|---|
| **Full Mathlib v4.36.0** (721,845 decls, CL, fuel `10^8`) | **721,841 ACCEPTED, 0 REJECTED, 4 UNKNOWN** | 1h20m35s, peak RSS 27.45 GB; 1 remaining root (`AlgebraicGeometry.Proj.awayι_comp_map`) + 3 dependents; that root's 19,196-decl closure is **ACCEPTED** at `--fuel 200000000` (8m41s). |
| **Init** (58,547 decls, 348 MB) | **ACCEPTED** (CL, `kc-native` & certified KC) | `kc-native --jobs 16`: **20.60s** (`read 2.45s`), **1.35 GB RSS** (58,547 ACCEPTED, 0 REJECTED, 0 UNKNOWN); CL: 57.2s, 1.78 GB RSS; `--certify` (Lisp ref): CERTIFIED; standalone C11 ref (`build/kc-interp`): 2.92 GB peak RSS. |
| **Std** (96,627 decls) | **ACCEPTED** (CL & certified KC) | CL: 128s, 3.3 GB RSS; `--certify` (Lisp ref): CERTIFIED. |
| **Lean 4 Kernel Arena** (238 tests, 60s timeout) | **0 WRONG ACCEPT, 0 wrong reject** | 133 correct accept, 94 correct reject, 8 declined (`perf`), 0 error, 3 timeout (`perf`); 100% on `bugs`, `corner-cases`, `init-prelude`, `other`, `tutorial`. |
| **Unit, property & differential suite** (`make test`) | **124,940 checks, 0 failures** | ~49s; includes CL/KC differential checks across unit, M3, natop, and export corpora. |
| **Mutation testing** (`L4L_MUTANT_JOBS=8 make mutants`) | **510 killed, 0 surviving** | 11 documented equivalents, 0 stale (~36 min at 8 jobs). |
| **Correctness proofs** ([CORRECTNESS.md](CORRECTNESS.md)) | **23 / 23 prose; 23 / 23 mechanised in Lean 4 (incl. `O-INT-1` + concrete `DeclTT`)** | Written prose proofs in [doc/proofs/](doc/proofs/) (23/23); all 22 KC kernel obligations + `O-INT-1` CEK+S2-memo interpreter soundness ([O_INT_1.lean](meta/proofs/O_INT_1.lean), [O_INT_1_Bridge.lean](meta/proofs/O_INT_1_Bridge.lean)) mechanised sorry-free in Lean 4 v4.36.0 ([meta/proofs/](meta/proofs/)) directly over the exported KC AST, instantiated against the `KC.Eval`-free declarative Lean 4 type theory [DeclTT.lean](meta/proofs/DeclTT.lean) in `O_END_TO_END_concrete_kernel_sound` ([DeclTTBridge.lean](meta/proofs/DeclTTBridge.lean), zero `TypeTheory`/`LiteralTheory` parameters, self-verified by CL, KC-Lisp, and `kc/ref/interp.c`). See [CORRECTNESS.md](CORRECTNESS.md) for exact scope. |

## KC: the kernel calculus

The certified kernel is written in KC, a minimal pure first-order calculus specified in [doc/design/calculus.md](doc/design/calculus.md) (ARCHITECTURE.md ADR-015):

- **Kernel (`kernel/*.kc`):** complete Lean 4 kernel (including nested inductives, validated Nat/String/ByteArray literals, and the NDJSON export reader `kernel/export.kc`; live LOC in the generated table above). Every function has a `CONTRACT` header; all 23 proof obligations in [CORRECTNESS.md](CORRECTNESS.md) are discharged in prose ([doc/proofs/](doc/proofs/)), and all 22 KC obligations have sorry-free Lean 4 mechanisations in [meta/proofs/](meta/proofs/) instantiated against the `KC.Eval`-free declarative type theory [DeclTT.lean](meta/proofs/DeclTT.lean) (`O_END_TO_END_concrete_kernel_sound`).
- **Three independent reference interpreters** + **untrusted SBCL compiler** (`kc/compile.lisp`), verified byte-for-byte by `make kc-diff` (this defends against *runtime and compiler* bugs, not *specification* bugs, since all four paths execute `kernel/*.kc`; see live LOC in the generated table above):
  - `kc/ref/interp.lisp` (minimal Common Lisp reference interpreter, `--certify`)
  - `kc/ref/interp.py` (minimal Python reference interpreter)
  - `kc/ref/interp.c` (standalone C11 reference interpreter with mid-run copying GC, axiom reporting, and `--no-axioms`, `--certify-c`, zero SBCL/CL dependency).
- **Certification:** `--certify` re-reads and re-checks the export on `kc/ref/interp.lisp`; `--certify-c` runs the standalone C11 interpreter (`build/kc-interp`) in a subprocess, removing SBCL from the certified trust chain.

```sh
lean4lisp check --engine cl FILE               # CL kernel (default, streaming)
lean4lisp check --engine kc FILE               # KC kernel, compiled to SBCL
lean4lisp check --engine kc-ref FILE           # KC kernel on the Lisp reference interpreter
lean4lisp check --engine kc --reader kc FILE   # read the export file with kernel/export.kc
lean4lisp check --certify FILE                 # re-read & re-check via kc/ref/interp.lisp
lean4lisp check --certify-c FILE               # re-read & re-check via C11 build/kc-interp (no SBCL)
build/kc-interp --check-export FILE [--no-axioms] kernel/*.kc  # standalone C11 certified checker
make kc-c         # compile build/kc-interp (C11, -Wall -Wextra)
make kc-test      # Lisp tests of the KC paths, then the level benchmark
make kc-diff      # CL ref, Python ref, C11 ref and compiled path must agree (4-way)
make kc-kernel-bench   # CL vs KC kernels on the unit corpus and the arena corpus
make kc-reader-diff ARENA_DIR=corpus/arena   # CL vs KC export reader on the arena corpus
python3 -I kc/ref/interp.py kernel/level.kc kc/test/programs/level.kc --call t-dist
```

## Verdicts

| Verdict | Meaning | Exit code |
|---|---|---|
| ACCEPTED | Valid in the reported environment, relative to the reported axioms. | 0 |
| REJECTED | Violates a kernel rule, is malformed, or breaks the axiom policy. | 1 |
| UNKNOWN | Unsupported construct, resource limit, or dependency on a failure. | 2 |
| UNKNOWN (internal) | Internal error. | 3 |
| UNKNOWN (input) | The input file cannot be read or parsed. | 4 |

Codes 0, 1 and 2 match the Lean Kernel Arena contract.

## Quick start

You need SBCL. You can also run `nix develop` to get it.

```sh
make test                                     # full test suite
make exe                                      # build build/lean4lisp (8 GiB heap)
make exe EXE_HEAP=49152                       # same, 48 GiB heap (full Mathlib)
./build/lean4lisp check examples/accept-basics.l4l
./build/lean4lisp check --no-axioms examples/accept-basics.l4l
./build/lean4lisp rules                       # list the inference rules
make tcb-size                                 # trusted code size
L4L_MUTANT_JOBS=8 make mutants                # parallel fail-fast mutation testing (~36 min)
```

Replay a failing property test deterministically:

```sh
L4L_SEED=12345 L4L_TEST=prop-defeq make test
```

## Documents

| Document | Content |
|---|---|
| [SPECIFICATION.md](SPECIFICATION.md) | The logical rules the checker implements, with ambiguities. |
| [ARCHITECTURE.md](ARCHITECTURE.md) | Design and decision records. |
| [SOUNDNESS.md](SOUNDNESS.md) | Trusted computing base, invariants, risk register. |
| [ROADMAP.md](ROADMAP.md) | Milestones and exit criteria. |
| [CORRECTNESS.md](CORRECTNESS.md) | Proof obligations (23/23 prose; 22/22 KC mechanized + self-verified) and audit structure. |
| [doc/proofs/](doc/proofs/) | Written prose soundness proofs for `kernel/*.kc` and `kc/ref/`. |
| [meta/proofs/](meta/proofs/) | Mechanized Lean 4 v4.36.0 soundness proofs directly over the exported KC AST (`O_END_TO_END.lean`). |
| [doc/CHECKPOINT.md](doc/CHECKPOINT.md) | Chronological work-package log and benchmark history. |
| [doc/TRACEABILITY.md](doc/TRACEABILITY.md) | Generated rule-to-code table. |
| [doc/research/](doc/research/) | Research notes on the export format, the Arena and the kernel rules. |

## Architecture

```mermaid
flowchart TB
    subgraph INPUTS["Inputs"]
        NDJSON["Lean 4 Export 3.1.0 (.ndjson)"]
        L4L["Surface Test Syntax (.l4l)"]
    end

    subgraph SHELL["Imperative Shell - src/shell/ (LEAN4LISP)"]
        CLI["cli.lisp (CLI, engine & policy flags)"]
        SURF["surface.lisp (S-expr reader, untrusted)"]
        CLREAD["json.lisp + export.lisp (CL NDJSON reader, CL-path TCB)"]
        BRIDGE["kc-bridge.lisp (CL structs to KC values)"]
        KCDRV["kc-driver.lisp (KC runner, certify-path TCB)"]
        VERDICT["verdict.lisp (TCB: single ACCEPTED site, axiom policy, exit codes 0-4)"]
    end

    subgraph CL_KERNEL["CL Kernel - src/kernel/ (LEAN4LISP.KERNEL, Prototype & Oracle, CL-path TCB)"]
        CL_BASE["conditions, name, level, expr, env, rules (DEFRULE DSL)"]
        CL_CORE["reduce (WHNF), defeq (conversion), literal (validated Nat/String), infer"]
        CL_DECL["decl, inductive, nested, quot, input"]
        CL_BASE --> CL_CORE --> CL_DECL
    end

    subgraph KC_KERNEL["Canonical KC Kernel - kernel/*.kc (Pure First-Order Calculus, Certified TCB)"]
        KC_READ["export.kc (NDJSON reader in KC)"]
        KC_BASE["name, level, expr, subst, context, env (AVL tree)"]
        KC_CORE["reduce, defeq, literal, infer"]
        KC_DECL["decl, inductive, nested, quot"]
        KC_READ --> KC_DECL
        KC_BASE --> KC_CORE --> KC_DECL
    end

    subgraph KC_BACKENDS["KC Execution Backends - kc/"]
        KC_COMP["compile.lisp + strategy.lisp (Untrusted SBCL compiler, hash-consing & memo)"]
        KC_LISP["ref/interp.lisp (Trusted CL reference interpreter)"]
        KC_PY["ref/interp.py (Trusted Python reference interpreter)"]
        KC_C["ref/interp.c -> build/kc-interp (Trusted standalone C11 + copying GC, no SBCL)"]
    end

    subgraph META["Untrusted Meta-Layer & Formal Verification - meta/"]
        META_IR["lean4lisp/meta (ast, theory, audit, rewrite, monitor, mutate, optimize, variant)"]
        OBLIG["meta/theory/obligations.sexp"]
        EXPORT_LEAN["export-lean.lisp (KC AST to Lean 4)"]
        PROOFS["meta/proofs/*.lean (DeclTT, O_END_TO_END, DeclTTBridge)"]
        META_IR --> EXPORT_LEAN --> PROOFS
        OBLIG --> META_IR
    end

    subgraph VERIFY["Testing & QA - test/, scripts/, corpus/"]
        TESTS["lean4lisp/test (unit, property, CL/KC diff, TCB static checks)"]
        KCDIFF["kc/test/diff.py (4-way backend differential tests)"]
        MUTANTS["scripts/mutants.py (mutation testing) & traceability.lisp"]
    end

    L4L --> SURF
    NDJSON --> CLREAD
    NDJSON --> KCDRV
    NDJSON --> KC_C
    CLI --> SURF
    CLI --> CLREAD
    CLI --> KCDRV

    SURF --> CL_DECL
    CLREAD --> CL_DECL
    CL_DECL -->|"CONSTANT-INFO or condition"| VERDICT

    SURF --> BRIDGE --> KCDRV
    CLREAD -->|"--reader cl"| BRIDGE
    KCDRV -->|"--engine kc"| KC_COMP
    KCDRV -->|"--engine kc-ref / --certify"| KC_LISP
    KCDRV -->|"--certify-c subprocess"| KC_C
    KC_KERNEL -.->|"executed by"| KC_COMP
    KC_KERNEL -.->|"executed by"| KC_LISP
    KC_KERNEL -.->|"executed by"| KC_PY
    KC_KERNEL -.->|"executed by"| KC_C
    KC_COMP --> VERDICT
    KC_LISP --> VERDICT
    KC_C -->|"exit status / axioms"| VERDICT

    KC_KERNEL -->|"parsed via kc-load-program"| META_IR
    PROOFS -.->|"exported .ndjson self-verified by Lean4Lisp"| NDJSON

    TESTS -.-> CL_KERNEL
    TESTS -.-> KC_KERNEL
    KCDIFF -.-> KC_BACKENDS
    MUTANTS -.-> CL_KERNEL
    MUTANTS -.-> KC_KERNEL
```

## Repository layout

```
src/kernel/   trusted logical core (package LEAN4LISP.KERNEL)
src/shell/    readers, KC bridge and driver, verdicts, CLI (trusted: verdict.lisp, the
              readers for the CL path; kc-driver.lisp for the certified path)
kernel/       the kernel in KC (M1+M2+M3, literals, nested inductives, export reader) and its encoding
kc/           KC reference interpreters (kc/ref/), compiler, differential tests
test/         tests: unit, property, metamorphic, TCB static checks
examples/     small inputs in the test surface syntax (.l4l)
scripts/      build, test, traceability and TCB-size scripts
```
