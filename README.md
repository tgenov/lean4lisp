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

Milestone 1 is complete: a minimal dependent type theory. It has:

- sorts with universe polymorphism and a complete level decision procedure;
- dependent functions, lambda, application and let;
- locally nameless binding;
- weak-head reduction (beta, zeta, delta) with fuel;
- definitional equality (congruence, lazy delta, eta);
- axioms, definitions and theorems;
- transitive axiom tracking and an axiom policy.

The checker reads the Lean export format 3.1.0 (NDJSON): `lean4lisp check FILE.ndjson`, or `lean4lisp check --format ndjson -` for standard input.

Milestone 2 added proof irrelevance and opaque declarations. Not implemented yet: inductive types, quotients, literals and projections. These constructs give the verdict **UNKNOWN**, never ACCEPTED. See [ROADMAP.md](ROADMAP.md).

## KC: the kernel calculus

The trusted kernel is moving into KC, a minimal calculus specified in [doc/design/calculus.md](doc/design/calculus.md) (ARCHITECTURE.md ADR-015). Status:

- Done: two independent reference interpreters (`kc/ref/interp.lisp`, `kc/ref/interp.py`), a compiler from KC to SBCL (`kc/compile.lisp`, not trusted), and a differential harness that compares the three paths byte for byte.
- Done: the KC kernel for the Milestone 1 and 2 fragment (`kernel/*.kc`, encoding in [kernel/encoding.md](kernel/encoding.md)): names, levels, locally nameless expressions with de Bruijn levels for free variables, an AVL environment, whnf, definitional equality (lazy delta, eta, proof irrelevance), inference, and axiom, definition, theorem and opaque declarations with axiom tracking. Every function has a CONTRACT header (CORRECTNESS.md).
- Done: engine selection and certification in the CLI. The differential tests give the same verdict on the CL and KC kernels for the whole unit corpus, the M3 test inputs, generated terms and the export fixtures.
- Arena (234 files, `perf/magma` skipped, timeout 120 s, after the KC port of M2-LIT and I-NESTED, 2026-12-01; timeouts run again alone): mode validated: `--engine cl` 0 wrong, 119 correct accept, 90 correct reject, 21 declined, 4 timeout; `--engine kc` 0 wrong, 121 correct accept, 92 correct reject, 2 declined, 10 error, 9 timeout. Mode assume: cl 0 / 120 / 91 / 22 declined / 1 timeout; kc 0 / 123 / 92 / 1 declined / 7 error / 11 timeout. No test is decided differently by the two kernels. KC decides six files that CL declines (memo table, ADR-016); CL decides `perf/beta-ladder` and `perf/let-ladder` (validated) and `perf/prop-struct-projections` (assume), which KC does not finish in 120 s. The KC "error" files (exit 3) are inputs that CL declines at its recursion depth limit: the compiled KC path exhausts the host stack, and the verdict layer then treats the image as unreliable (V-3, SOUNDNESS.md R-KC-2). `--engine kc --certify`: every accepted file that finishes is CERTIFIED (116 in the full run; 6 more after a run alone); `perf/prop-struct-projections` (accepted by KC in about 105 s) does not finish certification in 1200 s, because the reference interpreter checks everything again.
- Done (2026-12-01): Nat and String literals with validated or reported acceleration (`kernel/literal.kc`; trust modes in the environment, ARCHITECTURE.md ADR-023) and nested inductive types through the auxiliary mutual translation (`kernel/nested.kc`). The differential tests have no allowance: any CL/KC difference fails, including the axioms and extension IDs of accepted declarations.
- Done: inductive types (mutual, reflexive, nested), generated recursors with the I-EXPORT comparison, iota and K-iota, projections, structure and unit eta, and quotients in the KC kernel (`kernel/inductive.kc`, `kernel/quot.kc`), with the sharing strategies of ADR-016 in all three KC paths.
- Done (2026-12-02, ADR-025, ADR-027): NATOP-VALID validates all 14 accelerated Nat operations in both kernels (`div`, `mod`, `shiftRight` by their fuel recursion; `gcd`, `land`, `lor`, `xor` by the step of `WellFounded.Nat.fix.go`), so in mode `validated` they compute on literals with no assumption, and `--certify` agrees on inputs that compute with them.
- Done (2026-12-02, ARCHITECTURE.md ADR-024, ROADMAP.md WP-R): the export reader in KC (`kernel/export.kc`, SPECIFICATION.md §8.7) after a fixed JSON step in each reference interpreter (calculus.md §10 C-14). A CERTIFIED verdict now depends on the reference interpreter with its JSON step, `kernel/*.kc`, the driver `src/shell/kc-driver.lisp` and `verdict.lisp`; the Common Lisp reader and `kc-bridge.lisp` are the differential oracle (SOUNDNESS.md §2.4). Arena with the KC reader (2026-12-01, `--engine kc`, 60 s, `--jobs 4`, SBCL 2.6.11): 122 correct accept, 92 correct reject, 0 wrong, 14 error (host stack exhaustion, verdict UNKNOWN), 10 timeout; the same class as `--reader cl` on all 238 tests. Arena with `--certify` (2026-12-02, `--engine cl`, same settings): 208 CERTIFIED (116 accept, 92 reject), 0 wrong, 27 timeout, 3 not certified (the CL engine gives UNKNOWN [resource] where the reference run accepts; exit 3).

```sh
lean4lisp check --engine cl FILE        # CL prototype kernel (default)
lean4lisp check --engine kc FILE        # KC kernel, compiled to SBCL
lean4lisp check --engine kc-ref FILE    # KC kernel on the reference interpreter
lean4lisp check --engine kc --reader kc FILE   # read the export file with kernel/export.kc
lean4lisp check --certify FILE          # then read the file again with kernel/export.kc and
                                        # re-check every declaration on the KC reference
                                        # interpreter: CERTIFIED or exit 3
make kc-test      # Lisp tests of the KC paths, then the level benchmark
make kc-diff      # CL reference, Python reference and compiled path must agree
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
make mutants                                  # curated mutation testing (~2 min)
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
| [doc/TRACEABILITY.md](doc/TRACEABILITY.md) | Generated rule-to-code table. |
| [doc/research/](doc/research/) | Research notes on the export format, the Arena and the kernel rules. |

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
