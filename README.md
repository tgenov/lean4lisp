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
- Arena (234 files, `perf/magma` skipped, 2026-12-01): `--engine cl` 0 wrong, 102 correct accept, 79 correct reject, 53 declined; `--engine kc` 0 wrong, 106 correct accept, 80 correct reject, 47 declined, 1 timeout (`perf/beta-ladder`, which CL declines at a literal). KC accepts four `perf` files that CL declines for lack of fuel, because of the memo table (ADR-016). `--engine kc --certify`: every accepted file is CERTIFIED; six heavy files time out at 120 s (the reference interpreter re-checks everything).
- Done (2026-12-01): Nat and String literals with validated or reported acceleration (`kernel/literal.kc`; trust modes in the environment, ARCHITECTURE.md ADR-017) and nested inductive types through the auxiliary mutual translation (`kernel/nested.kc`). The differential tests have no allowance: any CL/KC difference fails, including the axioms and extension IDs of accepted declarations.
- Done: inductive types (mutual, reflexive, nested), generated recursors with the I-EXPORT comparison, iota and K-iota, projections, structure and unit eta, and quotients in the KC kernel (`kernel/inductive.kc`, `kernel/quot.kc`), with the sharing strategies of ADR-016 in all three KC paths.
- Not done: the export reader in KC. The Common Lisp reader and `src/shell/kc-bridge.lisp` are still part of the certified trust chain (SOUNDNESS.md §2.4).

```sh
lean4lisp check --engine cl FILE        # CL prototype kernel (default)
lean4lisp check --engine kc FILE        # KC kernel, compiled to SBCL
lean4lisp check --engine kc-ref FILE    # KC kernel on the reference interpreter
lean4lisp check --certify FILE          # then re-check every declaration on the
                                        # KC reference interpreter: CERTIFIED or exit 3
make kc-test      # Lisp tests of the KC paths, then the level benchmark
make kc-diff      # CL reference, Python reference and compiled path must agree
make kc-kernel-bench   # CL vs KC kernels on the unit corpus and the arena corpus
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
make exe                                      # build build/lean4lisp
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
src/shell/    readers, KC bridge, verdicts, CLI (trusted: verdict.lisp, the readers;
              kc-bridge.lisp for the certified path)
kernel/       the kernel in KC (M1+M2+M3, literals, nested inductives) and its encoding
kc/           KC reference interpreters (kc/ref/), compiler, differential tests
test/         tests: unit, property, metamorphic, TCB static checks
examples/     small inputs in the test surface syntax (.l4l)
scripts/      build, test, traceability and TCB-size scripts
```
