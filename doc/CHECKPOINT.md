# Checkpoint: 2026-12-02

Work stopped here on request, to free local CPU. Use this note to resume on another machine.

## State of `dev`

`dev` is pushed and green in CI (run 46694825821: test, nix, 4 mutant shards). It contains:

- **WP-J: conversion strategy and performance (CL prototype).** ADR-017 to ADR-021; ADR-022 tried and rejected.
  - `Init.Data.Nat.Gcd` is ACCEPTED.
  - Full Init finishes in `--nat-extension assume` mode: 58,526 ACCEPTED, 0 REJECTED, 21 UNKNOWN (resource limits).
  - In the default `validated` mode, full Init does not finish. `Nat.div`, `Nat.mod`, `Nat.land` and `Nat.shiftRight` are not validated yet.
- **WP-K1: literals (M2-LIT) and nested inductives (I-NESTED) in KC.** ADR-023.
  - The differential tests compare the CL and KC kernels with no allowance.
  - The reference interpreters have a budget of 460 lines each, which a test enforces.
- **CI.** The mutants run in 4 parallel shards (`L4L_MUTANT_SHARD=i/n`).

Local checks on the merged tree:

| Check | Result |
|---|---|
| `make test` | 38,010 checks, 0 failures |
| `make kc-diff` | 0 failures |
| `make traceability` | no diff |

Arena on the merged build (60 s timeout, `--jobs 4`), with 0 wrong verdicts. Where both kernels decide a test, they agree:

| Engine | Correct accept | Correct reject | Declined | Error | Timeout |
|---|---|---|---|---|---|
| cl | 123 | 93 | 5 | 0 | 17 |
| kc | 120 | 92 | 1 | 9 | 16 |

The KC errors are host stack exhaustion. The verdict is UNKNOWN, never accept.

## WP-R: merged into `dev` (2026-12-02, not pushed)

The export reader in KC (ADR-024) is merged (merge 1f68d60). The CL reader and `kc-bridge.lisp` are now only the differential oracle. `--certify` also compares the axiom and extension sets of each verdict. The interpreter budget is 460 lines plus 90 lines for the JSON step (part i); the user accepted this.

Verified on this machine (SBCL 2.6.11): `make test`, `kc-test`, `kc-diff`, `kc-reader-diff` and the full mutant run all pass; `make traceability` gives no diff. Arena: 0 wrong verdicts with both readers and with `--certify` (README.md *Status*). The branch `wip/wp-r-kc-reader` on origin is now stale.

## Then (roadmap)

- NATOP validation of `div` and `mod`, so that full Init finishes in `validated` mode.
- Hash-consed cache keys for the perf tests that still decline.
- KC stack depth on the 9 Arena error files.
- Balance the 4 mutant shards: they take from 33 to 70 minutes.
- Std and Mathlib runs (the plan is in doc/research/arena-corpus.md).
- Discharge the CORRECTNESS.md obligations (doc/proofs/O-*.md).

## Resume notes

- SBCL needs `--dynamic-space-size 4096`; the executable build uses 8192. The Makefile and scripts set this.
- Commits are signed through 1Password. If signing fails, stop and unlock 1Password.
- Get the Arena corpus with `make fetch-arena`.
- `make kc-test` needs `TMPDIR` set: `kc/test/level-bench.lisp` writes to `$TMPDIR` and fails when it is unset.
- The 14 KC Arena errors (host stack exhaustion, UNKNOWN) on SBCL 2.6.11 are 5 more than the 9 recorded on the earlier machine.
