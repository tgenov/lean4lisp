# Checkpoint: 2026-12-01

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

## Work in progress: WP-R (the export reader in KC, ADR-024)

The branch is `wip/wp-r-kc-reader` on origin (local worktree branch `worktree-agent-aab3acff5360e31e7`). It is **not reviewed and not verified**. The agent stopped while it was updating the documents (SOUNDNESS.md was next).

Goal: remove the CL reader (`src/shell/json.lisp`, `src/shell/export.lisp`) and the bridge (`src/shell/kc-bridge.lisp`) from the certified trust chain. A certified verdict must then depend only on these items:

- the reference interpreter;
- a minimal JSON-to-value step, specified in calculus.md §9 item 6a. It stays as assumption A-JSON;
- `kernel/*.kc`.

The CL reader stays as the differential oracle.

Done on the branch (first commit 4874f20, then the WIP checkpoint cb75905):

- `kernel/export.kc` (about 1,050 lines);
- a JSON step in both interpreters;
- `src/shell/kc-driver.lisp`;
- `test/test-kc-reader.lisp`;
- `kc-read-*` mutants;
- `make kc-reader-diff` (`kc/test/reader-diff.lisp`);
- partial document updates.

To do before the merge:

1. Finish the documents: SOUNDNESS.md (TCB table row 6, risks), CORRECTNESS.md (O-READ-1, A-JSON), ARCHITECTURE.md (ADR-024), ROADMAP.md.
2. Run `make test`, `make traceability`, `make kc-test`, `make kc-diff` and `make kc-reader-diff`, plus every `kc-read-*` mutant (`python3 scripts/mutants.py kc-read`).
3. Check the interpreter line budget (460 lines) and `make tcb-size`.
4. Run the Arena with the KC reader: 0 wrong verdicts, and no difference from the CL reader.
5. Review the branch for removed tests or mutants. Then merge into `dev` with a signed merge.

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
