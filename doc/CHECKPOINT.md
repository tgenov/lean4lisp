# Checkpoint: 2026-12-02

Work stopped here on request, to free local CPU. Use this note to resume on another machine.

## State of `dev`

`dev` is pushed and green in CI (run 46694825821: test, nix, 4 mutant shards). It contains:

- **WP-J: conversion strategy and performance (CL prototype).** ADR-017 to ADR-021; ADR-022 tried and rejected.
  - `Init.Data.Nat.Gcd` is ACCEPTED.
  - Full Init finishes in `--nat-extension assume` mode: 58,526 ACCEPTED, 0 REJECTED, 21 UNKNOWN (resource limits).
  - In the default `validated` mode, full Init did not finish then (stopped after 80 min).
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

## WP-NATOP-DIV: merged into `dev` (2026-12-02, not pushed)

NATOP-VALID now validates `Nat.div`, `Nat.mod` and `Nat.shiftRight` in both kernels (ADR-025: step equations of `go` on fuel `succ f`, decision bridge, equation terms built by a checked typing builder). Literal steps in the CL kernel charge fuel per 64-bit word (ADR-026, R-RES-3): `perf/gf3-matrix-product` is UNKNOWN [resource] in 0.2 s instead of a fatal heap exhaustion. SOUNDNESS.md: R-LIT-7, R-RES-3, corrected R-RES-2 text and the `call-with-large-stack` claim.

Verified: `make test` 70,855 checks, 0 failures (111 s; 47 s before this work); `kc-test`, `kc-diff`, traceability; all natop mutants killed (2 documented equivalents). Arena, 0 wrong verdicts: default 128/94/15/0/1; `--certify` 117/92/0/3/26. TCB: trusted CL 4127 -> 4335 lines; `kernel/*.kc` 3055 -> 3293.

Open:
- Full Init in `validated` mode: see WP-NATOP-GCD.
- KC fuel counts bignum primitives, not number size: under `--certify` gf3 is a timeout, and KC is much slower than CL on some forged inputs (fuel ratio `*kc-fuel-per-cl-tick*`). Changing it needs an ADR.
- `make test` grew from 47 s to 111 s.

## WP-NATOP-GCD: merged into `dev` (2026-12-02, not pushed)

NATOP-VALID now also validates `Nat.gcd`, `Nat.land`, `Nat.lor` and `Nat.xor` in both kernels (ADR-027): per-operation wrapper and step equations for `WellFounded.Nat.fix`, with `F` and `h` read from the `_unary` helper by T-APP inversion only if the helper was checked with no assumed extension and `fix` has exactly two universe levels. All 14 R-NATOP operations can now be validated. SOUNDNESS.md R-LIT-8.

Verified: `make test` 93,641 checks, 0 failures (129 s; 111 s before this work, after trimming the KC reader suites); `kc-test`, `kc-diff`, `kc-reader-diff`, traceability; all new mutants killed (no new equivalents). Arena unchanged, 0 wrong verdicts: default 128/94/15/0/1; `--certify` 117/92/0/3/26. TCB: trusted CL 4335 -> 4457 lines; `kernel/*.kc` 3293 -> 3461.

Open:
- `--certify` on arena `loop-unfolded-once` and `gf3-matrix-product` times out (KC speed; compiled KC also hits host stack at `Nat.gcd._unary.eq_def`). Where KC finishes, it agrees with CL exactly.
- `prelude-div-mod-thms` lost its compiled and assume runs in the export suite (the natop corpus replays the same preludes).

Full Init in mode `validated` (2026-12-03, `dev` 1b74df7, export by `leanexport Init` of the v4.36.0 toolchain): ACCEPTED 58,526, REJECTED 0, UNKNOWN 21 (5 resource: the `instRxcHasSize_eq` / `instRxiHasSize_eq` lemmas of `Init.Data.Range.Polymorphic.SInt` for Int16/32/64, heap limit or fuel; 16 depend on them), in 208 s wall (189 s CPU, 7.1 GB RSS). Same accepted count as mode `assume`; no `ext:` is reported.

## WP-INIT-SINT: merged into `dev` (2026-12-03, not pushed)

ADR-028: in lazy delta, a side with a free variable is folded by NAT-REDUCE only when the other side cannot unfold by delta (strategy only, both kernels). It removes the 5 resource declines in `Init.Data.Range.Polymorphic.SInt` (iota expanded 2^16 / 2^32 / 2^64 one `Nat.succ` at a time).

**Full Init is ACCEPTED in both modes: 58,547 declarations, 0 REJECTED, 0 UNKNOWN; mode `validated` 131 s, mode `assume` 132 s, 4.6 GB RSS.** `make test` 92,838 checks, 0 failures (127 s); `kc-diff`, traceability, the new mutants; Arena unchanged (0 wrong verdicts).

Open: compiled KC exhausts the host control stack at `Nat.gcd._unary.eq_def` on full Init, so KC (and `--certify`) is not measured on Init.

## Then (roadmap)

- KC on full Init (control stack at `Nat.gcd._unary.eq_def`; fuel by number size).
- Hash-consed cache keys for the perf tests that still decline.
- KC stack depth on the 9 Arena error files.
- Balance the 4 mutant shards: they take from 33 to 70 minutes.
- Std and Mathlib runs (the plan is in doc/research/arena-corpus.md).
- Discharge the CORRECTNESS.md obligations (doc/proofs/O-*.md).

## Resume notes

- SBCL needs `--dynamic-space-size 4096`; the executable build uses 8192. The Makefile and scripts set this.
- Commits are signed through 1Password. If signing fails, stop and unlock 1Password.
- Get the Arena corpus with `make fetch-arena`.
- The 14 KC Arena errors (host stack exhaustion, UNKNOWN) on SBCL 2.6.11 are 5 more than the 9 recorded on the earlier machine.
