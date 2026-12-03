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

## WP-KC-INIT: branch `wp-kc-init` (2026-12-03, not committed)

Goal: `--engine kc` on full Init. Three findings, in the order they appeared:

1. **Root cause of the stack exhaustion: a KC strategy defect, not a deep term.** `delta-step` (`kernel/defeq.kc`) lacked the C-CONST branch of ADR-017. For two occurrences of one constant with no arguments and equivalent, not equal, levels (`InvImage` in `Std.IterM.toArray.go`, the first casualty at declaration 478; `PSigma.casesOn` in `Nat.gcd._unary.eq_def`), the same-head branch called `app-congruence?`, which called `defeq` on the same pair again, without end. The CL kernel needs fewer than 50 depth levels on that declaration. Fix: `same-const-equiv?` (C-CONST) before the congruence branch, as in the CL kernel. Test `kc-kernel-lazy-delta-same-constant-equivalent-levels` (CL, KC compiled, KC reference; it failed with OutOfFuel on both KC paths before the fix). Mutants `kc-lazy-const-ignores-levels`, `kc-lazy-const-branch-missing` (both killed).
2. **Frame size of compiled KC (hardening, `kc/compile.lisp`, not trusted).** All KC globals were one LABELS form, one SBCL component, and SBCL gives each function of a component the frame of the largest: 3,944 bytes per KC call. Each global is now compiled on its own (`sb-int:named-lambda` of an uninterned symbol, full calls; tail calls stay tail calls). Test `kc-compiled-frames-are-per-function`: 40 bytes per call against 1,616 bytes with LABELS. Speed unchanged (level bench 44x against 46x of CL). With small frames the endless recursion of finding 1 ended as OutOfFuel for one declaration, not a fatal exit 3 for the whole file. The compiled engine still has no depth limit (SOUNDNESS.md R-KC-2).
3. **S-2 memo bound (ADR-029, Accepted).** After the fix, `ByteArray.utf8DecodeChar?_utf8EncodeChar_append` gave OutOfFuel (10^9 KC steps; 22 more by dependency in the first 15,000). The CL kernel needs 1 to 3 x 10^6 ticks, over 10^7 with `--no-whnf-cache`; KC with 10 times the fuel did not finish in 40 min. Cause: the memo table was emptied at 500,000 entries. The bound is now 2,000,000 in both reference interpreters (and so in the compiled path); `kc-diff` still compares fuel exactly.

Measurements (16 cores, SBCL 2.6.11):

| Input | cl | kc | kc --certify |
|---|---|---|---|
| Init prefix, 100k lines, 1,579 decls | 0.7 s | 14.7 s | 127 s, CERTIFIED |
| Init prefix, 4,300 decls (memo bound 500,000) | 8.7 s | 487 s | 2,789 s, CERTIFIED |
| Full Init, 58,547 decls | 128 s, 4.6 GB, ACCEPTED | partial: 12,133 decls in 2 h 22 min, 3.2 GB (run still going) | not run (see below) |

Full Init with `--engine kc` (final build, memo bound 2,000,000; started 08:20): no crash. After 2 h 22 min, 12,133 of 58,547 declarations: 12,126 ACCEPTED, 0 REJECTED, 7 UNKNOWN: one resource root, `_private.Init.Data.String.Lemmas.Decode.0.String.utf8EncodeChar_lt_utf8EncodeChar_of_utf8Size_lt` (OutOfFuel, about 25 min), and 6 by dependency. Every verdict so far agrees with the CL kernel up to that root. At this rate the full run takes about 10 h or more; it was left running (output `kc-init-4.out` in the session scratchpad). The earlier run with memo bound 10,000,000 (stopped) accepted the first 11,294 declarations in about 70 min, 4.2 GB, and had no verdict on the same root after 45 min.

The remaining root is KC step cost, not a missing rule: the CL kernel accepts it within 3 x 10^5 ticks, also without hints and with either cache off (but not with all three off). On the reduced input (its dependency closure, 2,429 declarations, 7 min) KC calls `infer` 1.7 x 10^7 times, `defeq` 1.1 x 10^7, `whnf` 9 x 10^6, `instantiate-at` 9.5 x 10^6, and the environment lookups 1.5 x 10^8 `int-compare` / 7 x 10^7 `codepoints-compare` / 6 x 10^7 `name-compare` before OutOfFuel at 10^9 steps. A trial that replaced the recursive `defeq` call after each unfolding by a loop step without C-PROOF-IRREL (the ADR-017 loop of the CL kernel) made the run faster (272 s against 433 s) but still OutOfFuel, so it was not kept. Next steps need the user: the fuel model (`*kc-fuel-per-cl-tick*`, which counts each KC call, including term walks and tree lookups) or an inference cache shared across contexts in KC.

`--certify` on full Init was not run: on the 4,300 prefix the reference interpreter took about 4.7 times the compiled engine, so full Init would take roughly 5 times the compiled run, about 2 days at the rate above. The bottleneck is the speed of the KC kernel itself (profile of the utf8 declaration: hash-consing `info`/`kc-equal` and the memo lookups of `instantiate-at`, `whnf` and `infer` take most of the time), not the reader.

Feedback loop: `make test` 92,365 checks, 0 failures (156 s); `make kc-diff` 616 cases, 0 failures; `make traceability` no diff; staleness check of all 429 mutant patterns: none stale; mutants of the touched files (`kernel/defeq.kc`, both interpreters, `kc-driver.lisp`; 30, including the 2 new ones) all killed; the full mutant run (429) was not finished here (started in 4 shards, stopped when the code was briefly changed). TCB: trusted CL 4472 (unchanged); `kernel/*.kc` 3466 -> 3473; certified path 4389 -> 4396; interpreters unchanged in lines (one constant each).

Not run: the Arena corpus (`corpus/arena` is not in this checkout), so `kc-kernel-bench` and the 14 KC Arena stack errors were not re-measured.

## Then (roadmap)

- KC speed on full Init (WP-KC-INIT: see its section; `--certify` on full Init is impractical); fuel by number size.
- Hash-consed cache keys for the perf tests that still decline.
- KC stack depth on the 9 Arena error files: re-measure after WP-KC-INIT (smaller frames, the C-CONST fix).
- Balance the 4 mutant shards: they take from 33 to 70 minutes.
- Std and Mathlib runs (the plan is in doc/research/arena-corpus.md).
- Discharge the CORRECTNESS.md obligations (doc/proofs/O-*.md).

## Resume notes

- SBCL needs `--dynamic-space-size 4096`; the executable build uses 8192. The Makefile and scripts set this.
- Commits are signed through 1Password. If signing fails, stop and unlock 1Password.
- Get the Arena corpus with `make fetch-arena`.
- The 14 KC Arena errors (host stack exhaustion, UNKNOWN) on SBCL 2.6.11 are 5 more than the 9 recorded on the earlier machine.
