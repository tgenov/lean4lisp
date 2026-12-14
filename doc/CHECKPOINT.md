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

## WP-KC-INIT: merged into `dev` (2026-12-03, not pushed)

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

## WP-KC-HINTS: merged into `dev` (2026-12-03, not pushed)

Goal: the KC kernel's lazy delta follows the reducibility hints, as the CL kernel does (ADR-019; strategy only, no new ADR, see the KC note in ADR-019).

- `kernel/defeq.kc`: `delta-class` (2 abbreviation, 0 theorem or opaque hint, 1 otherwise), `delta-order` ((GT)/(LT)/(EQ), the decisions of the CL `delta-order`), and in `delta-step` the same-head congruence shortcut only in class 1. `kernel/env.kc`: accessor `constant-hint`. Contracts in `reduce.kc` (`delta-info`), `decl.kc` (`check-hint`) and `kernel/encoding.md` no longer say that nothing reads the hint. `--no-hints` is CL only (documented in `src/shell/cli.lisp`).
- Tests: `kc-kernel-delta-order-follows-hints` (white box: KC `delta-order`, compiled and reference, against CL `delta-order` on the 49 ordered pairs of 7 constants of every class), `kc-kernel-lazy-delta-follows-hints` (CL, KC compiled, KC reference, fuel 20,000: three theorems that are cheap in the reference order and exhaust the fuel in another; with `*use-hints*` NIL the CL kernel gives UNKNOWN on `t-cong`).
- Mutants (9 new, all killed): `kc-delta-congruence-any-class`, `kc-delta-order-class-swapped`, `kc-delta-order-ignores-class`, `kc-delta-order-height-in-every-class`, `kc-delta-order-height-swapped`, `kc-delta-class-abbrev-regular`, `kc-delta-class-opaque-regular`, `kc-delta-class-theorem-regular`, and in CL `lazy-delta-congruence-any-class`.

Measurements (compiled KC, exact fuel; before = `dev` 57a3171):

| Input | before | after |
|---|---|---|
| `_private.Init.Data.String.Lemmas.Decode.0.String.utf8EncodeChar_lt_utf8EncodeChar_of_utf8Size_lt` | UNKNOWN, OutOfFuel (10^9), 473 s | ACCEPTED, 1,557,170 fuel, 0.52 s |
| its dependency closure (2,429 decls) | UNKNOWN, 1.37 x 10^9 fuel, 674 s | ACCEPTED, 3.65 x 10^8 fuel, 177 s |
| the same closure, `--engine kc --certify` | not run | KC engine: ACCEPTED; certify phase: no final result recorded |
| ADR-029 input (2,905 decls) | ACCEPTED, 1,116,788,393 fuel, 1037 s | ACCEPTED, 896,381,961 fuel (-20 %), 753 s |
| of which `ByteArray.utf8DecodeChar?_utf8EncodeChar_append` | 620.7 M | 401.9 M |

Arena (60 s timeout, loaded machine; KC before and after ran side by side with `-j 3`, `--certify` and default with `-j 4`). Counts: `--engine kc` 121/92/0/0/25 before and after; `--certify` 117/92/0/1/28 before and after; default (CL, unchanged code) 127/94/12/0/5 before, 126/94/10/0/8 after (load). WRONG ACCEPT 0 in every run. Every test whose class changed (time in s):

| Test | kc before | kc after | certify before | certify after | default before | default after |
|---|---|---|---|---|---|---|
| perf/proj-cheap-struct | acc 0.7 | timeout | acc 11.2 | timeout | acc 4.5 | acc 8.5 |
| perf/proj-app-lazy-delta | acc 0.5 | timeout | acc 19.5 | timeout | acc 14.4 | acc 17.7 |
| perf/proj-applied-struct | acc 0.5 | timeout | timeout | timeout | declined 50.3 | timeout |
| perf/let-fold | timeout | acc 1.7 | timeout | acc 12.8 | acc 0.1 | acc 0.2 |
| perf/proj-lazy-struct | timeout | acc 0.2 | timeout | acc 1.7 | acc 0.0 | acc 0.1 |
| perf/ite-taken-branch | timeout | acc 45.2 | timeout | timeout | acc 1.9 | acc 2.1 |
| perf/magma-list-deep-n21 | timeout | timeout | timeout | timeout | acc 42.4 | timeout |
| perf/unfold-before-literal-fallback | timeout | timeout | timeout | timeout | declined 52.0 | timeout |

The last two rows, and the default column of `proj-applied-struct`, are load noise (the CL kernel did not change). The three projection tests are the known trade-off of ADR-019 (KC note, accepted by the user). The CL kernel with hints takes 6.9 s, 11.7 s and 50.6 s (UNKNOWN) on them, against 0.06 s with `--no-hints`. KC is slower, so it times out. Cause: the projection function is an abbreviation, so it unfolds to a projection whose structure R-PROJ puts in whnf with delta.

`make fetch-arena` failed here because the upstream tarball bytes changed; fixed in Cleanups below (the tests did not change).

## WP-KC-MEMO: merged into `dev` (2026-12-03, not pushed)

Goal: a faster compiled KC engine (`--engine kc`) with exactly the fuel of the reference interpreters. ADR-030 (Accepted). Untrusted code only: the interpreters, `kernel/*.kc` and the driver are unchanged.

The profile of WP-KC-INIT put about 85 % of the compiled engine's time in part (g) of `kc/ref/interp.lisp`, which the compiled path reused (an EQ table node -> (hash closure-flag), rehashed after each GC that moves its keys; a memo bucket search with `kc-equal`). The compiled path now has its own S-1/S-2 in `kc/strategy.lisp`:

- A node inside a compiled run is `#(C v1..vk INFO TWIN)`: hash and closure bit are computed once, when the node is built; the fields keep their indices. `cnode-K` looks the node up in an open-addressing table before it allocates, so a hit makes no garbage. The table is emptied at 1,000,000 nodes (S-1 is best effort: equality is EQ, else unequal INFO, else a structural walk).
- One open-addressing memo table per `define-memo` function, a single store counter, emptied at run start and at `*memo-limit*` (2,000,000), as C-13 says. On a miss the probe position is kept for the store if the table did not change in between.
- `kc-compiled-run` imports its arguments and exports its result; the export keeps a twin per node, and the twins near the root of a result are found again when the driver passes them back (the KC environment), so both directions cost O(new nodes). It returns the fuel used as a second value.

Fuel and memo behaviour: only the memo hit/miss decisions and the store counter decide fuel (C-13 now says so); the S-1 bound and the hash function only change time. Evidence:

- Per declaration, name, KC fuel and status are identical between the old and the new compiled engine on adr29 (the 2,905-declaration closure of `ByteArray.utf8DecodeChar?_utf8EncodeChar_append`; total 1,116,788,393 KC steps), the first 4,400 declarations of `Init` (2,074,215,867 steps; also with `--reader kc`, 2,270,912,812 steps with the reader runs), the first 1,579 (`init-100k`) and the first 5,593 of the 12,000 prefix; also with S-1 bounds of 500,000 and 4,000,000. Identical fuel per declaration means identical verdicts. The old engine with the info bound lowered from 2,000,000 to 50,000 gave the same fuel on the 802 declarations it reached (it is much slower), so the info bound only changed time.
- KC reference interpreter: every compiled run of the first 400 declarations of `Init`, re-run on `kc-run` with the same arguments at the fuel F that the compiled run used, gives the same printed result, and at F-1 OutOfFuel: 800 runs (check and env-lookup) with the CL reader, 803 runs with `--reader kc` (also read-header, read-lines, read-items); 0 differences.
- Tests: `kc-compiled-memo-agrees` (random calls of `kc/test/programs/memo.kc`, memo bounds down to 1, S-1 bounds down to 1 on the compiled path, info bounds down to 10 on the reference: F is exact on both paths), `kc-compiled-memo-store-after-clear` (the kept probe position is not used after a clear), `kc-compiled-values-cross-the-boundary` (layout, sharing and the import map), `kc-compiled-does-not-redefine-reference` (a first draft named its hash function MIX and so replaced the one of part (g) in the image; the test failed on that draft), and `memo.kc` in `make kc-diff` (20 exact fuel boundaries on all three paths). Nine permanent mutants `kc-strategy-*` in `scripts/mutants.py` (no clear at the memo bound, a store counted twice, the closure flag of a node ignored, no structural fallback, the kept probe position used after a clear, a different hash for imported nodes, a memo key of the first argument only, closure arguments memoised, no clear at run start), all killed. An abort that stores nothing has no mutation point: an abort is a THROW past the store, and it ends the run.

Measurements (compiled engine, `meas.lisp` in the session scratchpad; old and new runs concurrent on a loaded 16-core machine, load 15 to 22, so absolute times are pessimistic):

| Input | old: wall, RSS | new: wall, RSS | speedup |
|---|---|---|---|
| adr29, 2,905 decls | 1,193 s, 2.7 GB | 283 s, 3.4 GB | 4.2x |
| of which `utf8DecodeChar?_utf8EncodeChar_append` | 843 s | 167 s | 5.0x |
| `Init` prefix, 4,400 decls | 2,010 s, 2.9 GB | 432 s, 3.4 GB | 4.7x |
| `Init` prefix, 12,000 decls | first 5,593 decls: 2,872 s (stopped) | 1,107 s, 4.6 GB (first 5,593: 664 s) | 4.3x on the first 5,593 |
| `Init` prefix, 1,579 decls (`init-100k`) | 25.9 s, 1.5 GB | 6.3 s, 1.3 GB | 4.1x |
| `Init` prefix, 4,400 decls, `--reader kc` (not concurrent; total fuel with the reader runs identical, 2,270,912,812) | 1,002 s, 3.1 GB | 284 s, 3.8 GB | 3.5x |
| level bench (`make kc-bench`), slowdown against the CL kernel | 51x | 8.6x | 6x |

The 12,000 prefix ends UNKNOWN as in WP-KC-INIT: `String.utf8EncodeChar_lt_utf8EncodeChar_of_utf8Size_lt` uses exactly its budget of 10^9 KC steps (OutOfFuel in 71 s; about 25 min before), and its dependents are not checked; the other 11,994 checks are ACCEPTED. The old engine was stopped after 5,593 declarations (fuel identical on all of them); the WP-KC-INIT run, on a less loaded machine, took 2 h 22 min for 12,133 declarations. The release executable (8 GiB heap) checks the 4,400 prefix in 270 s, 3.5 GB RSS, ACCEPTED, and `--engine kc --certify` on `init-100k` gives CERTIFIED (1,579 declarations; executable built before the last two edits, the S-1 bound and the removed fixnum declaration of the fuel).

RSS is higher because an exported value lives twice (internal node and twin), for example the KC environment, and the memo tables keep their size between runs. Profile of the new engine on adr29 (sb-sprof, CPU): memo lookups 37 % with the key comparisons, hash-consing lookups 26 % (both mostly cache misses in large tables), structural comparison of equal nodes that are not EQ 11 % (S-1 is emptied at 1,000,000 nodes; 4,000,000 gave the same time and 0.6 GB more RSS), the kernel bodies most of the rest; garbage collection 64 s of 283 s.

Arena (pinned corpus copied from the wp-kc-hints worktree, 238 tests, `-j 3`, 60 s), compared per test with the dev baseline without hints (`--engine kc` and `--certify`, the latter run there with `-j 4`):

- `--engine kc`: 0 wrong accepts; correct accept 121 -> 126, correct reject 92 -> 92, timeout 25 -> 15, error 0 -> 5; total wall 549 s -> 435 s. Five timeouts became accepts (`perf/app-lam`, `beta-ladder`, `let-ladder`, `prop-struct-projections`, `shared-subterm`). Five timeouts became errors (`perf/proj-applied-struct-bad`, `proj-applied-struct-arg-bad`, `unfold-before-literal`, `-bad`, `-fallback`): heap exhaustion (8 GiB) in `slowA`, exit 3, UNKNOWN. The old engine ends the same way, only later: `unfold-before-literal` with the old executable and no timeout exhausts the heap after 92 s (8.5 GB RSS), exit 3. The compiled engine still has no heap guard (ADR-029).
- `--certify` (CL engine, then the KC reference interpreter; neither changed here): 0 wrong accepts; accept 117, reject 92 unchanged; `perf/proj-applied-struct` timeout -> error (it now finishes in 42 s: CL engine UNKNOWN [resource], reference ACCEPTED, so CERTIFICATION FAILED, as `perf/discarded-argument-match` in both runs). No correct verdict changed.
- `make kc-reader-diff`: 238 files, 226 also on the reference interpreter, 0 differences.

Feedback loop (final tree): `make test` 94,339 checks, 0 failures (84 s); `make kc-diff` 636 cases, 0 failures (20 new: `memo.kc`); `make traceability` no diff; `make tcb-size` unchanged (trusted CL 4,472; `kernel/*.kc` 3,473; certified path 4,396); mutants `kc-strategy-*` (9) and `kc-lazy-const-*` (2) killed; the full mutant run was not started here. Not run: `kc-kernel-bench`.

## Cleanups: merged into `dev` (2026-12-03, not pushed)

- `make fetch-arena`: the arena rebuilt the live tarball (arena revision 215fcdc4, 2026-12-03) with the same 238 test files byte for byte; only tar mtimes, commit URLs in `results.json`, four checker versions and two `rpylean` results changed. No test was added, removed or changed, and no expected outcome changed (all 278 tests in `results.json`). Upstream has no immutable URL for the live set (only the release `round-2026-09`; the site is built by a workflow, and workflow artifacts expire). `scripts/fetch-arena.sh` now pins a corpus digest (sha256 of the sorted `<sha256>  <path>` lines of `good/` and `bad/`, so the expected verdicts are in it), checks it in a temporary directory before it replaces `corpus/arena/`, and also checks it on a re-run. Byte pins are optional (`ARENA_TARBALL_SHA256`, `ARENA_RESULTS_SHA256`). The Arena baselines stay valid: the corpus is the same.
- `infer-cache-not-reset-on-stage` was in EQUIVALENT but is killed deterministically (about 90 s alone, seeds 1 and 7, not a timeout) by `nested-prop-block-eliminates-into-prop` and `kc-kernel-m3-corpus-agrees`: the nested translation stages the original block in `ext3`, a sibling of the translated block's `ext2`, so the ENV-2 argument ("the environment only grows") does not hold without the reset. Moved to MUTANTS; SOUNDNESS.md R-CACHE-2 names it. The old justification ("a type derived in E stays valid in every extension of E") missed the sibling extension; when the mutant became killable was not determined.

## Full Init on both kernels (2026-12-03, dev bb2f253)

- CL: ACCEPTED, 58,547 declarations, about 131 s (160 to 170 s on a loaded machine), 4.6 GB.
- `--engine kc` (WP-KC-INIT + WP-KC-HINTS + WP-KC-MEMO): ACCEPTED, 58,547 declarations, 0 REJECTED, 0 UNKNOWN, 36 min 47 s wall, 5.4 GB max RSS (loaded machine). Before WP-KC-INIT: stack exhaustion after 26 s.
- `--certify` on full Init: not measured; the reference interpreter has none of the WP-KC-MEMO speed-up.

## WP-CHEAP-PROJ: parked on branch `wp-cheapproj` (2026-12-04, not merged; user decision)

A port of the reference kernel's cheap projections (v4.36.0 `cheap_proj`, `try_unfold_proj_app`, `lazy_delta_proj_reduction`) to both kernels, ADR-031 (Proposed, only on the branch; three deviations: a structure-like guard, a widened ADR-028 fold guard, a CL cache path for projection-free cheap results). Arena WRONG ACCEPT 0; `perf/proj-cheap-struct` decided at once in all modes (CL 8.5 s -> 0.0 s; KC and `--certify` timeout -> accept); `perf/proj-app-lazy-delta` and `perf/proj-applied-struct` stay slow, as in the reference kernel (lean4#16613); CL default 126/94/10/8 -> 128/94/15/1; full Init unchanged (CL and KC both still ACCEPTED, no faster). Cost: trusted CL 4,472 -> 4,600 (+128), `kernel/*.kc` +63. Not merged: auditability comes before performance, and the gain is mostly one Arena test. Revisit if Std or Mathlib needs it; the branch holds the code, tests, 28 mutants, ADR-031 with the quoted reference lines, and the measurements in its own CHECKPOINT section.

## WP-STD: Std and Mathlib runs (2026-12-04, worktree `wp-std`, not merged)

Exports (v4.36.0 toolchain, `leanexport`): `Std` 558 MB, 10.1 M lines, 96,627 declarations (23.6 s, 1.4 GB). Mathlib: Lake project `/home/todor/Code/mathlib-export` (outside the repo) pinning mathlib4 tag `v4.36.0` (commit fc4f59e5); `lake update` ran `cache get` (9,117 files, `.lake` 7.4 GB). `Mathlib.Logic.Basic` does not exist at this commit; `Mathlib.Algebra.Group.Defs` 512 MB, 113,762 declarations (25.6 s, 1.6 GB); `Mathlib.Data.Real.Basic` 818 MB, 190,668 declarations (54.7 s, 2.7 GB). The Mathlib exports are in `/home/todor/Code/mathlib-export/exports/`, not in `corpus/` (`scripts/mutants.py` copies `corpus/` for every mutant).

Findings and fixes (both kernels):

1. **ADR-032 (Accepted, strategy only): R-IOTA-K before the whnf of the major premise**, as the reference kernel (`inductive.h`). Std had 21 UNKNOWN roots in `Std.Time` (heap or depth limit; 170 by dependency): `by decide +kernel` on `Rat` with `3600000000000`; our iota evaluated the proof under `Eq.rec` (`Nat.eq_of_beq_eq_true`, `Nat.rec` on 10^9, one `Nat.succ` per step) before trying K. The compiled KC engine died of heap exhaustion at the same declaration (exit 3; every later verdict "image is unreliable"). Test `kc-kernel-iota-k-before-whnf` (three engines, fuel 20,000); mutants `iota-k-after-whnf`, `kc-iota-k-after-whnf`.
2. **ADR-033 (Accepted 2026-12-05 by the user, typing rule): T-PROJ on recursive structures.** The Mathlib module gave 25 REJECTED, all `[INFER-PROJ] … is not a structure-like inductive type`: projections of 8 structures with a recursive (mostly nested) block from Lean, Lake and Mathlib (`Lean.Language.SnapshotTree`, `Lean.Doc.Part`, `Lake.BuildTrace`, `Mathlib.Tactic.Translate.ArgReorder`, …). The reference `infer_proj` has no `isRec` test. T-PROJ now needs one constructor and zero indices (`projectable-val`, `projectable?`); the eta rules keep the non-recursive condition. SOUNDNESS.md R-PROJ-1; test `r-proj-1-projections-out-of-recursive-structures` (also on KC via the M3 corpus replay); mutants `projectable-allows-many-ctors`, `proj-needs-non-recursive` and `kc-` versions; `kc-structure-like-*` patterns updated.

Results (CL engine, 16 cores; "loaded" = other runs in parallel):

| Input | Build | ACCEPTED | REJECTED | UNKNOWN (roots) | Wall | Max RSS |
|---|---|---:|---:|---:|---:|---:|
| Std | dev 77a450d | 96,220 | 0 | 407 (23) | 10:49 | 8.0 GB |
| Std | WP-STD | 96,411 | 0 | 216 (2) | 4:37 (4:00 with ADR-032 only) | 5.1 GB |
| Std, `--nat-extension assume` | WP-STD | 96,411 | 0 | 216 (2) | 6:30 loaded | 5.1 GB |
| Mathlib.Algebra.Group.Defs | dev 77a450d | 113,510 | 25 | 227 (21) | 10:15 | 7.3 GB |
| Mathlib.Algebra.Group.Defs | WP-STD | 113,749 | 0 | 13 (1) | 4:07 loaded | 4.8 GB |
| Mathlib.Data.Real.Basic | WP-STD | 190,655 | 0 | 13 (1) | 7:14 loaded | 4.7 GB |
| Init | WP-STD | 58,547 | 0 | 0 | 2:58 loaded | 4.65 GB |

Remaining UNKNOWN roots (all [resource], fuel 10^7 per declaration):

- `Std.Tactic.BVDecide.BVExpr.bitblast.blastAdd.go._unary.eq_def` and `…mkOverflowBit.go._unary.eq_def` (214 by dependency for the two together): the equation lemmas of well-founded definitions, near the fuel bound. Observed: on their closure the K-only development image (script) accepted `mkOverflowBit` and not `blastAdd`, the executable the reverse; on full Std the executable gives UNKNOWN for both. The cause of the flip (for example the cache policy under memory pressure, ADR-020) is not verified. Both ACCEPTED with `--fuel 100000000` (closure of 3,506 declarations, 82 s). The parked `wp-cheapproj` build (commit 30aa12d, rebuilt in a scratch copy) accepts that closure in 4 s; on full Std (with ADR-032 patched in, scratch only) it gives 96,512 ACCEPTED, 0 REJECTED, 115 UNKNOWN with 4 other BVDecide roots near the bound (`blastMul.go._unary.eq_def`, `blastClz.go._unary.eq_def`, `blastAdd.go_denote_eq._unary`, `blastUdiv.denote_blastDivSubtractShift_q`), 4:52, 5.4 GB. So cheap projections shift the BVDecide cost but do not remove the class; not merged.
- `_private.Batteries.Data.Char.Basic.0.Char.any._proof_1` (12 by dependency; a `grind` proof): the conversion `Nat.add (c + 57343) 1 ≡ Nat.add c 57344` with `c` free. The same-head argument congruence compares `c + 57343 ≡ c`; to decide it, whnf of `c + 57343` unfolds `Nat.add` (structural recursion through `Nat.below`) and the succ fold of C-NATLIT puts the argument of each `Nat.succ` in whnf, one level per literal step (traced: 40,042 literal expansions above 1,000, about 4,000 nested `whnf` frames at the depth limit; tag `[NAT-SUCC-FOLD]` or `[CONV-REDUCE]`). By reading, the reference kernel does the same steps: its `whnf` calls `reduce_nat` on `Nat.succ a` without a free-variable guard (`type_checker.cpp:668-676, 728`), and its lazy delta also tries argument congruence first; it has a whnf cache and no fuel. Not verified by an experiment. ACCEPTED with `--fuel 100000000` (24 s); cheap projections do not help. So it is a resource limit, not a known strategy difference.

Full Mathlib (`lake env leanexport Mathlib`: 6.3 GB, 721,845 declarations, 7 min 17 s, 14 GB RSS). The release executable has an 8 GiB heap; the CL run used a scratch build of the WP-STD tree with `--dynamic-space-size 40000`, capped at 2 h on the loaded machine. Reading took about 7 min (RSS from `ps` samples: up to 19 GB, then 12 to 16 GB while checking; `/usr/bin/time` measured only the `timeout` parent). In 2 h it reached 264,266 of 721,845 declarations (37 %; the other 63 % are not checked, so "0 REJECTED" covers only this part): 248,737 ACCEPTED, 0 REJECTED, 15,529 UNKNOWN from 215 roots, all `[resource] reduction fuel exhausted` (105 under INFER-APP, 35 CONV-REDUCE, 26 PROJ-REDUCE, …; analysis, `Ideal`, `IntermediateField`, category theory, …). Sample root `HasFTaylorSeriesUpToOn` (closure 14,662 declarations, `lake env leanexport Mathlib -- HasFTaylorSeriesUpToOn`): UNKNOWN at the default fuel and with the cheap-projection build, ACCEPTED with `--fuel 100000000` (and in 20 s at the default fuel up to that root). At the measured rate the whole of Mathlib takes about 5 to 6 h on this machine under load. So for Mathlib: the per-declaration fuel bound (10^7) is the main limit, and the heap of the release build is too small.

`--engine kc` on Std (WP-STD build, loaded machine): 96,570 ACCEPTED, 0 REJECTED, 57 UNKNOWN, 1 h 42 min, 7.8 GB. Roots: three OutOfFuel (10^9 KC steps) in BVDecide: `bitblast.goCache._mutual.eq_def`, `blastAdd.go_denote_eq._unary`, `BVPred.bitblast.eq_1`. Per declaration against the CL run: 96,411 ACCEPTED by both, 57 UNKNOWN in both, 159 UNKNOWN in CL and ACCEPTED in KC (KC's fuel is a different budget; it passes `blastAdd.go._unary.eq_def`), no other difference: no decided disagreement. Before the fixes it ran 13 min, then heap exhaustion at `ofHours._proof_1` (8.4 GB; 14,347 ACCEPTED before it, 82,280 UNKNOWN). The closure of `ofHours._proof_1` (1,625 declarations): `--engine kc` before: heap exhaustion after 83 s, 8.5 GB; after: ACCEPTED in 9.8 s, 1.3 GB; `--engine kc --certify`: CERTIFIED, 2 min 29 s. The closure of `Lean.Language.SnapshotTree.{element,children}` (3,787 declarations, `leanexport Lean -- …`): `--engine kc` before REJECTED, after ACCEPTED (242 s).

Feedback loop: `make test` 94,787 checks, 0 failures (final tree); `make kc-diff` 636 cases, 0 failures; `make traceability`: `doc/TRACEABILITY.md` changes in one line (the T-PROJ judgment), regenerated; `make tcb-size`: trusted CL 4,472 -> 4,480 (+8), `kernel/*.kc` 3,473 -> 3,503 (+30), certified path 4,396 -> 4,426. Arena (60 s, loaded machine): CL `-j 4` WRONG ACCEPT 0, 128/94/15/0/1 (unchanged); `--engine kc` `-j 3` WRONG ACCEPT 0, 125/92/0/6/15 (WP-KC-MEMO: 126/92/0/5/15; the difference is `perf/app-lam`, 54 to 57 s with the dev binary and 55 to 68 s with this one against the 60 s limit, so load). Init side by side on the loaded machine: dev 193 s, WP-STD 202 s, both ACCEPTED. Mutants (all killed, or the documented equivalents `kc-proj-prop-by-level-only` and `kc-eta-struct-for-propositions`): `iota-k*` (6, 2 new), `structure-like*` (5), `projectable*` and `proj-needs-non-recursive` (4 new), `iota-eta*` (4; the pattern of `kc-iota-eta-disabled` was updated), `eta-struct*`, `unit-eta*`, `*is-rec*` (4); the staleness check of all 453 patterns finds none stale. The full mutant run was not done.

## WP-FUEL: default fuel 10^8, big-heap build, full Mathlib (2026-12-05, worktree `wp-fuel`, not merged)

Approved by the user: ADR-034 (default fuel 10^7 -> 10^8 per declaration; KC machine default 10^9 -> 10^10 = 10^8 x `*kc-fuel-per-cl-tick*`), a Makefile knob `EXE_HEAP` (MiB, default 8192; `make exe EXE_HEAP=49152` for Mathlib-sized inputs), and a full Mathlib run.

Changes: `src/kernel/reduce.lisp` (`+default-fuel+`), `kc/ref/interp.lisp` (`*default-fuel*`, also the compiled default), `kc/ref/interp.py`, `kc/test/diff.py`, docstrings and help (`kc-driver.lisp`, `cli.lisp`), calculus.md C-9, ARCHITECTURE.md (ADR-008 text, ADR-034), Makefile and README.md (`EXE_HEAP`). Test `default-fuel-agrees-across-engines` (CL 10^8; CL x ratio = KC reference default; the compiled `&key` default is that variable; `DEFAULT_FUEL` of interp.py and diff.py). Mutants `default-fuel-cl-differs`, `-kc-ref-differs`, `-kc-compiled-differs`, `-kc-py-differs`, `-kc-diff-differs`, `-tick-ratio-differs`.

Feedback loop: `make test` 94,935 checks, 0 failures (87 s; baseline 95,850 checks in 84 s, the count varies with the random seed); `make traceability`: no diff; `make tcb-size`: unchanged (trusted CL 4,480, `kernel/*.kc` 3,503, certified 4,426: a constant changed, no line added); `make kc-diff`: 636 cases + 300 random, 0 failures (177 s). `make mutants` (full, 8 shards in parallel via `L4L_MUTANT_SHARD`, about 2 h 45 min): all 448 killed, including the 6 new `default-fuel-*`; 0 surviving or stale; the 11 documented equivalents unchanged.

Arena (60 s, `-j 4` CL and `-j 3` KC side by side, before = dev 97f0e6e binary, after = this tree; classes accept/reject/declined/error/timeout):

| Engine | WRONG ACCEPT | Before | After |
|---|---:|---|---|
| CL | 0 / 0 | 126/94/13/0/1 | 128/94/8/0/4 |
| `--engine kc` | 0 / 0 | 125/92/0/6/11 | 126/92/0/6/10 |

CL: newly decided `perf/fueled-chain` (8.7 s), `perf/grind-ring-5` (50 s), `perf/shared-subterm` (6.6 s), all correct accepts. Decline -> timeout (they now run longer before UNKNOWN): `perf/ite-taken-branch-bad` (alone: 36 s -> 370 s, still UNKNOWN, exit 2), `perf/discarded-argument-match` (13 s -> 114 s, UNKNOWN). `perf/short-circuit-and` timed out at 60 s in the loaded run; alone it is ACCEPTED in 39.4 s with both binaries (load). Time of all `bad/` tests: 104 s -> 146 s (CL), 272 s -> 268 s (KC; its loops already hit the 60 s limit). KC: `perf/app-lam` 60.4 s timeout -> 58.7 s accept (load); otherwise the same classes.

Modules (CL, this tree, 8 GiB binary; loaded: 8 mutant shards and Std KC in parallel):

| Input | ACCEPTED | REJECTED | UNKNOWN | Wall | Max RSS | Before (WP-STD) |
|---|---:|---:|---:|---:|---:|---|
| Init | 58,547 | 0 | 0 | 4:15 | 4.65 GB | 58,547 accepted, 2:58 loaded |
| Std | 96,627 | 0 | 0 | 10:52 | 5.6 GB | 216 UNKNOWN (2 roots), 4:37 |
| Mathlib.Algebra.Group.Defs | 113,762 | 0 | 0 | 7:46 | 4.7 GB | 13 UNKNOWN (1 root), 4:07 |
| Mathlib.Data.Real.Basic | 190,668 | 0 | 0 | 9:57 | 5.0 GB | 13 UNKNOWN (1 root), 7:14 |

The two BVDecide roots and `Char.any._proof_1` are gone: Std and both Mathlib modules are fully ACCEPTED. The wall times are not comparable with WP-STD (machine more loaded: load average about 13 on 16 cores).

`--engine kc` on Std (8 GiB binary, capped at 5 h; loaded by the mutant shards for the first 2 h 40 min, then by the Mathlib run): stopped at the cap after 40,434 of 96,627 declarations (42 %): 40,395 ACCEPTED, 0 REJECTED, 39 UNKNOWN, peak RSS 7.7 GB. The UNKNOWN roots are the same three OutOfFuel roots as at 10^9 (WP-STD): `bitblast.goCache._mutual.eq_def` (alone between 2 and 2.5 h at 10^10 KC steps, from the progress samples), `blastAdd.go_denote_eq._unary`, `BVPred.bitblast.eq_1`. So the two CL fuel roots are gone on CL, but on KC 10 times the fuel does not decide these three, and each costs 10 times longer: Std with `--engine kc` no longer finishes in about 2 h (it was 1 h 42 min). No decided disagreement with the CL run (all 40,395 KC ACCEPTED are ACCEPTED by CL). The KC step cost on these declarations (WP-KC-INIT) is the limit, not the fuel bound.

Full Mathlib (`Mathlib.ndjson`, 6.3 GB, 721,845 declarations; CL, mode `validated`, fuel 10^8, binary built with `make exe EXE_HEAP=49152`; 10 h cap; started 03:52 after the mutants, with Std KC still running for the first 2 h 20 min). Stopped by the 10 h cap (13:51, exit 124) after 313,309 of 721,845 declarations (43 %): 302,847 ACCEPTED, **0 REJECTED**, 10,462 UNKNOWN from 87 roots: 78 `[resource] reduction fuel exhausted` (27 INFER-APP, 14 PROJ-REDUCE, 12 DELTA, 11 CONV-REDUCE, 5 CONV-PROOF-IRREL, 4 CONV-PROJ, 2 CONV-APP, 1 INFER-PROJ, plus 2 unlabelled) and 9 level-comparison case-split limits (e.g. `CategoryTheory.Limits.CatCospanTransformMorphism.whiskerLeft._proof_2`). Peak VmHWM 49.4 GB (while reading), 16.4 GB RSS at the end. The rate (~31,000 declarations/h, against ~132,000/h at fuel 10^7) is dominated by the fuel roots, each up to 10 times dearer; the rest of Mathlib is unchecked. `exports/Mathlib.ndjson` was deleted afterwards (user's decision); re-export it from /home/todor/Code/mathlib-export as in WP-STD (about 7 min).

## WP-KC-STEP: a faster compiled KC step (2026-12-05, worktree `wp-kc-step`, not merged)

Goal: make `--engine kc` (the compiled path; untrusted) faster per KC step so that it can finish Std, with one fuel default for all engines (ADR-034) and the fuel of every run unchanged. Result: ADR-035 (Accepted, untrusted code only, same fuel) makes the KC step 8 to 9 times faster on the slow roots; the roots stay OutOfFuel, because KC does far more work than CL on them; ADR-036 (Proposed: a kernel change that needs the user) removes that extra work, and with it all three roots are ACCEPTED in seconds.

Method. Closures of the three Std roots that ran out of 10^10 KC steps, from `leanexport Std -- <decl>`: `bitblast.goCache._mutual.eq_def` (4,832 declarations), `blastAdd.go_denote_eq._unary` (3,715), `BVPred.bitblast.eq_1` (4,834). A scratch harness (session scratchpad `kcstep/harness.lisp`) loads the system, checks every declaration before the root with a KC session (KC fuel of each declaration logged), then runs `check-declaration` of the root on the compiled path with a given fuel, and reports KC steps per second, garbage collection time, memo clears and S-1 switches; sb-sprof for profiles; an exact step count per KC function by recompiling with a counter. Heap 8 GiB and nursery 1 GiB, as in the executable. Old = dev c7250cf (an archive in `kcstep/base`), new = this tree, same harness; the machine was loaded (the full-Mathlib CL run and up to five other jobs), so wall times vary by about 30 %.

What CL does with the same inputs: it accepts each closure in 42 s to 133 s; alone, `goCache` needs between 10^6 and 3 × 10^6 CL ticks (7 s) and `blastAdd` at most 10^6 (0.3 s).

Why the old engine was slow on these roots: about 1.1 × 10^6 KC steps/s on `goCache` and `BVPred` (2 × 10^7 on `blastAdd` and on most input). Profile of `goCache` (3 × 10^8 steps): `cequal-nodes` 66 % inclusive, called from the memo key comparison, of which the EQ table of visited pairs about 40 %; `cnode-2` 14 %. S-1 was emptied at 10^6 nodes; the KC environment is built over thousands of runs, so its nodes came from earlier table generations, and a term of the environment built again by a later run was a new node, equal but not EQ: each memo hit on it walked two large terms. Check: with an S-1 table that is never emptied (closure and root), 6.7 × 10^6 steps/s (5.6x); with a bound of 8 × 10^6 for the root only, no gain (1.44 × 10^6).

Changes (ADR-035; `kc/strategy.lisp`, `kc/compile.lisp`):

- S-1 generations: a current table, a kept table of the exported nodes (they are part of results that the driver holds, such as the environment), and the previous generation; a construction looks in that order and moves a node of the previous generation forward. The kept table has one word per slot (the hash is read from the node) and only grows. Memory decided the design: a first version rebuilt one table with the kept nodes at each switch and exhausted the 8 GiB heap on full `Init` after 20 min (exit 3, 7.6 GB RSS); a second with a growing kept table of three-word slots exhausted it on Std (below).
- An allocation-free `define-memo` lookup (`memo-get-args-K` compares the arguments with the stored key; only a miss builds the key).
- Open-coded fixnum `+ - < =`; the fuel is a fixnum (a budget above `most-positive-fixnum`, more than 4 × 10^18 steps, is capped).

Fuel: identical per declaration, old against new, on the three closures (`goCache` 4,831 declarations, 3,385,988,180 KC steps; `blastAdd` 3,714, 1,300,284,959; `BVPred` 4,833, 3,489,300,431; each S-1 version re-checked, the final one on `goCache`); `make kc-diff` exact; full `Init` output identical.

| Measure (harness, same settings) | old | new | speedup |
|---|---|---|---|
| `goCache` root, 10^8 steps | 1.19 × 10^6 steps/s (83.8 s) | 1.01 × 10^7 steps/s (9.95 s; final tree) | 8.4x |
| `goCache` root, 10^10 steps (OutOfFuel) | 2 to 2.5 h (WP-FUEL Std run) | 1,113 s (9.0 × 10^6 steps/s) | about 7x |
| `BVPred` root | 1.05 × 10^6 steps/s (3 × 10^8 steps) | 9.5 × 10^6 (10^10 in 1,048 s, OutOfFuel) | 9x |
| `blastAdd` root | 2.0 × 10^7 steps/s (3 × 10^9 steps) | 3.3 × 10^7 (10^10 in 307 s, OutOfFuel) | 1.6x |
| `goCache` closure without the root (4,831 checks) | 334 to 339 s | 157 to 223 s | 1.5x to 2.1x |
| `BVPred` closure without the root | 333 to 336 s | 205 s | 1.6x |
| full `Init`, `--engine kc`, executables side by side (output identical, ACCEPTED 58,547) | 47 min 32 s, 5.86 GB | 29 min 28 s, 6.35 GB (second S-1 version) | 1.6x |

Profile of the new engine (`goCache`, 10^9 steps, 7.2 × 10^6 steps/s): memo lookup of `instantiate-at` 43 % (a table of 1.3 × 10^6 entries; mean probe displacement 0.23, so cache misses, not clustering), `cnode-2` 16 %, the `instantiate-at` body 14 %, `memo-put` 8 %, `otab-clear` 4 %; garbage collection 19 %. The remaining cost is memory latency in large tables; I found no further large safe win.

All three roots are still OutOfFuel at 10^10 KC steps, and `blastAdd` also at 3.8 × 10^10 (25 min, stopped). That is extra work, not slow steps. Exact step count of the `goCache` root (10^9 steps): `instantiate-at` 46 %, environment lookups 34 % (`codepoints-compare` 13.3 %, `int-compare` 12.1 %, `name-compare` 4.9 %, `tree-lookup` 3.3 %), application spines 7 %; the judgments (`infer`, `whnf`, `whnf-core`, `defeq`, `head-step`) 2.4 %, about 2.4 × 10^7 judgment calls per 10^9 steps, so 10^10 steps are about 2.4 × 10^8 judgment calls where CL needs at most 3 × 10^6 ticks. The memo is emptied every 6.5 × 10^6 steps (2 × 10^6 stores, mostly `instantiate-at`). Experiments on scratch copies of the kernel (not in this tree):

| Experiment (scratch) | `blastAdd` root | `BVPred` root | `goCache` root |
|---|---|---|---|
| this tree | OutOfFuel at 10^10 and 3.8 × 10^10 | OutOfFuel at 10^10 | OutOfFuel at 10^10 |
| memo bound per table instead of one shared counter | OutOfFuel at 10^10 | not run | not run |
| empty context as memo key for terms without free variables | OutOfFuel at 10^10 | not run | not run |
| ADR-036 change 1: scope cut to the free variables of the term | ACCEPTED, 1.7 × 10^7 steps | ACCEPTED, 4.3 × 10^8 steps | OutOfFuel at 10^10 (86 % `instantiate-at`) |
| ADR-036 change 2: `instantiate-at` skips subterms without the variable | OutOfFuel at 10^10 | ACCEPTED, 3.0 × 10^9 steps (125 s) | OutOfFuel at 10^10 |
| ADR-036, both changes | ACCEPTED, 1.1 × 10^7 steps (1 s) | ACCEPTED, 4.2 × 10^6 steps (0.3 s) | ACCEPTED, 1.4 × 10^8 steps (10 s) |

With both changes the closures (all ACCEPTED) take 31 s, 69 s and 80 s with the root (CL: 42 s, 133 s, 97 s), and the declarations before the roots take 3.6 to 3.7 times fewer KC steps. An executable of this tree with both changes (scratch `kcstep/kprop`; `scope-truncate` guarded for a bound above the depth): Std `--engine kc` ACCEPTED, all 96,627 declarations, 22 min 34 s, 6.7 GB; full `Init` ACCEPTED, 58,547, 12 min 42 s, 4.7 GB; Arena `--engine kc` (60 s, `-j 2`, loaded) WRONG ACCEPT 0, 129 accept, 95 reject, 0 error, 14 timeout. On that build `make kc-diff` gives 0 failures (636 cases + 300 random), and `make test` 95,896 checks with 37 failures, all in `tcb-kc-every-function-has-contract` (the scratch functions have no CONTRACT blocks); no verdict or fuel test failed. So CL is structurally cheaper here in two ways: its caches are keyed by the term (a free variable carries its own type), so a judgment is found again under deeper binders, where KC keys `infer`, `whnf`, `whnf-core` and `defeq` by the whole local context; and its substitution skips closed subterms and costs no fuel, where KC's `instantiate-at` walks the whole body again for each new argument. ADR-036 describes both kernel changes; they need the user (trusted code, new fuel on all three paths).

Feedback loop (final tree): `make test` 96,583 checks, 0 failures; `make kc-diff` 636 cases + 300 random, 0 failures; `make traceability` no diff; `make tcb-size` unchanged (trusted CL 4,480; `kernel/*.kc` 3,503; certified path 4,426); new tests `kc-compiled-node-generations-transparent` (property test: sessions of runs that export trees and lists and build them again, S-1 bounds 1 to 10^6, memo bounds 3 to 2 × 10^6; exact fuel against the reference; 750 kept-table hits in one run of it), `kc-compiled-node-generations`, `kc-compiled-memo-args-compare-every-argument`; new mutants (all killed): `kc-strategy-old-node-not-compared`, `-old-node-not-moved`, `-exported-nodes-not-kept`, `-kept-node-not-compared`, `-memo-args-first-only`, `kc-prim-fixnum-less-is-less-equal`, `-minus-adds`, `kc-fuel-cap-too-low`. `make mutants` (full; 8 shards via `L4L_MUTANT_SHARD`, the last 36 mutants of two slow shards run one by one in parallel): all 456 killed, 0 surviving or stale, the 11 documented equivalents unchanged; the old `kc-strategy-memo-key-first-argument-only` (now on the miss path) is still killed.

Module runs (`--engine kc`, executables with 8 GiB heap):

- `Init` (final tree, alone with Std and the Mathlib run): ACCEPTED 58,547 (output identical to the old executable), 25 min 8 s, 6.30 GB. The side-by-side comparison is in the table above (1.6x); WP-KC-MEMO measured 36 min 47 s in another slot.
- Arena (60 s, `-j 2` old and new side by side, after the Mathlib run): WRONG ACCEPT 0 for both; accept 125, reject 92 for both; old 5 error (heap exhaustion, exit 3) and 16 timeout, new 0 error and 21 timeout: the same five tests (`perf/proj-applied-struct-arg-bad`, `-bad`, `perf/unfold-before-literal`, `-bad`, `-fallback`) now run to the 60 s limit instead of exhausting the heap. No decided verdict changed. Time of the correct accepts 121.6 s -> 102.8 s.
- Std (final tree, 5 h cap; loaded by the Mathlib run for the first 27 min and by the 8 mutant shards after): finished in 1 h 52 min 25 s, max RSS 7.63 GB: 96,570 ACCEPTED, 0 REJECTED, 57 UNKNOWN: the three OutOfFuel roots (`goCache._mutual.eq_def`, `blastAdd.go_denote_eq._unary`, `BVPred.bitblast.eq_1`) and 54 declarations that depend on them (57, with the same three roots as the WP-STD run at 10^9). Before (WP-FUEL, same fuel 10^10): stopped at the 5 h cap after 40,434 declarations (42 %). Per declaration against CL (this executable, `--engine cl`: 96,627 ACCEPTED, 9 min 27 s, 5.6 GB, in the same slot): 96,570 ACCEPTED by both, the 57 UNKNOWN ACCEPTED by CL, no decided disagreement. A run of the tree with the three-word kept table exhausted the 8 GiB heap after 84,768 declarations (87 min), which led to the one-word kept table; peak RSS is close to the heap (7.6 GB of 8 GiB), as it was before (7.7 GB at 42 %), so a larger KC environment (Mathlib) needs `make exe EXE_HEAP=…`.

## WP-KC-CTX: ADR-036 in the KC kernel (2026-12-05, worktree `wp-kc-ctx`, on top of ADR-035)

Goal: implement ADR-036 (accepted by the user 2026-12-05): the KC judgments `infer`, `whnf-core`, `whnf` and `defeq` key their memo on the context cut to the free variables of the term, and `instantiate-at` returns a subterm with no loose index at or above the offset unchanged. Trusted code: `kernel/*.kc`.

Changes:

- `kernel/expr.kc` `fvar-bound` (1 + the greatest free-variable level, 0 if none); `kernel/context.kc` `scope-truncate` (keeps the k oldest locals; the scope unchanged when k is not below the depth); `kernel/infer.kc`, `kernel/reduce.kc`, `kernel/defeq.kc`: `infer`, `whnf-core`, `whnf`, `defeq` are plain functions that cut the scope and call the `define-memo` functions `infer-in`, `whnf-core-in`, `whnf-in`, `defeq-in` (the old bodies); `kernel/subst.kc` `instantiate-at` tests `bvars-below?` and otherwise calls `instantiate-at-node` (the old body). Each new function has a CONTRACT block; the wrappers cite the new obligation O-STR-1, `instantiate-at` O-SUB-3.
- Documents: CORRECTNESS.md O-STR-1 (strengthening/weakening) and O-SUB-3 (closed subterm) with sketches (§4.1); SOUNDNESS.md R-KC-9; kernel/encoding.md §3 and §6; calculus.md memo rule (the cut is part of the kernel program, the interpreter rule is unchanged); ARCHITECTURE.md ADR-036 Accepted.
- Tests (test/test-kc-kernel.lisp, compiled and reference): `r-kc-9-outer-fvar-under-deep-binders`, `r-kc-9-let-value-mentions-earlier-fvar` (also a local only in a let type), `r-kc-9-proj-app-arg-and-defeq-sides`, `r-kc-9-scope-truncate-keeps-the-oldest-locals`, `r-kc-9-instantiate-at-offset-boundary`, the cost tests `r-kc-9-closed-judgment-shared-across-contexts` and `r-kc-9-closed-subterm-not-substituted-again` (the extra fuel of a second, equal judgment or substitution is the same for a term of size 8 and 32; exact fuel on the reference), and the cache-transparency property tests `r-kc-9-truncation-is-transparent` (compiled, L4L_CASES cases) and `-reference` (20 cases): random contexts with declarations and let chains, random terms with λ, let, β-redexes and projections; `infer`, `whnf`, `whnf-core`, `defeq` give the same value as a variant kernel compiled from the same source with `scope-truncate` the identity and `instantiate-at` the plain walk, and again with 1 to 3 unused locals pushed (weakening). kc/test/programs/kernel.kc: `t-r-kc-9-cut`, `-let`, `-subst` (all three paths, Python included).
- Mutants (18 new): `kc-fvar-bound-off-by-one`, `-ignores-app-arg`, `-ignores-lam-body`, `-ignores-pi-domain`, `-ignores-let-value`, `-ignores-let-type`, `-ignores-proj`, `kc-scope-truncate-keeps-too-few`, `-keeps-newest`, `-never`, `kc-defeq-truncate-first-side-only`, `kc-infer-truncate-one-too-few`, `kc-whnf-core-truncate-to-empty`, `kc-whnf-truncate-to-empty`, `kc-bvars-below-boundary`, `kc-instantiate-skip-boundary`, `-always`, `-never`. The two "never" mutants change only fuel; the cost tests kill them. `kc-fvar-bound-ignores-let-type` survived the first version of the tests (no let whose type alone mentions the newest local); a case was added.

Correctness review (the brief asked to stop if the cut is wrong; it is not). FVar is a de Bruijn level (absolute, 0 = oldest); `Ctx` entries are newest first, level j at position d − 1 − j, so `(drop (- d k) entries)` keeps exactly levels 0 … k − 1 at the same levels. ENC-4 (each local mentions only older levels, required by `scope-push`) makes the cut closed under the types and let values that a lookup or R-ZETA-FVAR reads. Fresh variables are created at `scope-depth` of the current (cut) scope and abstracted before the creating function returns (T-LAM, T-PI, T-LET, `binder-defeq`); whnf results are built from the term, values of kept locals and closed constants. Empirical check, a scratch build that aborts (a) when `scope-push` gets an entry with a level ≥ the depth, (b) when `scope-truncate` gets a bound above the depth (a term that breaks ENC-3, where a fresh level could capture), (c) when a result of `infer`, `whnf-core` or `whnf` mentions a level ≥ the cut: `make test` passes (only the then missing contracts failed), full `Init` ACCEPTED 58,547 with no abort (722 s).

Feedback loop: `make test` 101,130 checks, 0 failures (63.3 s); `make traceability` no diff (no typing rule changed); `make kc-diff` 639 cases + 300 random, 0 failures (Lisp 197.6 s, Python 84.3 s); `make tcb-size`: trusted CL unchanged (4,480); `kernel/*.kc` 3,503 → 3,524 (+21: expr.kc +9, context.kc +5, defeq.kc +2, reduce.kc +2, subst.kc +2, infer.kc +1); certified path 4,426 → 4,447. Full `make mutants` (8 shards via `L4L_MUTANT_SHARD`, 2 h 38 min alongside the runs below): 474 killed, 0 surviving or stale, the 11 documented equivalents unchanged.

Runs (executable of this tree, 8 GiB heap; the machine ran several of these together, so times are upper bounds):

| Run | Result | Time, max RSS | Before (ADR-035 only) |
|---|---|---|---|
| `Init --engine kc` | ACCEPTED 58,547 | 13 min 40 s, 4.75 GB | 25 min 8 s, 6.30 GB (WP-KC-STEP) |
| `Std --engine kc` | ACCEPTED 96,627, 0 REJECTED, 0 UNKNOWN | 19 min 56 s, 6.36 GB | 1 h 52 min, 57 UNKNOWN (3 fuel roots) |
| `Std` CL (same executable) | ACCEPTED 96,627; per declaration equal to KC | 5 min 52 s, 5.58 GB | — |
| Arena `--engine kc` (60 s, `-j 2`) | WRONG ACCEPT 0; 129 accept, 94 reject, 0 error, 15 timeout | — | prototype: 129 / 95 / 0 / 14 |
| Arena CL (60 s, `-j 2`) | WRONG ACCEPT 0; 132 accept, 94 reject, 8 declined, 4 timeout | — | — |
| `ofHours._proof_1` closure (1,625 decls) `--engine kc --certify` | ACCEPTED, CERTIFIED | 1 min 44 s, 2.12 GB | 2 min 9 s, 2.01 GB (side by side) |
| SnapshotTree closure (`snaptree.ndjson`, 3,787 decls) `--engine kc --certify` | ACCEPTED, CERTIFIED | 24 min 26 s, 3.35 GB | 1 h 9 min 21 s, 3.40 GB (side by side) |
| full `Init --engine kc --certify` | not finished: the engine phase printed 58,547 ACCEPTED; the reference re-check was stopped at the 3 h cap (about 12 to 13 GB RSS, executable with `EXE_HEAP=24576`). With the 8 GiB executable the heap was exhausted in the reference re-read of the file (`kc-read-export`, after 11 min, exit 3) | 3 h (cap) | not run |

The three Arena tests of the bug class that a context-dependent memo key could bring back are correct rejects on both engines: `bugs/open-term-cache-context`, `bugs/pi-closure-context`, `bugs/closure-level-subst`. The only Arena class change against the prototype run is `perf/unfold-before-literal-bad` (prototype correct reject, here timeout at 60 s on a loaded machine; CL declines it). Run alone afterwards it is a correct reject in 44.9 s (prototype run: 53.1 s), so the timeout was load.

## WP-LEVELS: ADR-037 split only on zero-relevant parameters (2026-12-07, worktree `wp-levels`, not merged)

Goal: the 9 UNKNOWN roots "level comparison needs 18 (20, 24) case splits" of the full Mathlib run (CL, fuel 10^8), for example `CategoryTheory.Limits.CatCospanTransformMorphism.whiskerLeft._proof_2`, `CatCospanTransform.associator._proof_2`, `CategoricalPullback.CatCommSqOver.transformObjComp._proof_2`, `Functor.whiskeringLeft₄ObjObjObjObj`, `GradedObject.ι_mapBifunctorAssociator_hom`.

Root cause: the first comparison that hit the limit in each of the 9 roots (logged by wrapping `level<=`) is `X ≤ 0` with X an `imax` chain: in 8 of them `imax a1 (imax a2 … (imax an 0))` (st Z, true; the level of a proposition with n binders), in `whiskeringLeft₄ObjObjObjObj` a chain ending in `succ` (st P, false). The old split set had 18, 18, 24, 24, 20, 18, 18, 18, 18 parameters; the new one is empty for all 9. Step 1 of ADR-004 split on every parameter of every `imax` right argument (18 to 24 here), although every right argument is decided by syntax. Lean v4.36.0 (`src/kernel/level.cpp`): `is_equivalent` compares `normalize`d levels; `normalize` rebuilds `imax` with `mk_imax`, which folds `imax u 0` to `0` and `imax u l` to `max u l` when `is_not_zero(l)`. Our procedure decides at least as much (it is complete); only its split set was too large.

Change (ADR-037, **Accepted 2026-12-07 by the user**): split only on the zero-relevant parameters of every `imax` right argument (SPEC §3.3: zero status st ∈ {Z, P, U}, lemmas L-ZERO and L-ZR). `src/kernel/level.lisp`: `%zero-status`, `%zero-relevant-params` replace `%definitely-zero-p`; `%imax-rhs-params` collects zr of every right argument (nested ones included); `%normal-form` removes `imax` by st, U is INVARIANT. `kernel/level.kc`: the same (`ZeroStatus`, `zero-status`, `zero-relevant-params`, `imax-rhs-params`, U aborts `MatchFailure`), same traversal order (a test compares the split sets). Limit (16) and verdicts unchanged.

Repro: closure export `/home/todor/Code/mathlib-export/exports/levels9.ndjson` (`lake env leanexport` of the four modules `-- <the 9 roots>`, 1,178 declarations, 13.9 MB). Before: 9 UNKNOWN [resource] (CL, 12.6 s). After: RESULT ACCEPTED (1,178) on CL (7.9 s) and `--engine kc` (17.3 s); over all comparisons of the run the largest split set is 3 (before: 24).

Tests: `r-lvl-1-imax-zero-chains-need-no-split` (the real 18- and 24-parameter Mathlib levels and the positive chain, with split limit 0), `r-lvl-1-split-set-is-zero-relevant`, `r-lvl-1-kc-kernel-imax-zero-chains` (CL, KC, KC reference), `level-zero-status-sound`, `level-split-set-agrees-with-full-split` (against the ADR-004 split and the oracle, generator `gen-level-zero-mix`), `kc-level-split-set-agrees-with-cl-kernel`, `kc-level-undecided-imax-aborts`, `kc-level-zero-status-known-cases`; 7 kc-diff cases in `kc/test/programs/level.kc`. `level-split-limit` and `kc-kernel-level-split-limit-is-resource` rebuilt so the parameters are zero-relevant. Mutants: 23 new (`level-status-*`, `level-relevant-*`, `level-split-skips-nested-rhs`, `level-unknown-imax-guessed-zero`, `kc-level-imax-always-max` and the `kc-` twins); `level-imax-always-max` re-targeted.

Feedback loop: `make test` 115,040 checks, 0 failures (122 s on a loaded machine); `make traceability` no diff (no judgment string changed); `make kc-diff` 646 cases + 300 random, 0 failures (Lisp 235 s, Python 120 s); `make tcb-size`: trusted CL 4,480 → 4,500 (`level.lisp` 155 → 175), `kernel/*.kc` 3,524 → 3,542 (`level.kc` 108 → 126), certified path 4,447 → 4,465. Full mutants (`scripts/mutants.py` code, 4 shards for the first 108, then the rest in 6 shards through the same `run_mutant` after the module runs freed cores; 4 h 36 min on a machine shared with another agent's 7 shards): 497 killed (474 + 23 new), 0 surviving or stale, the 11 documented equivalents unchanged.

Runs (executable of this tree, 8 GiB heap; the machine also ran another agent's 7 mutant shards and this tree's mutants, so times are upper bounds):

| Run | Result | Time, max RSS |
|---|---|---|
| `levels9.ndjson` CL | ACCEPTED 1,178 (before: 9 UNKNOWN [resource]) | 7.9 s |
| `levels9.ndjson` `--engine kc` | ACCEPTED 1,178 | 17.3 s |
| `Init` CL | ACCEPTED 58,547 | 3 min 26 s, 3.70 GB |
| `Init --engine kc` | ACCEPTED 58,547 | 18 min 46 s, 5.01 GB |
| `Std` CL | ACCEPTED 96,627 | 8 min 58 s, 7.52 GB |
| `Std --engine kc` | ACCEPTED 96,627 | 30 min 55 s, 6.25 GB |
| Arena CL (60 s, `-j 1`) | WRONG ACCEPT 0, wrong reject 0; 130 accept, 94 reject, 8 declined, 6 timeout (WP-KC-CTX: 132 / 94 / 8 / 4) | 776 s |
| Arena `--engine kc` (60 s, `-j 1`) | WRONG ACCEPT 0, wrong reject 0; 128 accept, 93 reject, 0 error, 17 timeout (WP-KC-CTX: 129 / 94 / 0 / 15) | — |

The Arena differences against WP-KC-CTX are timeouts only. The timed-out tests (6 CL, 17 KC, all `perf/`) were re-run side by side (60 s, `-j 3` each) with this executable and an executable built from dev f055d94 under the same load: both time out on all 6 CL and all 17 KC tests, so the change does not cause them; the higher count against WP-KC-CTX is machine load (another agent's 7 mutant shards ran throughout). Module times were not compared side by side (loaded machine). The level tests (`level-imax-*`, `levelComp*`, `imax*`, `bugs/closure-level-subst`) keep their verdicts.

Decision: ADR-037 accepted by the user on 2026-12-07.

## WP-CERTIFY: the certified path at module scale (2026-12-07, worktree `wp-certify`, from dev f055d94)

Goal: `check --engine kc --certify` finishes on full `Init` with CERTIFIED (then Std). Before: the reference re-read exhausted an 8 GiB heap after 11 min; with 24 GiB the reference re-check passed a 3 h cap (WP-KC-CTX). Result: ADR-038 (Accepted 2026-12-07 by the user; trusted code, no rule, value or fuel changes).

Method. A harness (session scratchpad `certify/harness.lisp`) loads a tree, runs `kc-read-export :kc-ref` and then `%check-items ... :kc-ref` (the reference phase of `--certify`), and reports per phase the time, GC time, bytes allocated, the live heap after a full GC and the S-1 table sizes; sb-sprof for profiles; an instrumented copy of part (g) counted INFO misses, nodes visited, clears and `HC-VALUE` copies. Inputs: the `ofHours._proof_1` closure (103,319 lines, 1,625 declarations), the SnapshotTree closure (508,644 lines, 3,787 declarations), full `Init` (6,495,296 lines, 348 MB). The machine was shared with another agent's jobs (load 9 to 16), so only side-by-side numbers compare.

Findings (dev f055d94):

- Memory: the driver ran the JSON step on the whole file first. Line values cost 33 bytes per input byte (0.17 GB live for `ofHours`, 5.2 MB), so more than 11 GB for `Init`: that was the 8 GiB heap exhaustion of the re-read.
- Time, superlinear: part (g) emptied `*INFO*` and `*HC*` together at 2 × 10^6 entries; a value passed from run to run (reader state, environment) then lost its S-1 data and was walked again and copied by `HC-VALUE` (R-KC-8). SnapshotTree read: 254 × 10^6 new nodes but 554 × 10^6 INFO visits, 37 × 10^6 copies, 271 clears; read time grows faster than the line count (`ofHours` 35 s per 10^5 lines, SnapshotTree 57 s per 10^5 lines on the same quiet machine).
- Time, constant factor: profiles (both phases) put 30 to 40 % in part (g) (INFO as a two-cons list, `PARTS` copying each node twice, `SXHASH` of a fresh cons per field), about 13 % in SBCL's generic `%MAP` with a run-time type parse (from `EVERY`, `SOME`, `FIND-IF` on sequences of unknown type), and about 4 % in the string comparisons of `APPLY-PRIM`.
- Tried and dropped: a larger S-1 bound alone (10^8 on `ofHours`, measured while another profile ran: check 108 s, GC 52 s, 14 GB RSS, against 44 s and 1.8 GB on a quieter machine); SBCL weak tables for `*INFO*` and `*HC*` (side by side on the SnapshotTree read: 993 s against 486 s, GC 277 s against 46 s; the SBCL source says weak tables are created synchronized, not measured as the cause).

Changes (ADR-038):

- `src/shell/kc-driver.lisp`: `kc-read-export` runs the JSON step on the bytes of one chunk of 20,000 whole lines at a time (`kc-lines-end`); the runs get the same arguments as before.
- `kc/ref/interp.lisp` part (g) (still 50 lines): `*KEPT*`, the S-1 data of every node of every run value, never emptied (`KEEP` from `KC-RUN`); INFO looks there after `*INFO*`; `HC-VALUE` takes a kept node as it is; INFO is one fixnum (hash, or its LOGNOT when the node has a closure) made in one pass over the fields; loops instead of `EVERY`/`SOME`/`FIND-IF`. Outside part (g): the Bool nodes built once, integer primitives found by symbol, loops instead of `FIND-IF` and `DESTRUCTURING-BIND` in the machine. Header updated (527 lines).
- Tests: `kc-reader-chunked-json-step` (property: chunked JSON step = whole-file JSON step), `kc-reader-chunks-hold-whole-lines`, `kc-ref-s1-run-values-are-kept`, `kc-ref-kept-values-transparent` (cache transparency, exact fuel against the compiled path, S-1 bounds down to 1, tables emptied between runs), `kc-ref-hc-collision-keeps-node`. Mutants: new `kc-read-chunk-ends-before-newline`, `kc-read-chunk-header-two-lines`, `kc-ref-closure-bit-lost`, `kc-ref-bools-swapped`, `kc-ref-div-by-zero-unchecked`, `kc-ref-hc-compares-constructor-only`, `kc-ref-kept-info-ignored`, `kc-ref-hc-value-copies-kept`, `kc-ref-run-value-not-kept`; `kc-read-line-numbers-off` and `kc-read-driver-drops-last-chunk` follow the new driver text.

Measurements (harness, old and new side by side, same load):

| Input, phase | dev f055d94 | this tree | |
|---|---|---|---|
| `ofHours`, read | 96.1 s, 43.5 GB allocated | 52.7 s, 33.5 GB | 1.8x |
| `ofHours`, check (1,625 decls) | 128.3 s, 56.1 GB | 74.8 s, 45.6 GB | 1.7x |
| SnapshotTree, read | 683.7 s, 326.8 GB | 305.4 s, 194.1 GB (first version of `*KEPT*`) | 2.2x |
| SnapshotTree, check (3,787 decls) | 494 s for the first 1,750 (stopped) | 929 s in all, 320 s for the first 1,750 | 1.5x |

The SnapshotTree check is dominated by about 1,000 heavy declarations (positions 1,500 to 2,500) whose cost is KC steps, not S-1.

Runs (executable of this tree, `make exe EXE_HEAP=40960`; the machine ran the full mutation run, these runs and another agent's jobs together, load 15 to 16 on 16 cores, so times are upper bounds):

| Run | Result | Time, max RSS | Before |
|---|---|---|---|
| full `Init --engine kc --certify` | ACCEPTED 58,547, **CERTIFIED** (58,547 re-checked) | 4 h 46 min (engine phase about 21 min), 7.4 GB max RSS (40 GiB heap) | 8 GiB heap: heap exhausted in the reference re-read after 11 min; 24 GiB heap: not finished at the 3 h cap, 12 to 13 GB RSS |
| harness, `Init` reference phase alone (same tree, same load) | read 4,467 s (74 min; 2.6 TB allocated, GC 593 s; live heap after a full GC 2.16 GB); check of the 58,547 declarations 10,364 s (2 h 53 min; 8.1 TB allocated, GC 2,016 s); the 2,000 declarations from position 3,000 to 5,000 (`Init.Data.Nat`, `Init.Data.String` lemmas) took 19 min | 4 h 7 min, 5.2 GB max RSS | — |
| `Init --engine kc`, 8 GiB executables of dev f055d94 and of this tree side by side (quiet machine apart from the Std run) | ACCEPTED 58,547 on both, outputs byte-identical (also to the WP-KC-CTX run) | new 10 min 50 s, 4.83 GB; old 10 min 47 s, 4.83 GB (no regression: the compiled path is unchanged) | 13 min 40 s, 4.75 GB (WP-KC-CTX, loaded) |
| Arena `--engine kc --certify` (all 238 tests; -j 3; 120 s, perf/ and init-prelude 300 s) | WRONG ACCEPT 0; 126 correct accept and 93 correct reject, all 219 CERTIFIED; 19 perf timeouts | — | — |
| Std `--engine kc --certify` (40 GiB executable; loaded for the first 1.5 h, then nearly alone) | ACCEPTED 96,627, **CERTIFIED** (96,627 re-checked) | 4 h 3 min, 10.6 GB max RSS | not run before |

Feedback loop: `make test` 101,732 checks, 0 failures (final tree; the count varies with the random seed); `make traceability` no diff; `make kc-diff` 639 cases + 300 random, 0 failures; `make tcb-size`: `kernel/*.kc` unchanged (3,524), `interp.lisp` 427 → 433, `kc-driver.lisp` 245 → 266, certified path 4,447 → 4,474 (+27; the driver's share is mostly docstrings, which count as code). Full `make mutants` (7 shards, about 3 h 30 min alongside the runs): 481 killed, 11 documented equivalents unchanged, 2 survivors, both new: `kc-ref-kept-info-ignored` (the test checked the INFO table before calling INFO) and `kc-ref-div-by-zero-unchecked` (`make test` had no division by zero on the reference path; `make kc-diff` has one). After strengthening `kc-ref-s1-run-values-are-kept` and adding the two division-by-zero cases to `kc-programs-agree`, both are killed (re-run one by one).

## WP-MATHLIB-FUEL: the 78 Mathlib fuel roots (2026-12-08, merged to `dev` 2026-12-14)

Goal: the 78 roots `[resource] reduction fuel exhausted` of the full Mathlib run (WP-FUEL, CL, fuel 10^8) ACCEPTED without raising the fuel. Change: **ADR-040 (Approved 2026-12-14)**: the conversion, inference and reduction caches compare their keys with `expr-equal` (term tables) instead of EQ identity. CL kernel only; no rule changes; KC unchanged.

Method. One closure per root: `lake env leanexport Mathlib -- <root>` (20 s each), 78 files of 3 to 219 MB, 1,046 to 34,277 declarations (`/home/todor/Code/mathlib-export/exports/mf/NN.ndjson`; **the whole `/home/todor/Code/mathlib-export` directory was deleted by someone else during this work package**, so the closures, `taylor.ndjson`, `levels9.ndjson` and the Lake project are gone; re-create with `lake update` and the exports). A scratch harness (session scratchpad `mfuel/harness.lisp`) loads a tree, checks a file, and for one root counts cache misses, misses that are `expr-equal` to an earlier miss of the same declaration, delta steps per constant, and fuel.

Cause (one, for all 78): the caches were keyed by EQ identity, and delta, beta and level instantiation rebuild the same terms as new nodes. `PresheafOfModules` (closure 1,046 declarations): 24.27 × 10^6 conversion-cache misses, 99.1 % repeats of an earlier pair; 53.4 × 10^6 inference misses, 98.9 % repeats; 4.4 × 10^6 delta steps, mostly abbreviation projections. At `--fuel 10^9` it stops at the heap limit (16 GiB build) after 1.2 × 10^8 steps. `--engine kc` (structural memo, ADR-016) accepts the closure in 2.2 s. The reference kernel's caches are structural (`expr_map`, `expr_pair_set`, ADR-040). Per-cache experiment on `PresheafOfModules`: conversion cache by `expr-equal` alone ACCEPTED (7.9 × 10^6 steps, 1.7 s); inference alone, reduction alone: UNKNOWN; all three: 7.8 × 10^6 steps.

Classification of the 78 (closures, fuel 10^8):

| Build | ACCEPTED closures | Time (sum) |
|---|---:|---:|
| baseline (dev f7eff24), closures 01–29 only (the rest were deleted before they ran) | 2 of 29 (27 UNKNOWN [resource]) | 4,831 s for the 29 |
| conversion cache by `expr-equal` only (scratch build) | 78 of 78 | 1,678 s |
| ADR-040 (all three caches) | 78 of 78 | 979 s (the same 29: 257 s) |

So every root is explained by the conversion cache key alone; the inference and reduction keys roughly halve the remaining time. A closure is not a replica of the full run: in closure 01 the baseline fails at `continuousMultilinearCurryRightEquiv._proof_2` (INFER-APP), which the full run accepted (the full run failed at the parent, PROJ-REDUCE); in 03 at `…_proof_2`, not `_proof_16`; in 23, 27 and 29 at an earlier declaration of the closure; closures 20 (`ContinuousLinearMap.smulRightL._proof_1`, 111 s) and 28 (`AdicCompletion.map._proof_15`, 276 s) are ACCEPTED at baseline. All within the bound only by chance of sharing and of cache clearing under heap pressure.

Modules (CL): on `wp-mathlib-fuel` (16 GiB heap, loaded machine) `Init` ACCEPTED 58,547 in 73 s, 2.2 GB (WP-LEVELS: 3 min 26 s, 3.70 GB) and `Std` ACCEPTED 96,627 in 128 s, 3.3 GB (WP-LEVELS: 8 min 58 s, 7.52 GB). Re-measured on `dev` after merge (default 8 GiB heap + streaming CL reader): `Init` ACCEPTED 58,547 in 57.17 s, 1.78 GB RSS.

Full Mathlib (re-exported 2026-12-14 from `mathlib4` tag `v4.36.0` `fc4f59e5`, `Mathlib.ndjson` 5.9 GB, 721,845 declarations, exported in 4 m 41 s, 13.5 GB RSS; CL executable `make exe EXE_HEAP=49152`, default fuel `10^8`, streaming CL reader + ADR-040): **finished in 1 h 20 m 35 s**, peak RSS **27.45 GB** (`28,784,580 kB`, down from 49.4 GB before streaming; steady ~13.5–17 GB while checking): **721,841 ACCEPTED (99.99945 %), 0 REJECTED, 4 UNKNOWN** — **1 single root** (`AlgebraicGeometry.Proj.awayι_comp_map [resource] [DELTA]`) + 3 dependents (`awayι_comp_map_assoc`, `map_comp`, `map_id`), down from 87 roots / 10,462 UNKNOWN at 43 % after 10 h before ADR-040. Checking the closure of that single remaining root (`away_iota.ndjson`, 19,196 declarations, 136 MB) at `--fuel 200000000`: **RESULT ACCEPTED (19,196 declarations)** in 8 m 41 s.

Arena (`scripts/run-arena.py`, 238 tests, 60 s timeout, default CL executable): **0 WRONG ACCEPT**, 133 correct accept, 94 correct reject, 0 wrong reject, 8 declined (`perf`), 0 error, 3 timeout (`perf/ite-taken-branch-bad`, `perf/magma-list-deep-n36`, `perf/shared-subterm`). 100 % on `bugs` (41/41), `corner-cases` (1/1), `init-prelude` (1/1), `other` (10/10), `tutorial` (141/141).

Feedback loop: `make test` 122,239 checks, 0 failures, 0 errors (44.73 s); `make traceability` no diff; `make tcb-size`: trusted CL 4,500 → 4,507 (`expr.lisp` +`make-term-table` and the hash-table test), `kernel/*.kc` 3,542, `kc/ref/interp.c` 2,054 (certified C path 5,596, no CL), certified Lisp path 4,492 unchanged; `make kc-diff` 646 cases + 300 random, 0 failures (KC is unchanged). Full `make mutants` (`L4L_MUTANT_JOBS=8`, 35 m 48 s): **510 killed, 11 documented equivalents, 0 surviving, 0 stale**.

## Then (roadmap)

- **Done (2026-12-13/14):**
  - All 23/23 `CORRECTNESS.md` prose obligations discharged (`doc/proofs/O-*.md`).
  - Standalone zero-dependency C11 reference interpreter (`kc/ref/interp.c`, streaming chunked reader + mid-run copying GC + axiom reporting & `--no-axioms`) wired into `--certify-c` and `make kc-diff` (646 cases, 0 failures; full `Init` 58,547 ACCEPTED at **2.92 GB peak RSS** down from 20.3 GB; ASan/UBSan + 64 KiB GC clean; 8/8 `kc-c-*` mutants killed).
  - Differential oracle script `scripts/diff-lean4lean.py` for cross-checking against `lean4lean --import`.
  - Streaming CL export reader (`--reader cl` without `--certify*`) and ADR-040 `expr-equal` term tables (`Init` 57.17 s, 1.78 GB RSS; 78/78 Mathlib fuel root closures ACCEPTED).
  - Parallel fail-fast mutation testing (`L4L_FAIL_FAST=1`, `L4L_MUTANT_JOBS=N`); full sweep 510 killed, 11 documented equivalents, 0 surviving, 0 stale in 35m48s.
  - Full Mathlib v4.36.0 (721,845 decls, CL + ADR-040 + streaming reader, fuel `10^8`): **721,841 ACCEPTED, 0 REJECTED, 4 UNKNOWN** (1 root `AlgebraicGeometry.Proj.awayι_comp_map` + 3 dependents) in 1h20m35s, peak RSS 27.45 GB; that single root's closure (19,196 decls) **ACCEPTED** at `--fuel 200000000`.
- **Remaining:**
  - Optional: verify `build/kc-interp --check-export` mid-run GC peak RSS on full `Init` / `Std` / Mathlib.
  - Optional: remaining 11 `perf/` Arena cases (8 declined, 3 timeouts); KC stack depth on compiled KC Arena stack-exhaustion files.

## Resume notes

- SBCL needs `--dynamic-space-size 4096`; the executable build uses 8192 (`make exe EXE_HEAP=49152` for full Mathlib). The Makefile and scripts set this.
- Commits are signed through 1Password. If signing fails, stop and unlock 1Password.
- Get the Arena corpus with `make fetch-arena`.
- The 14 KC Arena errors (host stack exhaustion, UNKNOWN) on SBCL 2.6.11 are 5 more than the 9 recorded on the earlier machine.
