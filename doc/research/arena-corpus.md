# Research notes: Lean Kernel Arena test corpus

Status: research record, 2026-12-01. This note tells how to get the arena corpus, how it is organised, and what the official checker does on it.

## Tools

| Item | Value |
|---|---|
| Toolchain | `leanprover/lean4:v4.36.0`, installed with `elan toolchain install leanprover/lean4:v4.36.0`. The global default toolchain is not changed. |
| `lean --version` | `Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` |
| Binaries | `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker` and `.../bin/leanexport` |
| Exporter | `leanexport` writes the header `{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117b…","version":"4.36.0"}}}` |

Use `elan run leanprover/lean4:v4.36.0 leanchecker …`.

Neither tool has a `--help` option:

- `leanchecker` reads its flags from the argument list (`src/lean/LeanChecker.lean`). `--from-export FILE` checks one export file. Other flags are `--silent`, `--fresh`, `-v`. Without `--from-export`, it replays the modules of the current Lake project. Do not run `leanchecker --help` or `leanchecker` with no argument, because it replays a full environment. If you call the binary by its absolute path outside elan, it can find the `.olean` files of the wrong toolchain.
- `leanexport MOD… [-- CONST…] [--export-mdata] [--export-unsafe] [--ignore-missing]` (`src/lean/LeanExport.lean`). `leanexport --help` exports a full environment. Do not run it.
- Smoke test: `elan run leanprover/lean4:v4.36.0 leanexport Init -- Nat.add` gives 338 lines, and `leanchecker --from-export` accepts them (exit 0).

`leanchecker --from-export` gives exit 0 and prints `Lean default kernel accepts the solution`, or gives exit 1 and prints `… rejects the solution: <error>`. It also gives exit 1 when the `Quot` constants in the file are not equal to the constants that the kernel makes.

The toolchain `bin/` also has other kernels (`lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`, `leanchecker-paranoid`). We did not examine them.

## How to get the corpus

```sh
make fetch-arena          # or: scripts/fetch-arena.sh
```

| Item | Value |
|---|---|
| Tarball | `https://arena.lean-lang.org/lean-arena-tests.tar.gz`, 8 788 564 bytes |
| Metadata | `https://arena.lean-lang.org/results.json`, 10 130 317 bytes |
| Pin | corpus digest `5a6c139b6b44774a6a4ae7f23840a6aa70c82f840fc79bfecfef5bb260b2704e` (238 test files) |
| Upstream builds with this content | 2026-11-30 20:12 UTC, arena revision `e38a7d3f`, run 46499567223 (tarball sha256 `ec9c09b3…`, `results.json` sha256 `a9b6a7ce…`); 2026-12-03 12:33 UTC, revision `215fcdc4`, run 47097305903 (tarball sha256 `c96cc6f2…`, `results.json` sha256 `c790a5a9…`) |
| Destination | `corpus/arena/` (gitignored). Do not commit it. |

The script:

1. downloads both files into a new temporary directory;
2. stops if a tar member is not a regular file or a directory, or if its name is not a safe path under `good/` or `bad/`;
3. extracts into the temporary directory;
4. stops if the corpus digest is not equal to the pinned value;
5. checks the sha256 and the expected outcome of each test file against `results.json`;
6. only then replaces `corpus/arena/`, writes `corpus/arena/SHA256` (the sha256 of the two downloads) and prints it.

On a second run, it verifies `corpus/arena/SHA256` and the corpus digest. Use `FORCE=1` to download again.

The pin is on the content, not on the bytes of the download. The corpus digest is the sha256 of the lines `<sha256>  <path>`, one for each file under `good/` and `bad/`, sorted by path; in the corpus directory, `find good bad -type f | LC_ALL=C sort | xargs sha256sum | sha256sum` gives it. The directory is the expected outcome, so the digest also pins the expected verdicts.

CAUTION: the live URLs are not stable. The arena rebuilds them on each push, and their bytes change also when no test changes. On 2026-12-03 the tarball sha256 changed (`ec9c09b3…` to `c96cc6f2…`), but the 238 test files were identical byte for byte; only the tar mtimes changed. `results.json` changed in commit URLs, four checker versions (`gruszka`, `pestka`, `pestka-wasm`, `rpylean`) and two `rpylean` results; its 278 tests (names, outcomes, sha256, timeouts) did not change, and neither did the `official` results. When the digest check fails, the tests changed: compare the new tests with the pinned corpus (added, removed, changed, expected verdicts), run the Arena on them, then update the pin in `scripts/fetch-arena.sh`. Upstream has no immutable URL for the live set. Its only release is the closed round `https://arena.lean-lang.org/round/2026-09/lean-arena-tests.tar.gz` (GitHub release `round-2026-09`), an older and smaller set (219 tests in that round; tarball 3.3 MB). The site is built by a workflow (no `gh-pages` history), and the workflow artifacts (`test-tarball`) need a login and expire. To use the round, set `ARENA_TARBALL_URL`, `ARENA_RESULTS_URL` and `ARENA_CORPUS_DIGEST`; `ARENA_TARBALL_SHA256` and `ARENA_RESULTS_SHA256` add optional byte pins.

The downloaded files are untrusted data. The scripts only read them, with `python3 -I`. They never execute them.

## Layout

```
corpus/arena/
  SHA256                    sha256 of the two downloads
  lean-arena-tests.tar.gz   the download
  results.json              arena metadata: checkers, tests, all results
  good/<category>/<name>.ndjson   expected outcome: accept
  bad/<category>/<name>.ndjson    expected outcome: reject
  good/init-prelude.ndjson        a real-world corpus at the top level
```

- The directory gives the expected outcome: `good/` is accept, `bad/` is reject.
- The test name is the path below `good/` or `bad/`, without `.ndjson`, for example `bugs/nat-rec-rules`. It is the same as the `name` in `results.json`.
- `results.json` has the keys `meta`, `checkers`, `tests` and `results`. Each test has `name`, `outcome` (`accept`, `reject` or `either`), `size`, `lines`, `sha256`, `description`, `lean_version` and sometimes `timeout` (seconds).
- The tarball has no `either` tests. The arena keeps them out because they have no expected outcome. It also keeps out tests that are larger than 10 MB.
- The tarball has no `.info.json` or `.stats.json` files. Descriptions are only in `results.json`.

`results.json` lists 278 tests: 150 accept, 98 reject, 30 either. The tarball has 238: 140 accept and 98 reject.

## Counts per category and outcome (tarball)

| Category | accept (`good/`) | reject (`bad/`) | Total | Bytes |
|---|---:|---:|---:|---:|
| bugs | 3 | 38 | 41 | 3 174 897 |
| corner-cases | 1 | 0 | 1 | 2 961 |
| init-prelude | 1 | 0 | 1 | 3 811 816 |
| other | 5 | 5 | 10 | 122 817 |
| perf | 36 | 8 | 44 | 48 379 865 |
| tutorial | 94 | 47 | 141 | 646 457 |
| **total** | **140** | **98** | **238** | **56 138 813** |

## Tests that are not in the tarball

These 40 tests are only in `results.json`. To check them, generate them from the arena repository.

Larger than 10 MB (all accept):

| Test | Bytes | Lines |
|---|---:|---:|
| mathlib | 6 326 141 213 | 112 081 718 |
| cslib | 2 500 956 112 | 44 051 112 |
| navier-stokes-euler | 1 559 685 706 | 28 569 038 |
| cedar | 904 722 064 | 15 913 292 |
| con-leche | 701 947 717 | 12 734 575 |
| std | 584 315 500 | 10 611 507 |
| init | 347 772 063 | 6 495 296 |
| reachability | 19 031 110 | 361 766 |
| perf/magma-string-pair-n9 | 17 463 066 | 346 353 |
| perf/magma-string-n4 | 17 461 675 | 346 332 |

Outcome `either` (30 tests, all `corner-cases/`): `alg-conv-trans-acc`, `alg-conv-trans-acc-left`, `alg-conv-trans-acc-right`, `alg-conv-trans-quot`, `alg-conv-trans-quot-left`, `alg-conv-trans-quot-left-def`, `alg-conv-trans-quot-right`, `eta-ctor`, `eta-rec-struct`, `eta-rule-k`, `eta-struct-major-and`, `eta-struct-major-and-no-whnf`, `eta-struct-major-no-whnf`, `eta-unit-like-nested`, `eta-unit-like-pi`, `eta-unit-like-proof-field`, `eta-unit-like-struct`, `imax-nested-absorption`, `imax-right-successor`, `large-elim-maybe-prop`, `let-value-type-mismatch`, `nested-nonuniform-param`, `nested-redex-aux`, `positivity-whnf`, `proj-maybe-prop`, `proj-maybe-prop-past`, `proof-param-swap`, `subject-reduction-redex`, `subject-reduction-reduct`, `vanishing-occurrence`.

In `results.json`, the official checker rejects 19 of them, accepts 9, and times out (60 s) on `eta-struct-major-and-no-whnf` and `eta-struct-major-no-whnf`.

## Largest files in the tarball

| Test | Outcome | Bytes |
|---|---|---:|
| perf/grind-ring-5 | accept | 10 408 972 |
| perf/ite-taken-branch | accept | 4 557 142 |
| perf/ite-taken-branch-bad | reject | 4 552 177 |
| perf/loop-unfolded-once-bad | reject | 4 309 050 |
| perf/loop-unfolded-once | accept | 4 309 048 |
| perf/short-circuit-and | accept | 3 977 628 |
| perf/short-circuit-and-bad | reject | 3 975 656 |
| init-prelude | accept | 3 811 816 |
| perf/grind-field-kernel-cancel | accept | 2 433 979 |
| perf/magma-list-deep-n36 | accept | 1 279 481 |

The other tests are smaller than 1.3 MB. 141 tutorial tests are smaller than 650 KB in total.

## Export headers

| Exporter | Format | Lean | Tests |
|---|---|---|---:|
| lean4export | 3.1.0 | 4.36.0 | 217 |
| lean4export | 3.1.0 | 4.29.1 | 11 |
| lean4export | 3.1.0 | 4.35.0 | 4 |
| lean4export | 3.1.0 | 4.34.1 | 4 |
| handcrafted | 3.1.0 | 4.29.1 | 2 |

All tests use format 3.1.0. The Lean version is mixed. Thus a reader must not require a specific `lean.version`. In `results.json` (all 278 tests), `lean_version` is 4.36.0 for 251 tests, 4.29.1 for 16, 4.35.0 for 5, 4.34.1 for 5 and 4.34.0-rc2 for 1. Note: the arena `checkers/official.yaml` pins `leanprover/lean4:v4.35.0`, but most tests come from v4.36.0.

## Record kinds

Number of tests that use each kind:

| Kind | Tests | Kind | Tests |
|---|---:|---|---:|
| decl `def` | 195 | expr `sort` | 238 |
| decl `inductive` | 195 | expr `forallE` | 219 |
| decl `thm` | 114 | expr `bvar` | 215 |
| decl `axiom` | 27 | expr `const` | 211 |
| decl `quot` | 17 | expr `app` | 204 |
| decl `opaque` | 15 | expr `lam` | 197 |
| | | expr `proj` | 73 |
| | | expr `natVal` | 51 |
| | | expr `letE` | 38 |
| | | expr `strVal` | 12 |

No test uses `mdata`. No record has an unknown key.

## Tests in the M1 fragment

A test is in the M1 fragment when each declaration is `axiom`, `def` or `thm`, and no expression is `proj`, `natVal`, `strVal` or `mdata`. `scripts/arena-corpus-stats.py` computes this.

43 tests are in the fragment: 31 accept and 12 reject.

| Group | Tests |
|---|---|
| accept, tutorial (29) | `001_basicDef`, `003_arrowType`, `004_dependentType`, `005_constType`, `006_betaReduction`, `007_betaReduction2`, `008_forallSortWhnf`, `013_thmProof`, `015_levelComp1`, `016_levelComp2`, `017_levelComp3`, `018_levelParams`, `020_levelComp4`, `021_levelComp5`, `022_imax1`, `023_imax2`, `024_levelMaxComm`, `025_levelMaxAssoc`, `026_levelMaxIdem`, `027_levelMaxAbsorb`, `028_inferVar`, `029_defEqLambda`, `030_peano1`, `031_peano2`, `032_peano3`, `033_letType`, `034_letTypeDep`, `035_letRed`, `107_proofIrrelevanceUnderBinder` |
| accept, other (2) | `level-index-out-of-order`, `sparse-name-index` |
| reject, tutorial (8) | `002_badDef`, `009_forallSortBad`, `010_nonTypeType`, `011_nonTypeAxiom`, `012_nonPropThm`, `014_selfProof`, `019_tut06_bad01`, `132_dup_defs` |
| reject, bugs (4) | `closure-level-subst`, `const-level-arity`, `open-term-cache-context`, `pi-closure-context` |

CAUTION: the fragment is a syntactic filter. `tutorial/107_proofIrrelevanceUnderBinder` is in it, but it needs proof irrelevance, which M1 does not have. For that test, the correct M1 verdict is UNKNOWN or ACCEPTED, never REJECTED.

To make the list again:

```sh
python3 -I scripts/arena-corpus-stats.py corpus/arena --json build/arena-corpus-stats.json > build/arena-corpus-stats.md
```

## Harness

`scripts/run-arena.py` (Python 3, standard library only) runs a checker command over the corpus.

```sh
make arena                                        # our checker, all tests
make arena ARENA_ARGS="-j 4 tutorial/"            # filter by name substring
python3 -I scripts/run-arena.py --compare-official \
  --checker 'elan run leanprover/lean4:v4.36.0 leanchecker --from-export "$IN"'
```

- The command runs with `/bin/sh -c` in the repository root. The test file is on stdin, and its path is in `$IN`, as in the arena.
- Exit code to status: 0 accepted, 1 rejected, 2 declined, other code or signal error. A test that does not stop in time is `timeout`. The script kills the full process group.
- Options: `--timeout S` (default 60), `--arena-timeouts` (use the per-test limits from `results.json`), `-j N`, `--skip SUBSTR`, `--max-size BYTES`, `--compare-official` (compare each status with the `official` row in `results.json`), `--output FILE` (default `build/arena-results.json`).
- The script prints the wrong accepts first. Then it prints the summary, the per-category table, the wrong rejects, errors and timeouts, and the total time.
- The script exits 1 if there is a wrong accept.

Our exit codes 3 (internal error) and 4 (input error) are `error` for the arena, not `declined`.

## Baseline: official leanchecker v4.36.0

Command (2026-12-01, Apple M-series laptop, 8 cores, 16 GB, shared with other jobs):

```sh
python3 -I scripts/run-arena.py -q -j 4 --timeout 600 --compare-official \
  --checker 'elan run leanprover/lean4:v4.36.0 leanchecker --from-export "$IN"' \
  --output build/arena-results-official.json
```

No test was skipped: the tarball has no mathlib-size test (see "Tests that are not in the tarball" for the 10 tests that are larger than 10 MB).

| Class | Tests |
|---|---:|
| WRONG ACCEPT | 0 |
| correct accept | 139 |
| correct reject | 98 |
| wrong reject | 0 |
| declined / error | 0 |
| timeout (600 s) | 1 (`perf/magma-list-deep-n36`) |

| Category | ok acc | ok rej | timeout | Sum of times (s) |
|---|---:|---:|---:|---:|
| bugs | 3 | 38 | 0 | 7.0 |
| corner-cases | 1 | 0 | 0 | 0.1 |
| init-prelude | 1 | 0 | 0 | 0.4 |
| other | 5 | 5 | 0 | 1.2 |
| perf | 35 | 8 | 1 | 1508.6 |
| tutorial | 94 | 47 | 0 | 26.1 |

Wall time 606 s. Each verdict agrees with the `official` (v4.35.0) row in `results.json`, except the timeout.

The timeout is a resource effect, not a verdict difference. The `perf/magma-*` tests need much memory: `perf/magma-list-pair-n21` uses 4.2 GB RSS. It took 437 s with 4 parallel jobs, but 15.8 s when it ran alone. With `-j 4` on a 16 GB machine the system swaps. When `perf/magma-list-deep-n36` ran alone, leanchecker accepted it in 224 s (36 s user, 85 s system, 5.1 GB RSS). The high system time shows memory pressure. `results.json` gives 42.8 s on the arena runner, with an arena limit of 360 s. Thus the baseline is 238 of 238 correct when the memory is sufficient.

Conclusions:

- The official checker v4.36.0 gives the expected outcome on each test in the tarball. The corpus and the harness agree.
- Run the `perf/` tests with `-j 1`, or skip them with `--skip perf/` during development. Use `--arena-timeouts` to get the arena limits.
- Wall times on this machine are not comparable with the times in `results.json`.

## Our checker: results per milestone stage

Command (Apple M-series laptop, shared with other jobs):

```sh
make exe && python3 -I scripts/run-arena.py --corpus corpus/arena --timeout 60 --jobs 4 --skip perf/magma --quiet
```

234 tests run; the 4 `perf/magma-*` tests are skipped (memory, see above).

| Stage | WRONG ACCEPT | correct accept | correct reject | wrong reject | declined | error | timeout |
|---|---:|---:|---:|---:|---:|---:|---:|
| Before M3 (M2 kernel, NDJSON reader) | 0 | 31 | 15 | 0 | 188 | 0 | 0 |
| M3 stage 1: inductive declarations, generated recursors, I-EXPORT | 0 | 73 | 81 | 44 | 36 | 0 | 0 |
| M3 stage 2: R-IOTA, R-IOTA-K, theorems unfold (Q-3), safe `opaque` records | 0 | 85 | 63 | 3 | 83 | 0 | 0 |
| M3 stage 3: T-PROJ, R-PROJ, C-PROJ, C-ETA-STRUCT, C-UNIT, R-IOTA-ETA | 0 | 96 | 76 | 0 | 62 | 0 | 0 |
| M3 stage 4: quotients (Q-INIT, R-QUOT) | 0 | 102 | 77 | 0 | 55 | 0 | 0 |
| V-6: a safe declaration that uses an unsafe or partial constant is rejected | 0 | 102 | 79 | 0 | 53 | 0 | 0 |
| M2-LIT, `--nat-extension validated` (default) | 0 | 118 | 86 | 0 | 25 | 0 | 5 |
| M2-LIT, `--nat-extension assume` | 0 | 119 | 87 | 0 | 25 | 0 | 3 |
| M3 stage 5: nested inductives (I-NESTED), `-j 3` on a loaded machine | 0 | 119 | 90 | 0 | 12 | 0 | 13 |
| M3 stage 5, the 13 timeouts again with `-j 1` | 0 | 119 | 90 | 0 | 20 | 0 | 5 |
| M3 stage 5, executable rebuilt, `-j 3`, machine less loaded | 0 | 119 | 90 | 0 | 20 | 0 | 5 |

Notes on stage 1:

- Every wrong reject needs a reduction that stage 1 does not have: iota (R-IOTA, for example `tutorial/078_boolRecEqns`, and the `brecOn` definitions that the equation compiler makes, which fail as `Nat.brecOn.go … type mismatch`), K-iota (`099_ruleK`) or unit eta (`108_unitEta1`). Before stage 1 these tests were declined, because their inductive records were pending. A wrong reject is not a soundness failure; stage 2 and stage 3 address them.
- Some correct rejects of stage 1 come from a missing reduction, not from the intended check. The intended checks of the inductive `bad/` tests are pinned by `inductive-export-arena-forgeries` (the inductive declaration itself is rejected, by the named rule).
- Declined: projections (`proj`, M3 stage 3), Nat and String literals (M2-LIT), `quot` (stage 4), `opaque` records (export reader) and nested inductives (I-NESTED).

Notes on stage 2:

- 18 correct rejects of stage 1 became declined. They were rejected only because iota was missing; with iota, the checker reaches a projection or a literal and declines. This is the intended change: a rejection must come from a rule, not from a missing reduction.
- The 3 wrong rejects need structure eta on the major premise (`075_typeSingletonRecReduction`, R-IOTA-ETA) and unit eta (`108_unitEta1`, `109_unitEta2`, C-UNIT). Stage 3 adds both.
- Declines (83): 47 reach a projection first, 8 a `quot` record, 3 nested inductives, 4 fuel exhaustion, the rest literals, unsafe or partial declarations, and dependencies.

Notes on stage 3:

- No wrong reject remains.
- Declines (62): 39 reach a Nat literal first (milestone M2-LIT), 7 a `quot` record (stage 4), 4 a nested inductive (stage 5), 5 fuel exhaustion (perf tests: `church-numerals`, `discarded-argument`, `discarded-argument-match`, `refute-cheap-last`, `shared-subterm`), 2 unsafe or partial declarations, and 5 only dependencies of these.

Notes on stage 4:

- `tutorial/126` … `131` are accepted; `bugs/quot-bad-type` is rejected by Q-INIT.
- Declines (55): Nat literals 39 (the largest group; milestone M2-LIT), nested inductives 4, fuel exhaustion 5, unsafe or partial 2 (`140_falseFromUnsafe`, `141_falseFromPartial`; the reference kernel rejects them, see below), dependencies only 5.

Notes after V-6:

- `140_falseFromUnsafe` and `141_falseFromPartial` are correct rejects.
- Remaining declines (53): Nat or String literals 39 (M2-LIT), nested inductives 4 (`bugs/nested-*`, `rec-rule-proof-irrel-nested`; all `bad/`), fuel exhaustion 5 (performance of lazy delta on the Courant–Leroy tests `church-numerals`, `discarded-argument`, `discarded-argument-match`, `refute-cheap-last`, `shared-subterm`), and 5 whose first non-dependency decline is one of these.
- I-EXPORT conversion path: on the `good/` corpus, 220 claimed recursor types and rules are not syntactically equal to the generated ones. In every case the difference is a type annotation (`outParam` and similar) in a parameter type, which the reference kernel removes (SPECIFICATION.md §7.7, Divergences). The claims type-check and convert.

Notes on M2-LIT (literals; doc/design/literals.md, doc/research/literals-v4.36.md):

- Commands: the default checker (mode `validated`), and `--checker './build/lean4lisp check --format ndjson --nat-extension assume -'`. The executable is now built with a 4 GiB heap (`make exe`).
- No literal decline remains. The 39 literal declines of V-6 are now accepts or rejects, except where a later step declines (below).
- `assume` declines (25) and timeouts (3): nested inductives 4 (`bugs/nested-*`, `rec-rule-proof-irrel-nested`) plus 6 whose first decline is a nested inductive in their prelude (`init-prelude`, `grind-ring-5`, `ite-taken-branch(-bad)`, `loop-unfolded-once(-bad)`), and perf tests with fuel or depth exhaustion (18) or a timeout (`fueled-chain`, `grind-field-kernel-cancel`, `proj-lazy-struct`).
- `validated` differs from `assume` on `bugs/nat-log2-not-native` (accept in both), `bugs/nat-shift-huge` (declined: `Nat.shiftRight` is not validated and unfolds on 2^64), `bugs/str-lit-utf8-bad` (timeout: refuting it computes UTF-8 encodings through `Nat.div` and `Nat.mod`, which unfold), and more perf timeouts. That is the expected cost of never trusting an unvalidated operation.
- On the v4.36 preludes of the corpus (`init-prelude`, `perf/short-circuit-and`, `perf/gf3-matrix-product`, `bugs/nat-shift-huge`), NATOP-VALID validates add, sub, mul, pow, shiftLeft, beq and ble; div, mod, gcd, land, lor, xor and shiftRight stay unvalidated.
- `perf/app-lam` crashed with a fatal heap exhaustion in GC under the old 1 GiB heap (exit 1, a wrong reject; SOUNDNESS.md R-RES-2). With 4 GiB it is UNKNOWN (fuel).

Notes on M3 stage 5 (nested inductives; SPECIFICATION.md §7.7.1, `src/kernel/nested.lisp`):

- No nested-inductive decline remains. `init-prelude` is accepted (1840 declarations).
- The 5 nested `bad/` tests are rejected: `nested-name-capture` (the claimed rhs mentions `_nested.Cov_1.rec`, which is not a constant: INFER-CONST), `nested-rec-hijack` (`Tree.rec_1` is already declared: I-FRESH), `nested-rec-rule-nfields` (I-EXPORT), `nested-unused-param` (the original constructor type is ill-typed; the translation drops the bad parameter argument: R-NEST-1), `rec-rule-proof-irrel-nested` (the claimed rhs does not have the rule type).
- The machine was loaded (other jobs, plus the `Init` run below), so the `-j 3` run has 13 timeouts. Run alone (`-j 1`), 8 of them stop before 60 s with a resource decline, and 5 stay timeouts: `bugs/str-lit-utf8-bad`, `perf/fueled-chain`, `perf/grind-field-kernel-cancel`, `perf/grind-ring-5`, `perf/proj-lazy-struct`.
- Every remaining decline is a resource limit (fuel or depth), not a missing feature:
  - fuel: `church-numerals`, `discarded-argument`, `discarded-argument-match`, `let-fold`, `refute-cheap-last`, `shared-subterm`, `app-lam` (`dag_app_binder`), `proj-applied-struct-bad`, `proj-applied-struct-arg-bad`, `unfold-before-literal(-bad, -fallback)`;
  - depth limit (`*max-depth*` = 20000) in conversion, recursion `defeq-p → app-congruence-p → lazy-delta-step`: `bugs/nat-shift-huge` (`natShiftRightHuge`), `perf/gf3-matrix-product` (`Gf3Bench.big._proof_1_1`), and the Omega preludes of `ite-taken-branch(-bad)`, `loop-unfolded-once(-bad)`, `short-circuit-and(-bad)`. Their first decline is `_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary.eq_def` (or `Lean.Omega.IntList.sub_eq_add_neg`, `mul_distrib_left`, `sum_add`). `--nat-extension assume` gives the same result.
- CAUTION: `run-arena.py` stores a truncated stdout for each test in `build/arena-results.json`. To find the first decline of a large test, run the test alone.

## Real modules of the v4.36.0 toolchain

Export (the export is gitignored, in `corpus/modules/`):

```sh
TC=~/.elan/toolchains/leanprover--lean4---v4.36.0
LEAN_PATH=$TC/lib/lean $TC/bin/leanexport Init.Core > corpus/modules/Init.Core.ndjson
```

Without `--`, `leanexport MOD` exports every constant of MOD and of its imports. The export of `Init.Prelude` is byte-identical to the arena `good/init-prelude.ndjson`.

Results (2026-12-01, same machine, loaded; our time is user CPU of `./build/lean4lisp check --format ndjson`, mode `validated`; leanchecker is `leanchecker --from-export`):

| Module | Size | Declarations | Our verdict | Our time | leanchecker | leanchecker time, RSS |
|---|---:|---:|---|---:|---|---:|
| `Init.Prelude` | 3.8 MB | 1840 | ACCEPTED | 6.2 s | accepts | 0.7 s, 62 MB |
| `Init.Core` | 6.5 MB | 3480 | ACCEPTED | 9.8 s | accepts | 1.1 s, 65 MB |
| `Init.Data.Nat.Gcd` | 16.8 MB | 7630 | UNKNOWN: 7502 accepted, 7 resource declines, 121 dependencies | 22.3 s | accepts | 1.6 s, 82 MB |
| `Init` | 348 MB (6.5 M lines) | 58547 | 2026-12-01: not finished (stopped after 80 min). 2026-12-03 (`dev` 1b74df7, all 14 operations validated): UNKNOWN: 58526 accepted, 0 rejected, 5 resource declines, 16 dependencies | 189 s (208 s wall, 7.1 GB) | accepts | 118 s, 572 MB |

First failures (`Init.Data.Nat.Gcd`; all depth limit in conversion, INFER-APP): `_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary.eq_def` (first in file order), `Array.reverse.loop._unary.eq_def`, `_private.Init.Data.Array.Basic.0.Array.eraseIdx._unary.eq_def`, `Array.mapM.map._unary.eq_def`, `Array.zipWithMAux._unary.eq_def`, `instMonadAttachExceptTOfMonad`, `List.unzip_eq_unzipTR`. Most are the `eq_def` equations of definitions by well-founded recursion (`._unary`). Probe: with `*max-depth*` = 2 000 000 in a thread with a large control stack, `ite-taken-branch-bad` exhausts the control stack in the same recursion before any verdict, so the descent does not end within a larger limit. A bigger limit does not fix it; the conversion algorithm must avoid the descent (for example, Lean's order of lazy delta steps and argument comparison).

`Init` contains `Init.Data.Nat.Gcd` and its imports, so it has at least the 7 declines above. Our checker is 9 to 14 times slower than leanchecker on these modules; on `Init` the factor is more than 18.

This is the path to Mathlib: the next blocker is the conversion strategy on well-founded recursion and the depth of `defeq-p`, not a missing kernel feature.

## Performance stage (2026-12-01, ARCHITECTURE.md ADR-017 to ADR-021)

CAUTION: the laptop was shared with other heavy jobs during this stage (load average 12 to 28 on 8 cores). Wall times and arena timeouts are noisy. CPU times (user + sys of the supervised run) are better for comparison. Only the verdicts are firm.

### Real modules

| Module | Before (verdict, time) | After (verdict) | After, time |
|---|---|---|---|
| `Init.Prelude` | ACCEPTED, 6.2 s user | ACCEPTED (1840) | 1.9 s wall unloaded; 0.4 s user + 1.2 s sys loaded |
| `Init.Core` | ACCEPTED, 9.8 s user (7.6 s wall) | ACCEPTED (3480) | 1.8 s wall unloaded (0.8 s user + 0.7 s sys) |
| `Init.Data.Nat.Gcd` | UNKNOWN: 7 resource declines, 121 dependencies; 22.3 s user | **ACCEPTED (7630)** | 3.9 s wall unloaded (2.2 s user + 1.2 s sys) |
| `Init`, `--nat-extension assume` | not finished after 80 min | UNKNOWN: 58526 ACCEPTED, 5 resource, 16 dependency, 0 REJECTED | 3701 s wall loaded (447 s user + 669 s sys), 2.46 GB RSS |
| `Init`, mode `validated` (default) | not finished after 80 min | not finished in this session (UNKNOWN expected: fuel declines on `UInt*`/`Int*`/UTF-8 lemmas) | each fuel decline costs about 25 s CPU; the partial run was stopped |

leanchecker: `Init` 118 s, 572 MB. Our `Init` CPU time is about 9.5 times leanchecker's (assume mode), most of it system time in the garbage collector (page zeroing).

The 5 resource declines of `Init` (mode `assume`) are `Int16/32/64.instRxcHasSize_eq` and `Int32/64.instRxiHasSize_eq` (`Init.Data.Range.Polymorphic.SInt`): depth limit or fuel while they compute with signed 16-, 32- and 64-bit bounds. In mode `validated`, more declarations decline: `Nat.div`, `Nat.mod`, `Nat.land`, `Nat.shiftRight` and `Nat.gcd` are not validated (NATOP-VALID), so they unfold on numerals up to 2^64 (for example `ByteArray.utf8DecodeChar?` proofs, `UInt*`/`Int*` lemmas).

Update 2026-12-03 (ADR-028): the 5 SInt declines were lazy delta folding open terms. `nat-reduce` put the arguments of `Nat.sub` in whnf on terms with a free variable (`hi`, `lo`); iota then expanded 65536, 2^32 or 2^64 one `Nat.succ` at a time, while the two sides differed only in `16` against `Nat.succ 15`. Lazy delta now folds an open side only when the other side cannot unfold. Full `Init`, mode `validated`: 58,547 ACCEPTED, 0 REJECTED, 0 UNKNOWN, 127 s.

Transparency on real input (verdict lines compared; resource messages ignored): `Init.Prelude`, `Init.Core` and `Init.Data.Nat.Gcd` give identical verdicts with `--no-infer-cache --no-whnf-cache --no-hints` and without them.

### Arena

Command: `python3 -I scripts/run-arena.py --corpus …/corpus/arena --timeout 120 --jobs 2 --skip perf/magma --quiet`, then `perf/magma` with `--jobs 1`.

| Run | WRONG ACCEPT | correct accept | correct reject | declined | timeout | magma (4) |
|---|---:|---:|---:|---:|---:|---|
| Before (M3 stage 5) | 0 | 119 | 90 | 21 | 4 | skipped |
| After, load about 8 to 15 | 0 | 122 | 92 | 11 | 9 | 1 accept, 3 timeout |
| After, final binary, load about 25 | 0 | 121 | 93 | 5 | 15 | 4 timeout |

The two "after" runs use the same kernel except the reduction-cache policy (a fixed cap, then memory pressure, ADR-020). The differences between them are load: tests near the 120 s limit move between correct, declined and timeout. New decisions compared with "before": `perf/church-numerals`, `perf/discarded-argument`, `perf/ite-taken-branch`, `perf/proj-lazy-struct`, `perf/refute-cheap-last` (correct reject), `perf/magma-list-pair-n7` (one run). `perf/let-fold` passed in 0.04 s only with ADR-022, which was reverted. `bugs/open-term-cache-context`, `pi-closure-context` and `closure-level-subst` stay correct rejects with the new caches. `perf/gf3-matrix-product` stops with "heap limit reached" (UNKNOWN) instead of a fatal heap exhaustion. Two tests got worse: `perf/app-lam` (ACCEPTED in 74 s without the heap budget; it needs more than 2 GiB of live heap, now UNKNOWN "heap limit") and `perf/proj-applied-struct` (ACCEPTED in 7 s with `--no-hints`; with the reference order of ADR-019 it evaluates the structure, as the reference kernel does in 19 s, and times out at 120 s).

Remaining declines and timeouts (all resource limits): Omega preludes (`ite-taken-branch*`, `short-circuit-and*`, `loop-unfolded-once*`), `unfold-before-literal*` (the reference kernel also evaluates `slowA`; it needs 20 s and 1.4 GB), `proj-applied-struct*`, `discarded-argument-match`, `shared-subterm`, `fueled-chain`, `grind-*`, `gf3-matrix-product`, `bugs/nat-shift-huge` (mode `validated`: `Nat.shiftRight` on 2^64 unfolds), the `magma` tests (memory).

### Profile (sb-sprof, `Init.Data.Nat.Gcd`)

Before the stage, the top items were: garbage collection (`__bzero`, `__ulock_wait2`, about 40 %; 10 s of GC in 15 s of checking with SBCL's default nursery), `expr-instantiate-levels` in INFER-CONST (29 %), `instantiate` (22 %), `%fold-expr` (constant scans, 8 %), hash-table allocation for the memo tables. On `perf/discarded-argument`: `%assoc-eq` in the conversion cache (51 %), then `expr-equal` on long numerals (38 %). After the stage the checking time of `Init.Data.Nat.Gcd` in the development image went from 17.9 s to 2.3 s.

### Std and Mathlib

Measured 2026-12-04 (WP-STD; doc/CHECKPOINT.md has the details and ARCHITECTURE.md ADR-032, ADR-033 the fixes).

How the inputs were made:

- `Std`: `leanexport Std` of the v4.36.0 toolchain (as `Init`): 558 MB, 96,627 declarations, 24 s. It contains `Init`.
- Mathlib: a Lake project outside the repository (`lakefile.toml` with `require mathlib` at `rev = "v4.36.0"`, the mathlib4 tag of commit fc4f59e5; `lean-toolchain` `leanprover/lean4:v4.36.0`). `lake update` builds the cache tool and runs `cache get` (9,117 `.ltar` files from cache.mathlib.org; `.lake` is 7.4 GB). Then `lake env leanexport Mathlib.X.Y > X.ndjson`; the toolchain's `leanexport` must be on `PATH`. The export of a module contains its whole import closure (Init, Std, Lean, Lake, Batteries, Qq, Aesop, …). `Mathlib.Logic.Basic` does not exist at this commit. `leanexport M -- D1 D2 …` exports only the closure of the named declarations, which gives small repro files.

| Input | Size | Declarations | ACCEPTED | REJECTED | UNKNOWN (roots) | Wall | Max RSS |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Std`, before WP-STD | 558 MB | 96,627 | 96,220 | 0 | 407 (23) | 10:49 | 8.0 GB |
| `Std` | | | 96,411 | 0 | 216 (2) | 4:37 | 5.1 GB |
| `Mathlib.Algebra.Group.Defs`, before WP-STD | 512 MB | 113,762 | 113,510 | 25 | 227 (21) | 10:15 | 7.3 GB |
| `Mathlib.Algebra.Group.Defs` | | | 113,749 | 0 | 13 (1) | 4:07 (loaded) | 4.8 GB |
| `Mathlib.Data.Real.Basic` | 818 MB | 190,668 | 190,655 | 0 | 13 (1) | 7:14 (loaded) | 4.7 GB |

Mode `assume` on Std gives the same counts (no extension reported). The roots before WP-STD: 21 `Std.Time` unit-conversion proofs (`decide +kernel` over `Rat`; ADR-032: K before the whnf of the major premise), and 25 projections of recursive structures from Lean, Lake and Mathlib (ADR-033). The roots after it are fuel limits (10^7 per declaration), all ACCEPTED with `--fuel 100000000`:

- `Std.Tactic.BVDecide.BVExpr.bitblast.blastAdd.go._unary.eq_def` and `mkOverflowBit.go._unary.eq_def` (Std only; 214 by dependency for the two). The parked cheap projections (branch `wp-cheapproj`) accept these two but leave 4 other BVDecide roots near the bound.
- `_private.Batteries.Data.Char.Basic.0.Char.any._proof_1` (Mathlib; 12 by dependency): `Nat.add (c + 57343) 1 ≡ Nat.add c 57344` with c free; argument congruence puts `c + 57343` in whnf, and the succ fold walks its 57,343 `Nat.succ` levels. By reading, the reference kernel's `whnf` does the same (`reduce_nat` has no free-variable guard), without fuel.

`--engine kc` on Std: 96,570 ACCEPTED, 0 REJECTED, 57 UNKNOWN (3 OutOfFuel roots in BVDecide), 1 h 42 min (loaded), 7.8 GB; no decided disagreement with the CL kernel. Full Mathlib (6.3 GB, 721,845 declarations; scratch build with a 40 GB heap, 2 h cap): 248,737 ACCEPTED, 0 REJECTED, 15,529 UNKNOWN (215 fuel roots) on the first 264,266 declarations (37 %; the rest not checked). The sampled root is ACCEPTED with `--fuel 100000000`.

## Our checker before the NDJSON reader (historical)

`./build/lean4lisp check --format ndjson -` does not yet read NDJSON. The current CLI does not know `--format ndjson`. It prints the usage text and gives exit 4 (UNKNOWN, input). Thus the harness gives:

| Class | Tests |
|---|---:|
| WRONG ACCEPT | 0 |
| correct accept / reject | 0 |
| declined | 0 |
| error | 238 |

All 238 tests are `error` (exit 4), not `declined`. The arena scores an error like a decline, but it is better to give exit 2 for a construct that is not supported. When the NDJSON reader is added, examine the exit code for an unsupported construct.

## WP-FUEL: default fuel 10^8 (2026-12-05, ADR-034)

Arena, 60 s, CL `-j 4` and KC `-j 3` side by side (accept/reject/declined/error/timeout): CL 126/94/13/0/1 -> 128/94/8/0/4, KC 125/92/0/6/11 -> 126/92/0/6/10; WRONG ACCEPT 0 in all four runs. CL newly decided: `perf/fueled-chain`, `perf/grind-ring-5`, `perf/shared-subterm` (correct accept). Declines that became timeouts because they run longer before UNKNOWN: `perf/ite-taken-branch-bad` (alone 36 s -> 370 s, still UNKNOWN), `perf/discarded-argument-match` (13 s -> 114 s, UNKNOWN). `perf/short-circuit-and` timed out under load; alone it is ACCEPTED in 39 s with both binaries. Time of all `bad/` tests: CL 104 s -> 146 s; KC 272 s -> 268 s.

| Input | ACCEPTED | REJECTED | UNKNOWN | Wall (loaded) | Max RSS |
|---|---:|---:|---:|---:|---:|
| `Init` | 58,547 | 0 | 0 | 4:15 | 4.65 GB |
| `Std` | 96,627 | 0 | 0 | 10:52 | 5.6 GB |
| `Mathlib.Algebra.Group.Defs` | 113,762 | 0 | 0 | 7:46 | 4.7 GB |
| `Mathlib.Data.Real.Basic` | 190,668 | 0 | 0 | 9:57 | 5.0 GB |

`--engine kc` on Std: capped at 5 h after 42 % (40,395 ACCEPTED, 0 REJECTED, 39 UNKNOWN; the same 3 BVDecide OutOfFuel roots now at 10^10 KC steps), 7.7 GB; no decided disagreement with CL. Full Mathlib: doc/CHECKPOINT.md (WP-FUEL).
