# Lean4Lisp Roadmap

Mission: an independent Lean 4 kernel designed to minimise the intellectual burden of trusting a machine-verified proof.

Each milestone has deliverables, **exit criteria that are executable checks**, and risks. A milestone is complete only when `make test` passes and CI is green.

## Status summary

| Milestone | Status |
|---|---|
| M0 Specification and architecture | Done (2026-11-30). Documents are kept up to date as work proceeds. |
| M1 Minimal dependent type theory | Done (2026-11-30). |
| M2 Lean-compatible logical core | Partial. Done 2026-12-01: proof irrelevance, opaque declarations, reducibility hints (they order lazy delta only, ADR-019), conversion cache, DAG-aware walkers, Nat and String literals with validated or reported acceleration (M2-LIT, `src/kernel/literal.lisp`). To do: mdata, dependent generator. |
| M3 Inductive machinery | In progress. Stage 1 done 2026-12-01: inductive declarations (non-nested, mutual, reflexive), generated recursors, comparison with the export (`src/kernel/inductive.lisp`). Stage 2 done: iota, K-iota, theorem unfolding. Stage 3 done: projections and eta. Stage 4 done: quotients. Stage 5 done: nested inductives through the auxiliary mutual translation (`src/kernel/nested.lisp`, SPEC §7.7.1, [ASSUMPTION]). The arena `init-prelude` and the full `Init.Core` export are accepted. |
| M4 Interoperability | Partial: NDJSON reader for format 3.1.0 (`src/shell/json.lisp`, `src/shell/export.lisp`; in KC: `kernel/export.kc`, ADR-024) and CLI `--format ndjson`, stdin. No toolchain, arena runner or differential tests yet. |
| M5 Hardening | Started 2026-12-01: performance stage for real modules (ADR-017 to ADR-021; ADR-022 rejected): conversion loops and the reference order with hints, inference and reduction caches, structural hash, resource limits sized to the machine, incremental output. `Init.Data.Nat.Gcd` is ACCEPTED. Results: doc/research/arena-corpus.md, "Performance stage". |
| KC port (ADR-015) | M1+M2 fragment done (2026-12-01): `kernel/*.kc`, `--engine cl\|kc\|kc-ref`, `--certify`, differential tests. M3 done (2026-12-01): `kernel/inductive.kc`, `kernel/quot.kc`, iota, projections, eta, quotients; ADR-016 sharing strategies. M2-LIT and I-NESTED done (2026-12-01): `kernel/literal.kc`, `kernel/nested.kc`, the trust modes in the environment (ADR-023); the differential tests have no allowance any more. WP-R done (2026-12-02): the export reader in KC (`kernel/export.kc`) after a fixed JSON step in each interpreter (ADR-024); the CL reader leaves the certified trust chain. NATOP-VALID of div, mod, shiftRight (ADR-025) and of gcd, land, lor, xor (ADR-027) ported (2026-12-02). WP-KC-INIT (2026-12-03): the C-CONST branch of ADR-017 in KC, per-function compilation of the compiled path, S-2 memo bound 2,000,000 (ADR-029); `--engine kc` no longer crashes on full `Init`; it is slow (about 10 h projected) and declines one declaration on fuel (doc/CHECKPOINT.md). WP-KC-HINTS (2026-12-03): KC lazy delta follows the reducibility hints as the CL kernel does (ADR-019, KC note); the declaration that declined on fuel is ACCEPTED; three Arena projection tests become slower, as in CL (ADR-019 KC note). WP-KC-MEMO (2026-12-03): the compiled path has its own S-1/S-2 (`kc/strategy.lisp`, ADR-030) with the same fuel, per declaration, as before; about 4 to 5 times faster on the WP-KC-INIT inputs. Full Init: `--engine kc` ACCEPTED (58,547 declarations, about 37 min). WP-CHEAP-PROJ parked on branch `wp-cheapproj` (2026-12-04, trusted-code cost against one Arena test). WP-KC-STEP (2026-12-05, ADR-035): S-1 generations of the compiled path keep the exported nodes (the KC environment), allocation-free memo lookups; same fuel; KC steps 8 to 9 times faster on the BVDecide roots of Std, Std `--engine kc` finishes (1 h 52 min: 96,570 ACCEPTED, 57 UNKNOWN from the same 3 OutOfFuel roots), full Init 1.6 times faster. The roots need less work, not faster steps: KC judges a subterm again in every deeper local context and substitutes into closed subterms. ADR-036 (Proposed, needs the user; measured on a scratch build: Std 96,627 ACCEPTED in 23 min, Init 13 min). To do: KC speed of the reference interpreter (`--certify` on full Init is impractical), proofs of the contracts. |

## KC port (ARCHITECTURE.md ADR-015)

Deliverables (done 2026-12-01):

- `kernel/encoding.md`: the KC encoding of names, levels, expressions (de Bruijn indices for bound variables, de Bruijn levels for free variables), contexts, constants, the environment and declarations; decoding and invariants ENC-1 to ENC-7.
- `kernel/{level,name,expr,subst,context,env,reduce,defeq,infer,decl}.kc`: the M1+M2 kernel. Entry point `(check-declaration env decl)`. Every function has a CONTRACT header with rule tags (CORRECTNESS.md §3).
- `src/shell/kc-bridge.lisp`: CL reader structures to KC values (since ADR-024 the oracle path only; the driver is `src/shell/kc-driver.lisp`).
- CLI: `--engine cl|kc|kc-ref` and `--certify` (re-check on the KC reference interpreter; a difference exits 3).

Exit criteria (executable):

- `test/test-kc-kernel.lisp`: the CL and KC kernels give the same verdict status and category on the unit corpus (69 inputs, 1116 verdicts), targeted inputs, direct declarations, generated terms and the export fixtures; the reference interpreter on a subset.
- `make kc-kernel-bench`: the same agreement on all 234 arena files (0 differences).
- `make kc-diff`: `kc/test/programs/kernel.kc` runs the kernel on the CL and Python reference interpreters and the compiled path.
- `make mutants`: the 26 `kc-*` mutants are killed.
- `tcb-kc-every-function-has-contract`, `tcb-kc-contract-rule-tags-exist`.

Measured cost (kernel time only, reading excluded; `make kc-kernel-bench`):

| Input | cl | kc | kc-ref |
|---|---|---|---|
| unit corpus, 69 inputs (mean of 20 runs) | 0.9 ms | 12 ms (×13) | 144 ms (×150) |
| arena files decided by the CL kernel, 46 files (mean of 10 runs) | 0.5 ms | 7 ms (×15) | 42 ms (×90) |
| all 234 arena files, including the shell work for undecided items | 324 ms | 330 ms (×1.0) | 388 ms (×1.2) |

### KC port of M3 (done 2026-12-01)

Deliverables:

- `kernel/inductive.kc`: I-FRESH, I-CLOSED, I-TYPE, I-MUTUAL, I-CTOR, I-UNIV, I-POS, I-RESULT, I-NESTED (UNKNOWN), I-ELIM, I-K, I-REC (mutual, reflexive), block-wide isRec and isReflexive, I-EXPORT (a claim that is not syntactically equal must type-check before the conversion check), and a self-check of the generated objects.
- `kernel/quot.kc`: Q-INIT, with the fixed types in de Bruijn form.
- `kernel/reduce.kc`, `infer.kc`, `defeq.kc`, `env.kc`: R-IOTA, R-IOTA-K (index check), R-IOTA-ETA, R-PROJ, R-QUOT, T-PROJ (Prop test: declared result level or inference, as the CL kernel), C-PROJ, C-ETA-STRUCT, C-UNIT; theorems unfold (Q-3).
- `kernel/encoding.md`: kinds with derived data, `InductiveDecl`, `QuotDecl`, claims, ENC-8.
- `src/shell/kc-bridge.lisp`: inductive blocks with every claim, quotient records. `verdict.lisp` no longer declines inductive input for the KC engines.
- ADR-016 (hash-consing, `define-memo`) in both reference interpreters and the compiler; calculus.md C-13.

Exit criteria (executable):

- `kc-kernel-m3-corpus-agrees`: every input of the M3 tests (165 inputs, 1871 verdicts) gives the same verdict on the CL and KC kernels; `kc-kernel-quot-forgeries-agree`; the export fixtures.
- The kc-subset (KC UNKNOWN where CL decides) was allowed only for literal and nested cases. It is removed since the KC port of M2-LIT and I-NESTED (below).
- `make mutants`: the M3 `kc-*` mutants are killed.
- Arena: see README.md *Status*.

### KC port of M2-LIT and I-NESTED (done 2026-12-01)

Deliverables:

- `kernel/literal.kc`: NAT-SHAPE, BOOL-SHAPE, STR-SHAPE, T-NATLIT, T-STRLIT, C-NATLIT (conversion, iota on a literal major premise, the succ folding), C-STRLIT (conversion, iota and projections), R-NATOP for the 14 operations with the size guard of calculus.md §3 (bit length by repeated squaring), bitwise operations, gcd and powers from the primitives, NATOP-VALID with the mode `(NatOff)`; since 2026-12-02 also NATOP-DIV, NATOP-MOD and NATOP-SHR with the checked-term builder (ADR-025), and NATOP-GCD and NATOP-BW with FIX-PARTS (ADR-027).
- The environment is `(Env tree mode)`; constants carry an assumption list (axioms and `(Ext op)` extension IDs) and a validated flag (kernel/encoding.md §5). In mode `assume` the driver finds the extension IDs by new runs on `(NeedExtension)` (ARCHITECTURE.md ADR-023).
- `kernel/nested.kc`: the translation of a nested block to a mutual block (auxiliary types in worklist order, one per member of a nested mutual J, recursors `I_1.rec_k` named after the first type) and back; `numNested`; block-wide flags of the translated block; I-CTOR on the original constructor types; self-check of the translated-back recursors; I-EXPORT matching the recursors by name. R-IOTA takes the field offset from the constructor's own parameter count.
- `src/shell/kc-bridge.lisp` passes the trust mode and returns the axioms and the extension IDs to `verdict.lisp`.

Exit criteria (executable):

- The differential tests have **no allowance**: any difference in status or category, and any difference in the axioms or extension IDs of an accepted declaration, fails. The literal and nested test inputs are recorded and replayed (the literal ones in the modes validated, assume and off); the export fixtures run in the modes validated and assume (since the KC port of ADR-027 the natop fixtures run on the reference interpreter in mode validated, their preludes in every mode in `kc-kernel-natop-corpus-agrees`); `kc-kernel-nested-forgeries-agree`.
- `make mutants`: the M2-LIT and I-NESTED `kc-*` mutants are killed; the equivalent ones are in `EQUIVALENT` with a justification.
- Arena and `--certify`: see README.md *Status*.

WP-R, the export reader in KC (ARCHITECTURE.md ADR-024). Status: done 2026-12-02; every exit criterion below passed on the final code.

- calculus.md §10 C-14: the JSON step, part (i) of each reference interpreter (at most 90 lines; the rest of each file stays at most 460 lines).
- `kernel/export.kc`: RD-1 … RD-13 and M-1 … M-7, now normative in SPECIFICATION.md §8.7, with a CONTRACT for every function (O-READ-1).
- `src/shell/kc-driver.lisp` (split from `kc-bridge.lisp`): the driver of the KC reader and of the KC kernel. CLI `--reader cl|kc`; `--certify` reads the file again with the KC reader on the reference interpreter.

Exit criteria (executable):

- `make test` prints "0 failures, 0 errors", including `test/test-kc-reader.lisp`: the CL and KC readers agree on every fixture and on mutated exports, a negative case for each RD rule, the verdicts agree with both readers, every fixture certifies (since the KC port of ADR-027 the four large natop fixtures are read on the compiled engine only and skipped by the verdict and certify suites, see test-kc-reader.lisp), the Python JSON step agrees (`kc-reader-*`), and `tcb-kc-reference-interpreter-size` (the part (i) budget).
- `make kc-diff`: the JSON step and `read-export` agree on the three paths.
- `make kc-reader-diff ARENA_DIR=corpus/arena`: the CL and KC readers agree on the arena corpus.
- `make mutants`: every `kc-read-*`, `kc-json-*` and `certify-*` mutant is killed.
- `make traceability` gives no diff; `make tcb-size` matches SOUNDNESS.md §2.4.
- Arena with `--certify`: results recorded in README.md *Status*.

Next:

1. Written proofs of the contracts, bottom-up (CORRECTNESS.md §6). O-READ-1 can come first: it depends only on O-ENV-1 (the reader is first-order and has no binders).
2. Done in WP-CERTIFY (ADR-038): the value of each reference run keeps its S-1 data (`*KEPT*`), so a large live value is not walked again after a clear (SOUNDNESS.md R-KC-8); the JSON step runs per chunk. Full `Init` and Std are CERTIFIED (`--engine kc --certify`, 4 h 46 min and 4 h 3 min, 40 GiB heap). Open: `*KEPT*` is never emptied, and the reference interpreter is still far slower per KC step than the compiled path (doc/CHECKPOINT.md, WP-CERTIFY).

## M0 Specification and architecture: DONE

Deliverables:

- `SPECIFICATION.md`, `ARCHITECTURE.md`, `SOUNDNESS.md`, `ROADMAP.md`.
- Research notes in `doc/research/`.

Exit criteria:

- `test-tcb.lisp`: every registered rule cites a `SPEC §` tag that exists in `SPECIFICATION.md`.

## M1 Minimal dependent type theory: DONE

What exists now:

- **Names.** Interned hierarchical names, `EQ` equality, case-sensitive.
- **Levels.** `zero/succ/max/imax/param`, the reference semantics `level-eval`, the complete `level<=`/`level-equiv`, and level instantiation.
- **Expressions.** `bvar`, `fvar` (kernel only), `sort`, `const`, `app`, `lam`, `pi`, `let`. `nat-lit`, `str-lit` and `proj` are represented but give UNSUPPORTED. Each node caches the exact `lbr` and `has-fvar`.
- **Substitution.** Capture-avoiding `instantiate` (lifts open values), `abstract1`, `lift`.
- **Reduction.** Beta, zeta, zeta-fvar and delta (definitions only), under fuel and a depth limit.
- **Conversion.** Reflexivity, sorts (level equivalence), binders, constants, application congruence, lazy delta by height, and eta.
- **Inference.** T-SORT, T-CONST (level arity and scoping), T-VAR, T-PI (imax), T-LAM, T-APP, T-LET, all written with `DEFRULE`. There is no infer-only mode.
- **Declarations.** Axiom, definition and theorem (type must be a Prop). Checks: fresh name, distinct universe parameters, closed terms. Transitive axiom tracking.
- **Verdicts.** ACCEPTED, REJECTED or UNKNOWN with a category; axiom policy; dependency tracking; storage-condition taint; exit codes 0–4.
- **CLI.** `lean4lisp check FILE` (S-expression syntax) and `lean4lisp rules`.
- **Tests.** Unit, property (SplitMix64 replay), metamorphic and TCB-static tests, in `make test`.
- **Mutation testing.** `make mutants`: 23 curated mutants of kernel and verdict code. The suite must kill each one.

Exit criteria (all pass):

- `test-typing.lisp`: valid judgments are accepted. Invalid ones are rejected with the expected category (Type : Type, argument mismatch, non-function application, undeclared level, wrong imax).
- `test-properties.lisp`: generated well-typed terms are accepted, and mutants are rejected.
- `test-verdict.lisp`: fuel, depth and storage conditions give UNKNOWN.
- `make mutants`: 0 surviving mutants.

## M2 Lean-compatible logical core

Deliverables:

1. **Proof irrelevance.** (Done.) Conversion rule C-PROOF-IRREL, with type inference in `defeq-p` on checked terms only. This flips the test `decl-theorems-do-not-unfold`, which records the M1 behaviour.
2. **Opaque declarations.** (Done.) A type with no equation. Decide whether theorems unfold (Q-3), with reference-kernel evidence.
3. **mdata** stripping (in the reader) and `letE.nondep` ignored.
4. **Nat literal extension.** (Done, M2-LIT.) NAT-SHAPE and BOOL-SHAPE; R-NATOP for the 14 operations that v4.36.0 computes (`add sub mul div mod gcd beq ble land lor xor shiftLeft shiftRight pow`; not `log2`, doc/research/literals-v4.36.md). NATOP-VALID validates add, sub, mul, pow, shiftLeft, beq and ble by their defining equations, and since 2026-12-02 div, mod and shiftRight (ADR-025) and gcd, land, lor and xor (ADR-027), so all 14 can be validated; an operation that is not validated accelerates only in mode `assume`, and is reported as `ext:Nat.<op>`. Literal steps charge fuel by the size of their numbers (ADR-026, R-RES-3). Size guards. CLI `--nat-extension validated|assume|off`.
5. **String literal extension.** (Done, M2-LIT.) The v4.36.0 representation: `String.ofList` of `Char.ofNat` over the code points; STR-SHAPE.
6. **Dependent term generator** for property tests: Pi types, universe-polymorphic constants.
7. **Defeq and infer caches** (defeq cache done; no infer cache), only if profiling shows they are needed, each with a cache-transparency property test (ADR-007).
8. **Generated traceability.** `TRACEABILITY.md` generated from the rule registry; a CI check that it is current.

Exit criteria:

- New unit tests for each rule, accept and reject, with spec tags.
- A property test: cached and uncached verdicts agree on 10^4 generated cases.
- A property test: a literal and its unary expansion are convertible for random n < 1000. (Done: `literal-nat-conversion-property`.)
- An adversarial test: a forged `Nat.add` (wrong type or body) disables the extension, and literal terms give UNKNOWN, not ACCEPTED. (Done: `r-lit-1-fake-nat-add-is-not-trusted`, `r-lit-6-natop-needs-exact-type`. The forged operation unfolds, so a false claim is REJECTED.)

Risks:

- Proof irrelevance under binders interacting with eta. Mitigation: metamorphic tests.
- The Nat extension's trust surface. Mitigation: validate the shape. Never trust by name alone.

## M3 Inductive machinery

Status, per stage (design: `doc/design/inductive.md`; arena numbers: `doc/research/arena-corpus.md`):

| Stage | Content | Status |
|---|---|---|
| 1 | Checks I-FRESH … I-RESULT, I-ELIM, I-K, I-REC (mutual and reflexive), I-EXPORT; export reader M-6; surface syntax | Done 2026-12-01 |
| 2 | R-IOTA, R-IOTA-K, Q-3 revisit (theorems unfold) | Done 2026-12-01 |
| 3 | T-PROJ, R-PROJ, C-PROJ, structure eta (C-ETA-STRUCT, R-IOTA-ETA), unit eta (C-UNIT) | Done 2026-12-01 |
| 4 | Quotients (Q-INIT, R-QUOT) | Done 2026-12-01 |
| 5 | Nested inductives (I-NESTED): translation to a mutual block, check, translation back; `I_1.rec_k`; R-IOTA with the constructor's parameter count | Done 2026-12-01 |

Deliverables:

1. Checks on inductive blocks: telescopes, parameters, result levels, constructor field universe bounds, constructor results.
2. Strict positivity, as a registered rule.
3. Nested inductives through the auxiliary mutual translation.
4. Elimination level computation (large vs Prop-only); K computed.
5. **Recursor generation** (type and rules), compared with the export. A mismatch is REJECTED. Exported data is never installed.
6. Iota, K-iota (with the index check), structure eta, unit-like eta, projections (including the Prop restrictions).
7. Quotients: shape checks after `Eq`, and the Quot.lift/Quot.ind reduction.

Exit criteria:

- Unit tests for `Nat`, `List`, `Eq`, `And`, `Or`, `Exists`, `Acc`, a nested inductive (rose tree) and a mutual pair.
- Hand-made reject tests that mirror arena bugs: orphan ctor and rec, forged `all`, `k` lie, wrong rule, missing ih, wrong nfields, large elimination from Prop.

Risks:

- Nested inductives have no published soundness proof (Lean4Lean). Mitigation: a written argument (SPECIFICATION.md §7.7.1, [ASSUMPTION], SOUNDNESS.md R-META), checks after the translation back (R-NEST-1, R-NEST-2), and syntactic comparison with Lean's recursors (fixture `lean-nested.ndjson`).
- Recursor generation is the largest TCB addition. Mitigation: template notation (ARCHITECTURE §5.3).

## M4 Interoperability

Deliverables:

1. **NDJSON reader for format 3.1.0.** DONE 2026-12-01. It uses an in-house JSON parser, hash-table index tables, version checks, and REJECTED [malformed] for duplicate or undefined indices. Opaque, quot and inductive records give UNKNOWN [unsupported] until M2/M3; the reader keeps their validated data. The arena run line is `lean4lisp check --format ndjson -`. Tests: `test/test-json.lisp`, `test/test-export.lisp`.
2. **Toolchain.** Install Lean `v4.36.0` (matches arena tests), with `leanexport` and `leanchecker`.
3. **Arena runner script.** It runs the downloaded `lean-arena-tests.tar.gz` (140 good, 98 bad) and compares against the expected outcomes.
4. **Differential testing** against `leanchecker --from-export`, nanoda and lean4lean on the arena corpus and on our own exports.
5. **Arena checker YAML** (`checkers/lean4lisp.yaml`). Common Lisp is **not** in the arena `language` enum, so this needs an upstream PR: schema enum, `LANGUAGES` in `lka.py`, and a logo.
6. A default axiom policy for arena runs (`propext`, `Classical.choice`, `Quot.sound`), and how to treat `sorryAx` and `_native` axioms.

Order of arena test categories (incremental):

1. `other/` synthetic single checks: indices, levels, `loose-bvar-value`, `const-level-arity`.
2. `tutorial/`, in file order (`good_def`, `bad_def`, `bad_decl`).
3. `init-prelude`.
4. `bugs/` and the reject tests listed in `doc/research/export-and-arena.md`.
5. `corner-cases/`, outcome `either`, for information only.
6. `perf/`.
7. `init`, then `std`, then larger corpora (cslib, cedar, …), then `mathlib`.

Exit criteria:

- Zero wrong accepts on the arena corpus. This is the hard gate.
- The tutorial and `init-prelude` are fully accepted.
- Every arena reject test is rejected or UNKNOWN.
- Every disagreement with `leanchecker` has a written explanation in `doc/divergences.md`.

Risks:

- Format drift (3.0.0 vs 3.1.0 key names). Mitigation: strict version checks.
- D-1 (the complete level procedure) may accept a level test that Lean rejects. Mitigation: check `level-imax-*` tests early.

## M5 Hardening

Deliverables:

1. **Mutation testing.** M1 already has a curated harness (`scripts/mutants.py`, `make mutants`): 23 hand-written mutants, each removing or weakening one rule, all killed. M5 extends it to systematic mutation (every comparison, premise and branch) and keeps a mutation score per kernel file. Surviving mutants either produce new tests or are justified as equivalent.
2. **An adversarial corpus.** Every soundness defect found becomes a permanent regression test in `test/regressions/`.
3. **Profiling** on `init`, `std` and `mathlib`, then [PERF] work (hash-consing, caches) under transparency tests.
4. **Large-scale verification of Mathlib.**
5. **An external soundness audit** of the TCB, with a checklist derived from SPECIFICATION.md.

Exit criteria:

- The mutation score is above a stated threshold for kernel files.
- Mathlib is checked within the arena timeout.
- No open soundness defects.

Risks:

- Performance work that grows the TCB. Mitigation: every optimisation needs an equivalence argument and a test.

## Performance stage for real modules (2026-12-01)

Done (ARCHITECTURE.md ADR-017 to ADR-022; SOUNDNESS.md R-CACHE-2, R-CACHE-3):

- A C-CONST branch in lazy delta (a loop on two occurrences of one constant with equivalent levels; the cause of the `Init.Data.Nat.Gcd` declines).
- Iterative `whnf-core` and lazy delta; hints order unfolding; the same-head shortcut only for regular definitions. (No literal folding of open terms was tried and rejected, ADR-022.)
- Inference cache, reduction cache, two-level conversion cache, structural hash, lazy memo tables, one constant scan.
- Resource limits: depth from the stack size, a per-declaration heap budget, no dynamic binding per level; GC nursery tuning; incremental verdict output.

Next:

1. The remaining `Init` declines in mode `validated` came from `Nat.div`, `Nat.mod` and the bitwise operations, which NATOP-VALID did not validate, on 2^8 … 2^64. `div`, `mod` and `shiftRight` recurse on a fuel (not by well-founded recursion, as this item said before): since ADR-025 the CL kernel validates them (NATOP-DIV, NATOP-MOD, NATOP-SHR). The KC port is done (2026-12-02, `kernel/literal.kc`); the two kernels agree on them. Literal steps in the CL kernel charge fuel by number size (ADR-026), so `perf/gf3-matrix-product` is UNKNOWN [resource] instead of a crash in the collector; KC fuel still charges one unit per bignum primitive. Re-measured 2026-12-03 with all 14 operations validated: full `Init` finishes in mode `validated` in 208 s with 58,526 ACCEPTED, 0 REJECTED and 21 UNKNOWN (5 resource declines in `Init.Data.Range.Polymorphic.SInt`, 16 dependencies), the same accepted count as mode `assume` (doc/research/arena-corpus.md). Since ADR-028 (2026-12-03) full `Init` is ACCEPTED in both modes: 58,547 declarations, 0 UNKNOWN, 131 s. `gcd`, `land`, `lor` and `xor` use `WellFounded.Nat.fix` (`Nat.rec` on a fuel); since ADR-027 both kernels validate them (NATOP-GCD, NATOP-BW; KC port 2026-12-02), and `--certify` agrees on inputs that compute with them.
2. The arena perf tests that still decline (see arena-corpus.md) need a structural cache key (hash-consing; ADR-010) so that equal subterms built at different places share their reducts.
3. Std, then a Mathlib module: done 2026-12-04 (WP-STD, doc/research/arena-corpus.md): Std 96,411 ACCEPTED, 0 REJECTED, 216 UNKNOWN (2 fuel roots in BVDecide); `Mathlib.Data.Real.Basic` 190,655 ACCEPTED, 0 REJECTED, 13 UNKNOWN (1 fuel root). Fixes: ADR-032 (K before whnf), ADR-033 (T-PROJ on recursive structures, accepted 2026-12-05). Full Mathlib (721,845 declarations, 40 GB heap, 2 h cap): 248,737 ACCEPTED, 0 REJECTED, 15,529 UNKNOWN (215 fuel roots) on the first 37 %. WP-FUEL (2026-12-05, ADR-034): default fuel 10^8 (KC 10^10); Std and both Mathlib modules now fully ACCEPTED on CL; `make exe EXE_HEAP=…` builds a big-heap binary. KC on Std keeps 3 OutOfFuel roots at 10^10 (KC step cost). Full Mathlib with the new fuel: see doc/CHECKPOINT.md (WP-FUEL). WP-KC-STEP (ADR-035): KC steps 8 to 9 times faster on those roots, same fuel; Std `--engine kc` finishes in 1 h 52 min with the 3 roots UNKNOWN; the roots need ADR-036. WP-KC-CTX (ADR-036, accepted 2026-12-05, `kernel/*.kc`): KC judgment memo keys cut to the free variables of the term and substitution that skips closed subterms; Std `--engine kc` ACCEPTED, all 96,627 declarations (20 min), full `Init` 13 min 40 s; full `Init --certify` still does not finish in 3 h (reference re-check). Next: the speed of fuel roots (each costs up to 10 times more), `--certify` on large modules. WP-LEVELS (ADR-037, accepted 2026-12-07): the 9 Mathlib roots "level comparison needs 18 to 24 case splits" (`CategoryTheory` `imax … 0` chains) are ACCEPTED on both engines; the level procedure splits only on the zero-relevant parameters of `imax` right arguments (SPEC §3.3).

## Next three tasks

1. **Proof irrelevance (M2.1).** Done 2026-12-01 (C-PROOF-IRREL, D-OPAQUE; Q-3 resolved for M2).
2. **NDJSON 3.1.0 reader (M4.1).** Done 2026-12-01. Next: the arena runner (M4.3) with Lean v4.36.0.
3. **Dependent term generator (M2.6)**, to extend the generative soundness tests beyond the simply typed fragment.
