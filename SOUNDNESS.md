# Lean4Lisp Soundness

Status: Milestone 3 (CL prototype), Milestone 2, the export reader of Milestone 4, and the KC port of the M1+M2+M3 kernel, of M2-LIT, of I-NESTED and of the export reader (ADR-024), with `--certify`, 2026-12-01.

This document states what an ACCEPTED verdict means, what you must trust to rely on it, and the known risks. The primary objective of the project is to minimise this trust.

Each claim has one of three evidence levels:

| Level | Meaning |
|---|---|
| **Proved** | A formal proof exists. In Milestone 1, nothing is formally proved. |
| **Inspected** | Established by reading the code against SPECIFICATION.md. |
| **Tested** | Supported by tests. Tests are evidence, not proof. |

---

## §1 What ACCEPTED means

**Claim.** The checker reports ACCEPTED for declaration d in input file F. Then d is derivable as `E ⊢ d ok` under the rules of SPECIFICATION.md §3–§7. Here E is the environment built from the declarations of F that came before d and were accepted.

**Assumptions under which the claim holds:**

1. **Axioms.** ACCEPTED is relative to the axioms that the checker reports for d. It does not mean that those axioms are consistent or true. Use an axiom policy (SPECIFICATION.md §9.5) to restrict them.
2. **The rules.** The rules of SPECIFICATION.md must be sound for Lean's type theory. Part of the metatheory is open. Lean4Lean [L4L §2.4] proves weakening, substitution and isType. Unique typing and Π-inversion (definitional inversion) are **conjectures**: the stratification proof in Carneiro's thesis has an error. Nested inductives and structure eta are outside the published soundness proof.
3. **The platform.** The SBCL compiler and runtime, the operating system and the hardware must execute the code correctly.
4. **The TCB code.** The TCB code (§2) must implement the rules. This is established by inspection, supported by tests.

**What ACCEPTED does not mean:**

- It does not mean the declaration matches its informal statement (Pollack consistency). Name shadowing and Unicode lookalikes are outside the kernel's scope.
- It does not mean that the reference Lean kernel accepts the declaration. See D-1 and Q-2.

---

## §2 Trusted computing base

### §2.1 Trusted Lisp code

`make tcb-size` reports the line counts of these files.

| File | Role |
|---|---|
| `src/kernel/package.lisp` | Package definition. Shadows `open`, `sort` and `pi`. |
| `src/kernel/conditions.lisp` | Failure vocabulary. The kernel signals; it never returns failure as a value. |
| `src/kernel/name.lisp` | Interned hierarchical names. Equality is `EQ` (invariant N-1). |
| `src/kernel/level.lisp` | Level syntax, semantics and the decision procedure (SPECIFICATION.md §3). |
| `src/kernel/expr.lisp` | Expressions, loose-bvar cache, substitution, abstraction, level instantiation. |
| `src/kernel/env.lisp` | Environment of checked constants (ENV-1, ENV-2). |
| `src/kernel/rules.lisp` | The `DEFRULE` macro and the rule registry. Expands to destructuring plus `LET*`. |
| `src/kernel/reduce.lisp` | whnf-core and whnf. Fuel and depth limits. |
| `src/kernel/defeq.lisp` | Definitional equality (SPECIFICATION.md §6). |
| `src/kernel/literal.lisp` | Nat and String literals: shape checks, expansion (C-NATLIT, C-STRLIT), R-NATOP with size guards, NATOP-VALID, extension IDs (SPECIFICATION.md §4.8, §5.3, §7.3, §9.5). |
| `src/kernel/infer.lisp` | Type inference rules (SPECIFICATION.md §4). |
| `src/kernel/decl.lisp` | Declaration checks and axiom tracking (SPECIFICATION.md §7). |
| `src/kernel/inductive.lisp` | Inductive declarations: checks, recursor generation, comparison with the export claims (SPECIFICATION.md §7.7). |
| `src/kernel/nested.lisp` | Nested inductive types: translation to a mutual block and back (SPECIFICATION.md §7.7.1). Its correctness is an [ASSUMPTION] (R-META). |
| `src/kernel/quot.lisp` | Quotient constants: fixed types and the Q-INIT check (SPECIFICATION.md §7.6). |
| `src/kernel/input.lisp` | The kinds of input item, and `add-input`, the one entry point that verdict.lisp calls. |
| `src/shell/verdict.lisp` | Maps kernel outcomes to verdicts (V-1 to V-5). |
| `src/shell/json.lisp` | Strict JSON parser (RFC 8259) for export files. Trusted for "what was checked" (R-READ-1). |
| `src/shell/export.lisp` | Reader for export format 3.1.0 (SPECIFICATION.md §8). Trusted for "what was checked" (R-READ-1). |

These two reader files are in the TCB of the CL path (`--engine cl`, and `--reader cl`, the default, of the KC engines). They are not in the trust chain of a CERTIFIED verdict: there, `kernel/export.kc` reads the file (§2.4, ARCHITECTURE.md ADR-024), and the CL reader is the differential oracle.

The two reader files are in the TCB for a different reason than the kernel. A reader bug cannot make the kernel accept an ill-typed term. But it can make the kernel check a term that is not the term in the file, for example by a wrong index lookup, a wrong de Bruijn index, a wrong name or a wrong natural number. Then ACCEPTED is a true statement about the wrong declaration. The user trusts the export file to mean what Lean means, so the reader must be faithful.

### §2.2 Untrusted code

Errors in these files cannot make the checker accept an ill-typed declaration:

- `src/shell/surface.lisp` is the test syntax reader. It is not used for export files. A bug can make a test check the wrong term (R-SURF-1). It cannot make the kernel accept an ill-typed term, because the kernel checks whatever term it receives.
- `src/shell/cli.lisp` parses arguments and prints results. One part is trust-relevant: the process exit code. `check-file` calls `aggregate-status` and `status-exit-code` from verdict.lisp. Exit code 0 is reachable only when `aggregate-status` returns `:accepted`. An argument error returns 4, and any condition in `main` returns 3. Inspect `check-file` and `main` (about 40 lines) to confirm this. For an export file, `check-file` reads the bytes once (`%read-octets`, or `kc-read-octets` of the reference interpreter for a path), and the engine reader and the reference reader of `--certify` get the same bytes; so this byte input is in the certified trust chain (§2.4, item 7).
- `call-with-large-stack` in cli.lisp sets an SBCL runtime variable. If it fails, the depth limit still applies (R-RES-1).
- `test/` is the feedback loop and is not trusted. The generator is a test oracle (R-GEN-1).

### §2.3 Third-party components

| Component | Trust |
|---|---|
| SBCL 2.6.x compiler and runtime | Trusted. Includes bignum arithmetic, which R-NATOP uses: the 14 one-line Lisp functions of `*natops*` in `literal.lisp` (`+`, truncated `-`, `*`, `floor` with `x/0 = 0`, `mod` with `x%0 = x`, `gcd`, `=`, `<=`, `logand`, `logior`, `logxor`, `ash`, `expt`) must compute the mathematical functions of Lean's equations. |
| ASDF | Build only. It loads files in the declared order. Its `:around-compile` hook enforces the safety floor (R-CL-1). |
| Operating system and hardware | Trusted. |

There is no third-party Lisp library. Nix (if used) and CI pin the build environment but are not trusted for logic.

### §2.4 The certified path (KC)

`lean4lisp check --certify` (ARCHITECTURE.md ADR-015, doc/design/calculus.md §8–§9) gives a second, independent basis for an ACCEPTED verdict. After the chosen engine, every declaration is checked again by the KC kernel (`kernel/*.kc`) on the KC reference interpreter. The output says CERTIFIED only if both runs give the same number of verdicts and, at each position, the same name, status, category, axiom set and extension set. Any difference prints each declaration and exits with code 3. For an export file, the reference run does not use the items of the engine run: it reads the file again with `kernel/export.kc` (ARCHITECTURE.md ADR-024).

Certification also compares the axioms and the extension IDs of each declaration, as sets. So the lists that the output prints under CERTIFIED are those of the reference run too, whichever reader the engine run used.

For a CERTIFIED result, you trust these items. You do **not** trust the CL kernel in `src/kernel/`, the KC compiler `kc/compile.lisp`, or SBCL's optimiser for the meaning of ACCEPTED:

| # | Item | Size (`make tcb-size`) |
|---|---|---|
| 1 | The rules (SPECIFICATION.md §3–§7) | — |
| 2 | The KC kernel `kernel/*.kc`, with its encoding `kernel/encoding.md` and the contracts in each file (CORRECTNESS.md). It includes the export reader `kernel/export.kc` (SPECIFICATION.md §8.7, RD-1 … RD-13, M-1 … M-7) | 15 files, about 3 050 code lines (inductive.kc about 670, export.kc about 460, nested.kc about 400, literal.kc about 330) |
| 3 | The KC semantics (calculus.md §1–§4, §10) | about 3 pages |
| 4 | One reference interpreter: `kc/ref/interp.lisp` (the one that `--certify` runs), including its sharing strategies (ADR-016, part (g)) and its JSON step (calculus.md §10 C-14, part (i), assumption A-JSON), which also reads the bytes of the file (`kc-read-octets`) | about 430 code lines, of which 88 are the JSON step (interp.py: about 450, of which about 50) |
| 5 | Its host: SBCL's integers, recursion and memory, the operating system, the hardware | — |
| 6 | The driver `src/shell/kc-driver.lisp`: it runs the KC reader (read-header, read-lines on chunks of lines, read-items) and then `check-declaration` once per item, gives each run the values of the earlier runs unchanged, passes the trust mode and runs the check again on `(NeedExtension)` (ADR-023, ADR-024). It decodes names and assumption lists for the verdict layer; the decoded names decide V-5 (R-DRIVER-1) | about 250 code lines |
| 7 | The verdict mapping `src/shell/verdict.lisp` (calculus.md §5 table, V-1, the certification report), the exit code path of `cli.lisp`, and its byte input from standard input (`%read-octets`) | about 250 code lines, plus about 50 in cli.lisp |

Since ADR-024 the Common Lisp reader (`json.lisp`, `export.lisp`) and the translation `kc-bridge.lisp` are not in this list. For a CERTIFIED verdict on an export file, the reference run reads the file again with the JSON step and `kernel/export.kc` on the reference interpreter; the engine run may use the CL reader (`--reader cl`, the default), and the certification compares the two runs verdict by verdict, including the number of verdicts and their names. So a CL reader bug can only make certification fail, or change the axiom and extension lists that the output prints (see above). The remaining risks of the input are R-JSON-1 (the JSON step), R-READ-2 (export.kc) and R-DRIVER-1 (the driver). Item 7 is the same code as in §2.1. The sexp surface input (`surface.lisp`) is a test syntax; its certification still goes through `kc-bridge.lisp`.

`make tcb-size` on 2026-12-01 (certified path, interp.lisp): 3 978 code lines; before ADR-024: 3 867, of which 935 were Common Lisp (723 of input code: json.lisp, export.lisp, kc-bridge.lisp; verdict.lisp 212). Now 496 are Common Lisp (kc-driver.lisp 245, verdict.lisp 251).

The executable `build/lean4lisp` contains the KC kernel as it was read and checked when the image was built (`scripts/build-exe.lisp`), not the `kernel/*.kc` files on disk at run time. To certify against the reviewed source, rebuild the executable from it (`make exe`).

The reference interpreter in `--certify` runs inside the same SBCL process as the CL kernel. The two kernels share no code: the KC kernel uses only the interpreter's values, which are vectors and integers.

---

## §3 Structure of the soundness argument

### §3.1 Rule correspondence

Each typing rule is one `DEFRULE` form. The form carries:

- the rule in judgment notation,
- a `SPEC §` reference,
- the premises in execution order,
- the conclusion.

Each reduction, conversion and declaration rule has a `DEFRULE-DOC` entry. These are the auditor's checks:

1. For each rule in the registry (`make rules`), the code matches the judgment. **Inspected.**
2. Every registered rule has a SPEC reference, and the tag exists in SPECIFICATION.md. **Tested:** `tcb-every-rule-has-spec-reference`, `tcb-spec-references-exist`.
3. `DEFRULE` expands to plain code with no hidden control flow. **Tested:** `tcb-rule-expansion-is-plain`.
4. No inference path skips a premise. There is no infer-only mode. **Inspected.**

### §3.2 Invariants

| ID | Invariant | Evidence |
|---|---|---|
| E-1 | Each expression node caches LBR = 1 + its largest loose bound index (0 if closed), as an exact integer. HAS-FVAR is true iff some fvar occurs. | Inspected. Tested: `expr-lbr-basic`, `expr-lbr-invariant`. |
| N-1 | Names are interned with key `(prefix . component)` under `EQUAL`. Two names are equal iff they are `EQ`. Case is significant. | Inspected. Tested: `name-case-sensitive`, `decl-case-sensitivity-regression`. |
| ENV-1 | E contains only `constant-info` objects. Only `check-declaration`, `check-inductive` and `check-quot` build them, after a full check. `%env-add` adds to E only from `add-declaration`, `add-inductive` and `add-quot`. `check-inductive` also adds staged constants to a temporary extension of E, which it discards; an extension sees its parent, so it cannot hide or replace a constant of E. | Inspected. Tested: `inductive-staging-leaves-env-unchanged`; mutant `env-lookup-ignores-parent`. |
| ENV-2 | E is monotone: constants are added, never removed or replaced. No rule depends on the absence of a constant, except D-FRESH. | Inspected. Tested: `decl-environment-monotone`. |
| V-1 | ACCEPTED is constructed at exactly one site: the normal return of `add-input` followed by a passed axiom policy. | Inspected. Tested: `verdict-accepted-single-construction-site`. |
| V-2 | Every `serious-condition` maps to REJECTED or UNKNOWN. | Inspected. Tested: `verdict-internal-error-is-unknown`, `verdict-storage-condition-taints-image`. |
| V-3 | After a `storage-condition`, every later declaration in the run is UNKNOWN. | Tested: `verdict-storage-condition-taints-image`. |
| V-4 | A declaration that uses a constant that was not accepted is not accepted. The names of a pending item from the export reader count as not accepted. | Tested: `verdict-dependency`, `export-unsupported-declarations`, `export-unsafe-and-partial-are-unknown`. |
| V-5 | A name used by an earlier item of the input that did not enter the environment (failed, pending, unsupported) cannot be declared again: REJECTED. | Tested: `verdict-name-reuse-after-failure`; mutant `verdict-allow-name-reuse`. |
| V-6 | A declaration that uses an unsafe or partial constant directly is REJECTED (SPEC §7.8), as in the reference kernel. It is never ACCEPTED in any case (V-4). | Tested: `export-unsafe-and-partial-are-unknown`; mutant `verdict-unsafe-dependency-not-rejected`. |

### §3.3 Conversion soundness obligation

Each branch of `defeq-p`, `lazy-delta-p` and `structural-p` that returns T must correspond to one rule of SPECIFICATION.md §6.1, applied to subresults that are T. **Inspected.**

- C-ETA also requires that the non-λ side has a Π type. The code checks this with `infer-type`, then compares the domains by binder congruence.
- C-PROOF-IRREL derives both typing premises with `infer-type` (full check). It tests "is a proposition" by level equivalence (R-PI-1).
- The conversion cache returns only results that `defeq-p` computed earlier in the same declaration (R-CACHE-1).
- The reduction cache returns only reducts that `whnf-core` or `whnf` computed earlier in the same declaration (R-CACHE-3). `expr-equal` uses the structural hash only to answer NIL (E-2).
- The inference cache returns only types that `infer-type` computed, with all premises checked, earlier in the same declaration and under the same Δ (R-CACHE-2).
- Lazy delta and `whnf-core` are loops (ARCHITECTURE.md ADR-017). Each iteration of lazy delta replaces a side by a reduct, so each T result is C-RED applied to a rule on the current pair.
- Record for §6 rule 3: in M2, `decl-theorems-do-not-unfold` changed from "rejects" to "accepts through proof irrelevance". A white-box check was added that theorems still do not unfold (SPEC Q-3).
- C-PROJ, C-ETA-STRUCT and C-UNIT (M3 stage 3) are the last branches of `structural-p`. C-ETA-STRUCT and C-UNIT derive the typing premises with `infer-type` (full check, R-PI-1). C-ETA-STRUCT compares the projections of s with the fields of t only after `type(s) ≡ type(t)`. A comparison of two different fvars or constants now falls through to C-ETA-STRUCT and C-UNIT instead of returning NIL at once; this can only add T results that these two rules justify.
- Record for M3 stage 2: theorems now unfold (SPEC Q-3 resolved). `decl-theorems-do-not-unfold` is replaced by `decl-theorems-unfold`, and the mutant `theorem-unfolds` by `theorem-does-not-unfold`. Iota (R-IOTA, R-IOTA-K) is in `whnf-core`; conversion reaches it through C-RED.
- Unfolding order and the same-head shortcut affect only which derivation is found, not its validity.

### §3.4 Evidence summary

| Claim | Proved | Inspected | Tested |
|---|---|---|---|
| Level procedure decides §3.2 | proof sketch in SPEC §3.3 (not mechanised) | yes | oracle agreement |
| Substitution is capture-avoiding | — | yes | `expr-instantiate-capture-avoidance`, round-trip property |
| Inference rules match §4 | — | yes | unit tests, generated well-typed and ill-typed terms |
| Subject reduction (beta, zeta, delta) | [L4L] for the paper's judgment | — | `prop-type-preservation-under-whnf` |
| Conversion branches match §6 | — | yes | symmetry property, unit tests |
| Verdict contract | — | yes | §3.2 tests |
| The tests detect removal or weakening of each kernel rule | — | — | `make mutants`: curated mutants (`scripts/mutants.py`), all killed; the count is printed by the script |
| The export reader is faithful (R-READ-1) | — | yes | unit tests on every record kind, arena static files, JSON round-trip property |
| The KC export reader is faithful (R-READ-2, O-READ-1) | — | yes | differential tests against the CL reader (fixtures, mutated exports), a negative case per RD rule, mutants `kc-read-*` |
| The JSON step gives the line values of C-14 (R-JSON-1, A-JSON) | — | yes | two implementations compared on byte-level cases and with the CL JSON parser, mutants `kc-json-*` |

---

## §4 Package rules enforced by tests

These rules apply to `src/kernel/*`, `src/shell/verdict.lisp`, `src/shell/json.lisp` and `src/shell/export.lisp`, and to the KC driver and translation `src/shell/kc-driver.lisp` and `src/shell/kc-bridge.lisp` (§2.4). The reader files may use `HANDLER-CASE`: they convert every error while reading into MALFORMED-INPUT, which gives REJECTED, never ACCEPTED.

| Rule | Reason | Enforcement |
|---|---|---|
| No `(safety 0)` | R-CL-1 | `tcb-no-safety-0`. ASDF `:around-compile` sets `sb-ext:restrict-compiler-policy 'safety 1`. |
| No `EQUALP` | R-CL-2 | `tcb-no-equalp` |
| No `IGNORE-ERRORS` | A suppressed error could become a success. | `tcb-no-ignore-errors` |
| No `HANDLER-CASE` or `HANDLER-BIND` in the kernel | The kernel signals. Only verdict.lisp interprets. | `tcb-kernel-has-no-handlers` |

The tests scan source text with comments removed. A rule broken through macro indirection is not detected. Inspection remains necessary.

---

## §5 Risk register

| ID | Risk | Status | Mitigation | Regression test |
|---|---|---|---|---|
| R-CL-1 | Under `(safety 0)`, SBCL treats a violated type declaration as undefined behaviour. This can produce silent false acceptance. | Mitigated | Safety floor 1 through ASDF. Source scan. | `tcb-no-safety-0` |
| R-CL-2 | `EQUALP` compares strings case-insensitively. `Foo` and `foo` would collapse into one constant. | Mitigated | Names interned with `EQUAL` keys. No `EQUALP`. | `name-case-sensitive`, `decl-case-sensitivity-regression`, `tcb-no-equalp` |
| R-K-1 | Loose-bvar range overflow. Lean4Lean found that the reference kernel cached it in 20 bits; on overflow `hasLooseBVars` was false [L4L §4.1]. | Mitigated | LBR is an unbounded integer `(integer 0)`. | `expr-lbr-basic` (index 2⁴⁰), `expr-lbr-invariant` |
| R-K-2 | Level parameter count or scope. Too few or too many levels on a constant, or an undeclared parameter, leaks parameters. | Mitigated | T-CONST arity and scope checks. T-SORT scope check. D-UPARAMS. | `decl-constant-level-arity`, `typing-universe-scoping`, `decl-duplicate-universe-params` |
| R-K-3 | A free variable in input carries a type the kernel never checked. | Mitigated | D-CLOSED rejects any fvar in input (MALFORMED). The export format cannot express fvars. | `typing-malformed` |
| R-K-4 | Infer-only mode applied to unchecked input skips premises. | Mitigated | There is no infer-only mode. Inference used inside conversion (C-ETA, C-PROOF-IRREL) always does the full check (R-PI-1). | (inspection) |
| R-K-5 | K-like iota without the index check turns `h : Eq a b` into `refl a`. | Mitigated (M3) | R-IOTA-K (`%k-major` in reduce.lisp) builds `c ps` from the type of the major premise and replaces the major premise only if `type(c ps) ≡ type(m)`, indices included. K is derived (I-K), never read from the export. | `r-k-5-k-iota-checks-indices`; mutants `iota-k-no-index-check`, `ind-k-claim-not-compared`, `ind-k-ignores-fields`, `ind-k-ignores-prop` |
| R-T-1 | Non-termination of reduction (Abel–Coquand). | Mitigated | Every step uses fuel. Exhaustion gives UNKNOWN, never "not equal". | `verdict-fuel-exhaustion-is-unknown` |
| R-RES-1 | Control stack exhaustion. In SBCL it can be a fatal runtime error, not a catchable condition. | Mitigated | (1) Kernel depth limit `*max-depth*` (20000 by default; the CLI sets 1 GiB / 4096 = 262144 in the checking thread, about 7 times the measured stack use per level, ADR-021) signals RESOURCE-EXHAUSTED first. Depth and rule stacks use UNWIND-PROTECT, not the 1 MiB binding stack. (2) Checking runs in a thread with a 1 GiB control stack. (3) A `storage-condition` gives UNKNOWN and taints the image (V-3). (4) `expr-constants` is iterative. (5) The executable disables the debugger and LDB first (`sb-ext:disable-debugger` in `toplevel`), so a fatal runtime error terminates the process with a nonzero status instead of waiting on stdin. The CLI prints each declaration's verdict when it is decided (ADR-018), so ACCEPTED lines for single declarations can print before a crash. Such a line is a statement about that declaration only. The RESULT line prints last, after all declarations, and the exit code (from the status file of the supervised child, R-RES-2) is authoritative; a crash gives no RESULT ACCEPTED line and exit 3. | `verdict-deep-term-is-unknown`, `verdict-storage-condition-taints-image` |
| R-RES-2 | Heap exhaustion during garbage collection is a fatal SBCL runtime error, not a condition. The runtime exits with status 1, which the arena reads as REJECTED. Found 2026-12-01 on arena `perf/app-lam` with a 1 GiB heap. | Mitigated | The executable runs the check in a supervised child process of itself (`%supervise` in `src/shell/cli.lisp`). The child writes its exit code to a status file as its last action. If the child ends without a status, the parent prints `RESULT UNKNOWN (… ended abnormally …)` and exits 3. The exit code is authoritative: a RESULT line that the child printed before a crash does not count. The build uses an 8 GiB dynamic space (4 GiB before ADR-018); the checker process lets the nursery grow to 1 GiB. A heap guard (`*heap-limit*`, 2/5 of the heap, checked every 4096 fuel ticks after a full collection) gives UNKNOWN (resource) before most heap exhaustions (ADR-021); a fatal exhaustion is still possible between two checks and still gives exit 3. | CI step "Executable exit codes" (`L4L_SIMULATE_CRASH=1` gives exit 3 for an accepting and a rejecting input) |
| R-EXIT-1 | Exit status from a path other than the aggregate verdict. Found 2026-12-01: the saved image let the SBCL runtime parse `--help`/`--version` and exit 0, which the arena reads as ACCEPTED. | Mitigated | Image saved with `:save-runtime-options t` (runtime ignores argv); `toplevel` disables the debugger, maps any condition outside `main` to exit 3, and exits 3 for a non-integer code. | CI step "Executable exit codes" (`--help`, `--version`, missing file give exit 4) |
| R-LIT-1 | Nat operations trusted by name. The reference kernel computes `Nat.add` and 13 other operations on literals without a check that the environment's definitions compute them [L4L fn. 13; BOOK *Open issues*]. Our probes show that it does so even for a fake definition (doc/research/literals-v4.36.md §2). | Mitigated (M2-LIT) | Never trust a name. In mode `validated` (default) only an operation that passed NATOP-VALID accelerates: its defining equations hold by the core rules, with every acceleration off, in a new context; the soundness argument is an induction on the literal (SPEC §5.3). The flag is kernel data. In mode `assume` an operation that is not validated accelerates, and every use is reported as `ext:Nat.<op>`, inherited transitively and subject to the extension policy (SPEC §9.5). `div`, `mod`, `gcd`, `land`, `lor`, `xor` and `shiftRight` are not validated (fuel or well-founded recursion). | `r-lit-1-fake-nat-add-is-not-trusted`, `literal-natop-validated-acceleration`, `literal-natop-assume-reports-extension`, `literal-extensions-are-transitive`, `literal-extension-policy`; mutants `natop-skip-validation`, `natop-trust-by-name`, `natop-validation-ignores-dependencies`, `natop-assumed-use-not-recorded`, `extensions-not-transitive`, `extension-policy-ignored` |
| R-LIT-2 | A literal of a type that is not ℕ. A user `Nat` (or `String`) with no constructors would get the inhabitant `natLit 0`, and then `False`. | Mitigated (M2-LIT) | T-NATLIT and T-STRLIT need NAT-SHAPE and STR-SHAPE (SPEC §4.8): exact constructor names, order and types, a block of one type, no parameters or indices. C-NATLIT, R-NATOP and iota on literals check the shape again before they use it. | `r-lit-2-literal-typing-needs-shape`, `literal-string-typing-and-expansion`; mutants `natlit-no-shape-check`, `strlit-no-shape-check` |
| R-LIT-3 | A literal hides the constants of its expansion. If `String.ofList` is an axiom, `"x"` uses the axiom, but the axiom does not occur in the term. | Mitigated (M2-LIT) | `expr-dependencies` adds the constants of the expansion for axiom tracking, extension tracking and the dependency check V-4. | `r-lit-3-expansion-axioms-are-tracked`; mutant `literal-constants-not-tracked` |
| R-LIT-4 | Acceleration of an operation that the reference kernel does not accelerate. `Nat.log2` computed natively accepts arena `bugs/nat-log2-not-native-bad` (a proof of `False`). | Mitigated (M2-LIT) | `*natops*` holds exactly the 14 operations that the official v4.36.0 checker computes by name (probe results, doc/research/literals-v4.36.md). R-NATOP also needs the exact type `Nat → Nat → Nat` (or `→ Bool`), so the reduct has the type of the redex. | `r-lit-4-log2-is-not-accelerated`, `r-lit-6-natop-needs-exact-type`; mutant `natop-skip-type-check` |
| R-LIT-5 | Big-number computation that does not stop in practice (`Nat.pow 2 (2^30)`, `Nat.shiftLeft 1 (2^64)`) or exhausts the heap. | Mitigated (M2-LIT) | Size guard on bit lengths before the computation (B = 2²² bits, SPEC §5.3). A failed guard is UNSUPPORTED (UNKNOWN). `0 <<< n` and `a >>> n` with `n ≥ len(a)` give 0 without a shift. | `r-lit-5-natop-size-guard`; mutant `natop-skip-guard` |
| R-IND-1 | Exported recursors, rules and flags can be forged (arena `rec-k-lie`, `nested-rec-hijack`, …). | Mitigated (non-nested, M3) | The kernel derives every datum and generates the recursors itself (SPEC §7.7). Every claim of the export record is compared with the derived value (I-EXPORT). A claimed type or rhs that is not syntactically equal to the generated one must type-check before the conversion check, so proof irrelevance cannot equate an ill-typed claim. Only generated objects enter E. Generated recursors are self-checked (INVARIANT on failure). Nested blocks: the same comparison on the translated-back recursors, including `I_1.rec_k`, `numNested` and `all` (SPEC §7.7.1). | `r-ind-1-forged-recursor-claims`, `r-ind-1-forged-type-and-ctor-claims`, `r-ind-1-claim-is-type-checked-before-conversion`, `inductive-export-arena-forgeries`, `inductive-export-matches-lean-syntactically`, `nested-export-forgeries`; mutants `ind-*`, `nested-*` |
| R-IND-2 | A bug in the checks or in recursor generation installs a recursor or rule that the rules of SPEC §7.7 do not justify. Iota with an ill-typed rule breaks subject reduction. | Mitigated | Each check is a registered rule with a mutant. After generation, the kernel type-checks every recursor type and checks every rule rhs against its rule type; a failure is INVARIANT (UNKNOWN). On 14 core types and a mutual, indexed, reflexive and structure fixture from Lean v4.36.0, the generated recursors are syntactically equal to Lean's. | `inductive-generated-recursors`, `inductive-export-matches-lean-syntactically`, `inductive-rejects`; mutants `ind-*` |
| R-QUOT-1 | A forged `quot` record (arena `quot-bad-type`: `Quot : False`) gives a constant with an arbitrary type, or R-QUOT fires on a constant that is not the real quotient. | Mitigated (M3) | Q-INIT (SPEC §7.6): the name must be the fixed name of the kind, the type must be syntactically equal to the fixed type, and Eq and Eq.refl must have their exact shape. R-QUOT fires only on constants of kind `:quot`, which only `check-quot` builds. | `quot-forged-records`, `quot-needs-eq`, `quot-reduction`; mutants `quot-*` |
| R-PROP-1 | Projecting a data field out of a Prop structure, or struct-eta on a Prop major premise, is unsound. | Mitigated (M3) | T-PROJ (SPEC §4.9 step 5) rejects a data projection out of a proposition and a projection after a dependent data field. C-ETA-STRUCT and R-IOTA-ETA do not apply to propositions. "Proposition" is decided conservatively: the declared result level of the structure (which does not depend on reduction), **or** inference. So a structure that is a proposition only by a conversion that the algorithm may miss (arena `proj-of-subst-prop`, `proj-of-stuck-prop`) is still treated as a proposition. Level equivalence, not syntax (`proj-of-imax-prop`). | `r-prop-1-projections-out-of-propositions`, `r-prop-1-no-structure-eta-for-propositions`; mutants `proj-no-prop-field-check`, `proj-no-dependent-data-check`, `eta-struct-for-propositions`, `iota-eta-for-propositions` |
| R-NEST-1 | The translation of a nested block (SPEC §7.7.1) can remove a parameter argument of a nested occurrence: when J does not use its parameter, `J (bad term)` becomes `aux` and the checks of the translated block never see the bad term. The original constructor type, with the ill-typed term, would enter E (arena `nested-unused-param`). | Mitigated | Two checks. (1) After the translation back, every original constructor type is type-checked and its parameter types are compared (`%check-original-ctors`). (2) The translated-back recursors are self-checked in an environment that has the original constructor types and no auxiliary constants; each rule type applies the original constructor, so T-APP checks its type too. | `r-nest-1-ill-typed-parameter-argument`, `inductive-export-arena-forgeries` (`nested-unused-param`). The two checks are independent: each one alone rejects the tests, so a mutant that removes one of them survives; there is no mutant. |
| R-NEST-2 | A defect of the translation back (a wrong name, a wrong parameter instantiation, a leftover auxiliary constant) installs a recursor that does not fit the nested block, or iota uses the wrong field offset on a constructor of J (whose parameter count is not the recursor's). | Mitigated | INVARIANT checks: the translation back of each translated constructor body is the original body; no auxiliary name remains; self-check of the translated-back recursors. R-IOTA takes the field offset from the constructor's own parameter count. The generated recursors are syntactically equal to Lean's on the fixture `lean-nested.ndjson` (List, Array → List, List of List, mutual block, Prod, reflexive, nesting through a mutual J). Arena `nested-rec-hijack` (a declared `Tree.rec_1`) is rejected by I-FRESH. | `inductive-export-matches-lean-syntactically`, `nested-list-tree`, `nested-iota-on-auxiliary-recursor`, `nested-export-forgeries`; mutants `nested-*` |
| R-META | Unique typing and Π-inversion are conjectures. Nested inductives (SPEC §7.7.1, `nested.lisp`, `kernel/nested.kc`) and struct eta are outside the published proof. | Open | Track [L4L]. Keep these features isolated and marked. The nested translation is one file in each kernel; its correctness argument is SPEC §7.7.1, marked [ASSUMPTION]. | — |
| D-1 | The level procedure is more complete than Lean's. It is semantically sound but may accept what Lean rejects. | Accepted divergence | Proof sketch SPEC §3.3. Oracle test. Arena `level-imax-*` behaviour checked: we reject `u ≤ imax u v`. | `level-oracle-agreement`, `level-leq` |
| R-READ-1 | The CL export reader (`json.lisp`, `export.lisp`) gives the kernel a different term than the file holds: a wrong index mapping, a duplicate index that overwrites an earlier definition, a lost or merged character in a name (for example invalid UTF-8 replaced silently), a wrong natural number, or a dropped field. Then ACCEPTED refers to the wrong declaration. | Mitigated | Strict JSON parser: duplicate keys, trailing characters, lone surrogates and invalid UTF-8 are malformed. Every record is validated against an exact field list. Duplicate and undefined indices are malformed, including index 0. Digits are ASCII only, with exact bignums. Any error while reading gives REJECTED [malformed] for the whole file; nothing is checked. Unsafe, partial, opaque, quot and inductive records give UNKNOWN, and their names count as failed. Both files follow the package rules of §4. This risk applies to the CL path (`--engine cl`, `--reader cl`). For a CERTIFIED verdict on an export file the reader is `kernel/export.kc` (R-JSON-1, R-READ-2); a CL reader difference makes certification fail (§2.4). Mutants `reader-*`, `json-*`, `verdict-pending-not-failed`. | `json-rejections`, `prop-json-round-trip`, `export-duplicate-index`, `export-undefined-index`, `export-record-shapes`, `export-invalid-utf8`, `export-every-expression-kind`, `export-unsupported-declarations` |
| R-SURF-1 | A surface reader bug makes a test check a different term than intended. | Open (tests only) | Tests compare parsed terms with hand-built terms. The reader is outside the TCB. | `expr-alpha-equivalence`, `expr-instantiate` |
| R-GEN-1 | The generator's typing discipline is wrong, so a "well-typed" term is ill-typed or a "mutant" is well-typed. | Open (tests only) | The generator is small and documented (`test/gen.lisp`). A failure points to the generator or the kernel; it is investigated, not ignored. | `prop-generated-terms-are-accepted`, `prop-ill-typed-terms-are-rejected` |
| R-PI-1 | Proof irrelevance or eta infers the type of a term inside conversion. With an infer-only mode, an unchecked term could get a type that it does not have. | Mitigated | There is no infer-only mode. `infer-type` checks every premise, so the premises of C-PROOF-IRREL are derived. If the precondition is false (the inputs must be checked terms or their reducts), the result is a signalled REJECTED, never ACCEPTED. The Prop test uses level equivalence. | `typing-proof-irrelevance`, `typing-proof-irrelevance-needs-same-proposition`; mutants `proof-irrel-*` |
| R-CACHE-1 | A conversion cache with a wrong key, or a cache that stores an unfinished computation, could answer a different query. | Mitigated | One table for each declaration. `check-inductive` starts a new table each time its staging environment grows, so E is fixed during the life of each table. Key = EQ identity of both terms: nodes are immutable, unique fvar ids carry the local context, and E and Δ do not change during one declaration. A T entry is a derivation that was already found. No branch of `defeq-p` returns T because a sub-call returned NIL, so a NIL entry can only cause a rejection. Fuel and depth exhaustion unwind before the store, so exhaustion is never cached as NIL. [PERF] | `defeq-cache-key-uses-both-terms`, `defeq-cache-hit-and-exhaustion`, `prop-defeq-cache-transparency`; mutants `cache-*` |
| R-CACHE-2 | An inference cache with a wrong key returns a type that was not derived for this term in this context: an omitted local context (arena `open-term-cache-context`), other universe parameters Δ, or a smaller environment. A cache that stores a failed check would skip a premise. | Mitigated | One EQ table for each declaration (`*infer-cache*`, ADR-018), renewed by `%stage`. The input of `infer-type` has no loose bound variable, and each fvar carries its type and value under a unique id, so the context is in the key. The table carries the Δ it was made for and is ignored under another Δ. The environment only grows while a table lives (ENV-2). Only normal returns are stored; rejection and exhaustion unwind first. There is still no infer-only mode (R-K-4): each stored type was computed with all premises checked. [PERF] | `prop-infer-cache-transparency`, `infer-cache-respects-level-params`, `infer-cache-skips-failures`; mutant `infer-cache-ignores-level-params` |
| R-CACHE-3 | A reduction cache with a wrong key returns a term that is not a reduct of the query, so conversion uses a false equation. | Mitigated | One pair of EQ tables for each declaration (`*whnf-cache*`, ADR-020), renewed by `%stage`, ignored under another Δ. A stored value is the value that `whnf-core` or `whnf` returned for that same node in this declaration; a reduct depends only on the node (fvars carry type and value), on E (only grows, ENV-2) and on the Nat trust mode (fixed during a check). Exhaustion unwinds before the store. The structural hash (E-2) is used only for a NIL answer of `expr-equal`. [PERF] | `prop-whnf-cache-transparency`, `prop-expr-hash-consistent`; mutants `whnf-cache-wrong-entry`, `expr-hash-uses-binder-name` |
| R-DAG-1 | DAG memoisation in a substitution walker with a key that does not include the binder offset gives a wrong substitution. | Mitigated | Memo key = (node, offset). One table for each call. [PERF] | `expr-dag-memo-respects-offset`, `prop-dag-walkers-are-transparent`; mutants `*-memo-ignores-*` |
| R-LVL-1 | Level case splits grow as 2^n. | Mitigated | `*level-split-limit*` gives UNKNOWN. | `level-split-limit` |
| R-JSON-1 | The JSON step of the reference interpreter (calculus.md §10 C-14) gives a different value than the bytes hold: a lost, merged or replaced character, a wrong escape or surrogate pair, a wrong integer, a dropped line or member, or an invalid line read as valid. Then ACCEPTED refers to another declaration. | Mitigated (assumption A-JSON) | The step is fixed and small (at most 90 lines in each interpreter, part (i)) and knows nothing of the export format. It decodes UTF-8 strictly (by hand in interp.lisp, so no host decoder is trusted), accepts integers only, and gives `(JBad)` for any line that is not exactly one value. Duplicate keys are kept and rejected in KC. Two independent implementations (Lisp, Python) are compared on byte-level cases, and both with the CL reader on every fixture and on mutated exports. Mutants `kc-json-*`. | `kc-reader-python-json-step-agrees`, `kc-reader-utf8-edges`, `kc-reader-rd-negatives` (RD-13), `make kc-diff` (json cases) |
| R-READ-2 | `kernel/export.kc` gives the kernel a different term than the file holds (as R-READ-1, for the KC reader), or accepts a file that SPECIFICATION.md §8 calls malformed. | Mitigated | The rules are the 13 RD rules and 7 M rules of SPECIFICATION.md §8.7, each with a CONTRACT in the file (O-READ-1). The index tables are the AVL tree of `kernel/env.kc` (O-ENV-1); a defined index is never replaced (RD-9). Differential tests against the CL reader on every fixture (the same declaration value, name, names, constants and pending items, the same outcome and line number), on mutated exports (bit flips, deleted, duplicated and moved lines, deleted or renamed fields, changed indices), and a negative case for each RD rule. `--certify` compares the verdicts of the KC reader with those of the engine run. Mutants `kc-read-*`. | `kc-reader-fixtures-agree`, `kc-reader-verdicts-agree`, `kc-reader-rd-negatives`, `kc-reader-positive-edges`, `kc-reader-mutated-exports-agree`, `kc-reader-certify-fixtures` |
| R-DRIVER-1 | The driver (`src/shell/kc-driver.lisp`) gives a KC run another value than the earlier run returned: a lost or reordered chunk of lines, a wrong first line number, another environment, or a declaration that the reader did not build. Or it decodes the names of an item wrongly: a lost name of a failed or pending item lets a later redeclaration of that name be checked and accepted, against V-5. | Mitigated | The driver builds no term: it passes run results unchanged. Names come from the reader's `names` field (M-5, M-6) and are decoded by one function (`kc-decode-name`); the used constants are computed by the driver, but a missing one gives REJECTED, never ACCEPTED (a failed constant is not in the KC environment). The chunked reading is `read-export` by the left-fold contract of `read-lines`; the tests compare the KC reader items (chunked) with the CL reader, including the line number of a malformed line. A KC item has no CL structure: `kc-session-check` checks the reader's value; names are only decoded for the verdict layer. Mutants `kc-read-line-numbers-off`, `kc-read-driver-drops-last-chunk`, `certify-uses-engine-reader`, `certify-ignores-length`. | `kc-reader-fixtures-agree`, `kc-reader-certify-detects-reader-difference` |
| R-KC-8 | The hash-consing table of a reference interpreter (C-13 S-1) is emptied at 2 million entries. A value with more nodes than that is walked again after each clear, so one run with a very large argument becomes very slow (more than 6 minutes for `init-prelude` read as one value). It is not a soundness risk (S-1 is invisible), but a large file can fail to certify in time. | Mitigated (performance) | The driver reads in chunks of 20 000 lines (ADR-024): `init-prelude` (3.8 MB) reads in about 34 s on the reference interpreter, `perf/grind-ring-5` (10 MB) in about 180 s. A reader state or an environment with more than 2 million nodes can still be slow; the bound is an open issue of S-1. | — |
| R-BRIDGE-1 | The KC input translation (`src/shell/kc-bridge.lisp`) gives the KC kernel a different term than the reader built: a wrong constructor, a dropped field, a repaired hint or universe parameter. | Mitigated | One encoding rule per construct, listed in the file header and in `kernel/encoding.md`. The translation never repairs input: a bad hint becomes `(HintInvalid)`, a non-name universe parameter becomes `-1`, and the kernel rejects both as malformed. The differential tests compare the KC verdicts with the CL kernel verdicts on the whole unit corpus, generated terms and the export fixtures, and on every input of the M3 tests (`kc-kernel-m3-corpus-agrees`, including the forged claims). Inductive claims of the wrong shape become `-1`, which equals no derived datum. Since ADR-024 this file is not in the trust chain of a CERTIFIED export verdict (the reference run uses `kernel/export.kc`); it serves `--reader cl` and the sexp input. Mutants `kc-bridge-pi-as-lam`, `kc-bridge-drops-claims`. | `kc-kernel-unit-corpus-agrees`, `kc-kernel-direct-declarations-agree`, `kc-kernel-export-fixtures-agree`, `kc-kernel-m3-corpus-agrees`, `kc-kernel-quot-forgeries-agree` |
| R-KC-1 | The KC kernel and the CL kernel disagree (a bug in one of them). | Mitigated | Differential tests on every input (test/test-kc-kernel.lisp), `kc/test/kernel-bench.lisp` on the arena corpus, and `--certify` at run time. A KC abort tag maps to a verdict only through `*kc-abort-conditions*` in verdict.lisp; an unknown tag or a missing `(Ok env)` gives UNKNOWN [internal]. Mutants `kc-*`. | `kc-kernel-*`, `tcb-kc-every-function-has-contract` |
| R-KC-3 | A sharing strategy of a KC interpreter (hash-consing, the `define-memo` table, ADR-016) changes a result: a memo hit for arguments that are not equal, or EQUAL that answers true for different values. | Mitigated | The memo key is the complete argument tuple, compared with structural equality (`kc-equal`), never by identity alone; arguments with a closure are never memoised; an abort is never stored. EQUAL answers true early only for identical nodes, and false early only for different structural hashes (the hash is a function of the value). Each strategy is at most 50 lines and documented in the interpreter header (calculus.md §7, C-13). `make kc-diff` compares the three paths byte for byte, including fuel. | `make kc-diff`, `kc-kernel-*` |
| R-KC-5 | A defence-in-depth check of the KC kernel has no test that separates it: nine mutants survive because another check rejects the same inputs (`EQUIVALENT` in scripts/mutants.py): the I-MUTUAL parameter comparison and the parameter check of a block occurrence (the self-check of the generated recursor rejects instead), the I-CTOR parameter comparison (the inference of the constructor type forces it), the inference half of the T-PROJ Prop test (the declared level decides it for a structure-like type), and the Prop guard of C-ETA-STRUCT (C-PROOF-IRREL is tried first). Since the KC port of M2-LIT and I-NESTED, four more: the mode test `(NatOff)` in `nat-step` (in mode off no constant is validated, so `natop-step` never fires), and the three checks after the nested translation back: `check-original-ctors` and the self-check (each alone rejects the inputs of R-NEST-1), and `check-bodies` (the translation back is the inverse by construction). | Accepted | The checks stay in the kernel. `make mutants` still applies each one; if a later change makes one killable, the run says "move back to MUTANTS". The targeted inputs `*m3-targeted-corpus*` show the self-check cases. | `kc-kernel-m3-targeted-inputs-agree` |
| R-KC-4 | Heap exhaustion inside the SBCL garbage collector ends the process with exit code 1 ("Heap exhausted, game over"), which the arena reads as REJECTED. It is not a false ACCEPTED, but it is a wrong verdict. | Open | The executable has a 4 GiB dynamic space (`make exe`), and the KC memo and hash-consing tables are bounded (C-13). A normal `storage-condition` is UNKNOWN (V-3). | — |
| R-KC-6 | The KC kernel is pure, so it cannot record the extension IDs that a check in mode `assume` uses. A wrong recording reports fewer assumptions than the check used (a false ACCEPTED under an extension policy, or an unreported assumption). | Mitigated | The mode is `(NatAssume allowed)` (kernel/encoding.md §5, ARCHITECTURE.md ADR-023). R-NATOP uses an unvalidated operation only if its ID is in `allowed`, and every constant checked in that mode records all of `allowed`; so the report never omits a used ID, whatever the driver passes. The driver (`kc-run-with-extensions`, kc-driver.lisp) grows `allowed` from the `(NeedExtension)` aborts; determinism makes the final list exact. The differential tests compare the axioms and the extension IDs of every accepted declaration with the CL kernel, in the three modes. Mutants `kc-natop-assumed-use-not-recorded`, `kc-natop-allowed-list-ignored`, `kc-bridge-mode-ignored`. | `kc-kernel-m3-corpus-agrees` (literal inputs), `kc-kernel-export-fixtures-agree` (mode assume) |
| R-KC-7 | The KC literal rules compute with KC integers. The cost of a primitive on a big integer is not bounded by fuel (calculus.md §3), so an R-NATOP step could run for hours inside one primitive. | Mitigated | `natop-guard?` (kernel/literal.kc) checks the bounds of SPEC §5.3 before every multiplication, power and shift; the bit length comes from repeated squaring, not from a loop over the bits. Above the guard: `(Unsupported)`. Bitwise operations divide and conquer on the bits. Mutant `kc-natop-skip-guard`. | `r-lit-5-natop-size-guard` replayed on the KC engines (`kc-kernel-m3-corpus-agrees`) |
| R-KC-2 | Compiled KC code uses the host control stack, so a deep term can exhaust it (the reference interpreter is an explicit-stack machine and cannot). | Mitigated | The checker thread has a 1 GiB stack; exhaustion is a `storage-condition`, so UNKNOWN and a tainted image (V-3), never ACCEPTED. | `verdict-storage-condition-taints-image` |

---

## §6 Regression policy

1. Every discovered soundness defect gets a permanent regression test before or with its fix. A soundness defect is a false ACCEPTED, or a path where an error could become ACCEPTED.
2. The test name goes into the risk register (§5). Add a new risk ID if none fits.
3. A regression test is never deleted. If the rule it tests changes, the test is updated, and the change is recorded in the risk register.
4. Property-test failures print `L4L_SEED` and `L4L_TEST`. Turn the failing case into a fixed unit test before you change the code.
5. Completeness defects (false REJECTED) also get tests, but they do not block a release in the way soundness defects do.
