# Lean4Lisp Architecture

Lean4Lisp is an independent Lean 4 kernel. It is designed to minimise the intellectual burden of trusting a machine-verified proof.

This document records the structure of the checker and the reasons for it. Read it with these documents:

- `SPECIFICATION.md`: the rules.
- `SOUNDNESS.md`: the trusted computing base and the risks.
- `ROADMAP.md`: the delivery plan.

## 0. Priorities

1. **Soundness is a hard constraint.** A false ACCEPTED is never acceptable.
2. **Auditability is the primary optimisation goal.** Every design choice must make the trusted code smaller or easier to compare with the rules, or it must have a stated reason.
3. **Performance is secondary.** We optimise only after measurement, and only outside the logical meaning of the rules.

Tags used in this document:

| Tag | Meaning |
|---|---|
| [MATH] | A mathematical requirement of the type theory. |
| [LEAN] | A requirement for compatibility with the Lean reference kernel or the export format. |
| [ARCH] | An architectural decision. Other choices are possible. |
| [PERF] | A performance measure. It must not change any verdict. |
| [ASSUMPTION] | A statement that we do not prove. SOUNDNESS.md lists each one. |

## 1. Overview

The checker is a **small pure logical core** inside an **imperative shell**.

- The core (`src/kernel/`, package `LEAN4LISP.KERNEL`) holds the type theory: levels, expressions, substitution, reduction, conversion, inference and declaration checking. It signals conditions. It never catches them, does no I/O and keeps no global caches.
- The shell (`src/shell/`, package `LEAN4LISP`) reads input, runs the core, maps conditions to verdicts, applies the axiom policy and reports.

```
 +--------------------------------------------------------------+
 |  Shell (untrusted except verdict, json, export)              |
 |                                                              |
 |   cli.lisp ---- surface.lisp (test syntax)                   |
 |      |          json.lisp + export.lisp (format 3.1.0, TCB)  |
 |      v                                                       |
 |   verdict.lisp  (TCB: maps conditions to verdicts,           |
 |      |           axiom policy, ACCEPTED built once)          |
 +------|-------------------------------------------------------+
        | DECL (unvalidated)        ^ CONSTANT-INFO / condition
        v                           |
 +--------------------------------------------------------------+
 |  Kernel  LEAN4LISP.KERNEL  (TCB)                             |
 |                                                              |
 |   decl.lisp     D-rules: fresh name, distinct uparams,       |
 |      |          closed terms, T : Sort u, v : T              |
 |   infer.lisp    T-rules (DEFRULE)                            |
 |   defeq.lisp    C-rules (conversion)                         |
 |   reduce.lisp   R-rules (beta, zeta, delta), fuel, depth     |
 |   rules.lisp    DEFRULE macro + rule registry                |
 |   env.lisp      environment of CONSTANT-INFO (add-only)      |
 |   expr.lisp     expressions, substitution, lbr cache         |
 |   level.lisp    universe levels + decision procedure         |
 |   name.lisp     interned hierarchical names                  |
 |   conditions.lisp  failure vocabulary                        |
 +--------------------------------------------------------------+
```

### 1.1 Data flow

```
input text
   |  (shell: surface.lisp, or json.lisp + export.lisp)
   v
DECL            unvalidated input object: kind, name, uparams, type, value
   |  CHECK-DECLARATION  (kernel; signals on any failure)
   v
CONSTANT-INFO   validated object; only decl.lisp constructs it
   |  %ENV-ADD  (only through ADD-DECLARATION)
   v
ENVIRONMENT     add-only table of CONSTANT-INFO, keyed by interned NAME
   |
   v
VERDICT         ACCEPTED / REJECTED / UNKNOWN + category + axioms  (shell)
```

`DECL` and `CONSTANT-INFO` are different struct types [ARCH]. The environment's add function accepts only `CONSTANT-INFO`, so an unchecked declaration cannot enter the environment through a type confusion (invariant ENV-1). CL does not enforce module privacy. A convention and a test enforce that only `decl.lisp` calls `%make-constant-info`.

## 2. Module map

The table lists roles only. `make tcb-size` reports current code-line counts.

| File | TCB | Purpose |
|---|:---:|---|
| `src/kernel/package.lisp` | yes | Package definition. Shadows `open`, `sort`, `pi`. |
| `src/kernel/conditions.lisp` | yes | Condition classes: rejection, malformed, unsupported, resource, invariant. |
| `src/kernel/name.lisp` | yes | Interned hierarchical names; `EQ` equality. |
| `src/kernel/level.lisp` | yes | Level syntax, semantics (`level-eval`), complete `level<=` / `level-equiv`. |
| `src/kernel/expr.lisp` | yes | Expression structs, cached `lbr`/`has-fvar`, `instantiate`, `abstract1`, `lift`, level instantiation. |
| `src/kernel/env.lisp` | yes | `CONSTANT-INFO`, add-only environment. |
| `src/kernel/rules.lisp` | yes | `DEFRULE` macro, `DEFRULE-DOC`, rule registry. |
| `src/kernel/reduce.lisp` | yes | `whnf-core` (beta, zeta), `whnf` (+ delta), fuel and depth limits. |
| `src/kernel/defeq.lisp` | yes | `defeq-p`: conversion with lazy delta, eta, congruence. |
| `src/kernel/infer.lisp` | yes | Typing rules as `DEFRULE` forms; `infer-type`, `ensure-sort`, `ensure-pi`. |
| `src/kernel/decl.lisp` | yes | `DECL`, `check-declaration`, `add-declaration`, axiom tracking. |
| `src/shell/package.lisp` | no | Shell package. |
| `src/shell/surface.lisp` | no | S-expression test syntax. It resolves names to de Bruijn indices and does nothing else. |
| `src/shell/json.lisp`, `src/shell/export.lisp` | yes (CL path) | Export reader of SPEC §8; for `--certify` only the differential oracle of `kernel/export.kc` (ADR-024). |
| `src/shell/kc-bridge.lisp` | sexp input only | CL structures → KC values, for `--reader cl` and the tests (oracle). `--certify` on the sexp test syntax still uses it (SOUNDNESS.md §2.4). |
| `src/shell/kc-driver.lisp` | yes (certified path) | Runs the KC reader and the KC kernel, one run at a time; threads their values (ADR-024). |
| `kernel/*.kc` | yes (certified path) | The KC kernel, with the export reader `kernel/export.kc`. |
| `src/shell/verdict.lisp` | yes | Verification contract V-1..V-4; axiom policy; aggregation; exit codes. |
| `src/shell/cli.lisp` | no | Command line; large-stack thread. |
| `test/*.lisp` | no | Test framework, PRNG, generators, unit, property and TCB tests. |

`make tcb-size` reports the trusted code-line count (1135 code lines on 2026-12-01, comments and blank lines excluded). SBCL itself is a trusted dependency (SOUNDNESS.md).

## 3. Architectural Decision Records

### ADR-001 Common Lisp on SBCL, ASDF, no third-party dependencies, safety floor

- **Status:** Accepted.
- **Context:** The project brief requires Common Lisp and SBCL. Every dependency enters the TCB or the build path.
- **Decision:**
  - Use SBCL with ASDF.
  - Use no third-party libraries in the kernel, the shell or the tests. The test framework and the PRNG are our own.
  - Compile all project systems with a policy floor of `SAFETY 1` (`sb-ext:restrict-compiler-policy`, applied in `lean4lisp.asd`).
  - Run every script with `--script`, which disables user and system init files.
- **Alternatives:**
  - FiveAM or Parachute for tests. Rejected: they add dependencies, and our framework is 70 lines.
  - Quicklisp. Rejected: it is a hidden dependency risk.
- **Consequences:**
  - `(safety 0)` cannot silently turn a violated type declaration into undefined behaviour (R-CL-1). `test-tcb.lisp` greps for it.
  - Some convenience is lost.
  - SBCL and its compiler stay trusted [ASSUMPTION].

### ADR-002 Binding representation: locally nameless

- **Status:** Accepted.
- **Context:** Binding and substitution are a classic source of soundness bugs (capture, wrong shifting, stale contexts). Lean's export format uses de Bruijn indices for bound variables.
- **Decision:**
  - Bound variables are de Bruijn indices (`BVAR`). Index 0 is the innermost binder [LEAN: same as the export].
  - To go under a binder, the kernel replaces index 0 with a fresh free variable (`FVAR`) that carries its type, and its value for a let.
  - Results are re-closed with `abstract1`.
  - FVARs are created only by the kernel. FVARs in input are malformed (D-CLOSED).
  - Each node caches `lbr`, which is 1 + the largest loose index (0 means closed), and `has-fvar`. `lbr` is an exact integer with no bit width (R-K-1: Lean4Lean found a 20-bit overflow bug in the reference kernel).
- **Alternatives:**
  - **Pure de Bruijn with shifting.** The context is a list of types, and every lookup lifts the type. This adds many `lift` calls, each one a chance to be off by one. Locally nameless confines shifting to `instantiate` and `abstract1`.
  - **Named variables with capture-avoiding substitution.** Alpha-equivalence becomes a judgment rather than syntactic identity. This is harder to audit.
  - **Explicit substitution calculi (λσ and others).** Delayed substitution adds rewrite rules whose confluence is itself a proof obligation. That is a larger trust burden.
  - **Closure-based evaluation (environment machines).** This is fast, but values are no longer terms, so a read-back step is needed to compare with Lean's term-level rules.
  - **Normalisation by evaluation.** NbE decides equality by full normal forms, but Lean's definitional equality is not "equal normal forms". The rules include proof irrelevance (needs type inference during comparison), eta for structures and unit-like types (typed), lazy delta with reducibility hints (an incomplete strategy that real proofs rely on for performance), and Nat/String literal extensions. Full normalisation can also diverge or explode where Lean's weak-head comparison terminates. NbE would be a different, though sound, algorithm, with different completeness and performance.
  - **Weak-head reduction with conversion checking (selected).** It matches the shape of Lean's algorithm. Memoisation of conversion is deferred (ADR-007).
- **Consequences:**
  - Alpha-equivalence is syntactic equality (`expr-equal` ignores binder names and binder info).
  - There is no context object to keep consistent, because each FVAR carries its own type. The kernel sets that type only after it checks the binder type is a sort.
  - FVAR identity is a global counter. Caches added later must key on FVAR id, not position (R-K-12 in research notes).
  - Properties tested: lbr exactness on generated terms (E-1), capture avoidance for open values, and the abstract/instantiate roundtrip.

### ADR-003 Names: interned structs compared with EQ

- **Status:** Accepted.
- **Context:** Lean names are hierarchical (`str` and `num` components) and case-sensitive. CL symbols fold case under the default reader and belong to packages.
- **Decision:** A name is a struct `(prefix component)`, interned in an `EQUAL` hash table keyed on `(prefix . component)`. Two names are equal iff they are `EQ`. Input strings are copied before interning.
- **Alternatives:**
  - CL symbols. Rejected: case folding and package problems.
  - Uninterned names with structural comparison. Rejected: slower, and gives more places to get equality wrong.
- **Consequences:**
  - `EQUALP` is banned in the TCB, because it compares strings case-insensitively and would merge `Foo` and `foo` (R-CL-2). There is a regression test.
  - `name-num 1` and `name-str "1"` are distinct.

### ADR-004 Complete decision procedure for universe levels

- **Status:** Accepted.
- **Context:** Levels are `zero | succ | max | imax | param`. The meaning is: under every valuation of params to naturals, `imax a b = 0` if `b = 0`, else `max a b` [MATH]. The reference kernel normalises levels and compares them structurally, which is sound but may be incomplete [LEAN, SRC-K].
- **Decision:** `level<=` decides `[a] <= [b]` for all valuations, exactly:
  1. **Case split.** Each param p that occurs under the right argument of an `imax`, in either side, splits into p = 0 and p = succ p'. The split applies to both sides together. This is a bijection on valuations.
  2. **Normal form.** After the splits every `imax` right argument is syntactically "definitely zero" or "definitely positive", so `imax` disappears. An imax-free level denotes `max(c, p1+k1, …, pn+kn)`.
  3. **Comparison.** `max(c, pi+ki) <= max(d, qj+mj)` iff (a) `c <= max(d, m1, …)` and (b) every `pi+ki` has a `qj = pi` with `mj >= ki`.

  `level-equiv` is `<=` in both directions. More than `*level-split-limit*` (16) splits signals RESOURCE-EXHAUSTED.
- **Alternatives:**
  - Copy Lean's normaliser. Rejected: it is incomplete, hard to state as a theorem, and copying it correlates defects.
  - The book's balance-based `leq`. It is complete, but its proof is spread over many cases.
- **Consequences:**
  - The correctness argument is three short lemmas (SPECIFICATION.md §3.2). A property test checks the procedure against a brute-force oracle that evaluates `level-eval` over bounded valuations.
  - **Divergence D-1:** we may accept a level equation that Lean rejects. That is sound, because each accepted equation is valid in the semantics, but a Lean "must reject" arena test could depend on Lean's incompleteness. SOUNDNESS.md records this.
  - The worst case is exponential in the number of split params (2^n). It is bounded by the split limit. ADR-037 splits only on the zero-relevant params of the `imax` right arguments.

### ADR-005 The rule DSL (`DEFRULE`)

- **Status:** Accepted (research question answered in part).
- **Context:** The brief asks whether the logical core can be a declarative DSL. The DSL must not add more trust burden than it removes.
- **Decision:** `DEFRULE` (in `rules.lisp`, about 120 lines with comments) defines one typing rule. Each form contains:
  - `:form`: a pattern over one expression head, for example `(pi x dom body)`. It expands to slot accessors.
  - `:judgment`: the rule in paper notation, as a string for the auditor.
  - `:spec`: a tag in SPECIFICATION.md, for example `SPEC §4.4 T-PI`.
  - `:premises`: an ordered list of algorithmic judgments. The forms are:

    | Premise | Meaning |
    |---|---|
    | `(infer E => V)` | V is the type of E |
    | `(sort-of E => U)` | the type of E reduces to `Sort U` |
    | `(pi-of E => (N D B))` | the type of E reduces to `Π N:D. B` |
    | `(conv E1 E2)` | E1 and E2 are definitionally equal |
    | `(fresh (V T [X]) named N)` | V is a new local of type T, with value X for a let |
    | `(where V E)` | a computed term, no judgment |
    | `(side-condition F fmt …)` | F must hold |

  - `:conclusion`: the term the rule returns.

  The macro expands to a named function `RULE/<name>`: destructuring, then `LET*` over the premises in the written order, then the conclusion. It also registers the rule in `*rule-registry*`. Reduction and conversion rules are algorithms, not syntax-directed inference rules, so they stay ordinary code. `DEFRULE-DOC` registers their judgment text and spec tag, and `WITH-RULE` attributes failures to them.
- **Why not a general inference engine:**
  - An engine with unification, rule selection and backtracking puts the engine itself in the TCB. It also hides premise order, which matters for termination and for "infer only on checked terms".
  - Lean's typing is syntax-directed, with one rule per head, so a pattern dispatch is enough.
- **How it lowers the audit burden:**
  - The paper rule and its executable form sit next to each other, about 10 lines per rule.
  - The registry generates the traceability table (`lean4lisp rules`; `TRACEABILITY` doc).
  - Every premise failure carries the active rule name for diagnostics.
  - Tests check that every rule has a spec tag that exists in SPECIFICATION.md, and that the macro expansion contains `LET*` and no hidden control flow (no `handler-case`, `catch`, `throw` or `loop`).
- **Costs:**
  - The macro is in the TCB. An auditor must read it once.
  - The premise vocabulary is fixed. A new kind of premise needs a macro change.
- **Lesson learned:** the CL reader folds case, so rule variables `a` and `A` were the same symbol. In `infer-app`, the domain silently rebound the argument variable, and every application was checked against the wrong term. The tests caught it at once. Rule variables must therefore differ by more than case: we use `dom`, `body`, `arg`, `arg-type` and `codomain`. Single-letter mathematical names are not safe.
- **Research question status:**
  - Rules compile to plain functions with zero runtime overhead beyond one special binding for diagnostics.
  - Premise scheduling is the explicit written order.
  - Conversion and reduction strategies stay explicit code. Encoding them as rules would hide strategy inside an engine.
  - M3 will test whether inductive-type checks (positivity, recursor generation) also fit the notation. The current view is that they are definitions of generated terms, not inference rules.

### ADR-006 Verdict contract through condition classes

- **Status:** Accepted.
- **Context:** Timeouts, unsupported constructs, malformed input and internal errors must never produce ACCEPTED.
- **Decision:**
  - The kernel signals one of `kernel-rejection`, `malformed-input`, `unsupported-construct`, `resource-exhausted` or `kernel-invariant-violation`. It never returns "false" for a failed check.
  - The kernel contains no `handler-case` or `handler-bind`; a test enforces this.
  - `verdict.lisp` maps conditions to statuses with `handler-case` on `SERIOUS-CONDITION`. That includes `STORAGE-CONDITION`, which is not an `ERROR`.
  - `ACCEPTED` is constructed at exactly one source location, the normal return of `add-declaration` followed by a passed axiom policy. A test counts the construction sites.
  - After a storage condition the image is marked tainted, and every later declaration is UNKNOWN (V-3).
  - A declaration that depends on a failed one is UNKNOWN [dependency] (V-4).
- **Alternatives:** Result values (`(values ok reason)`). Rejected: a forgotten check of the result is a silent false acceptance. A condition cannot be forgotten.
- **Consequences:**
  - The default outcome of any failure, including a bug, is a non-ACCEPTED verdict.
  - Exit codes: 0 accepted, 1 rejected, 2 unknown, 3 internal error, 4 unreadable input. Codes 0, 1 and 2 match the arena [LEAN].

### ADR-007 No infer-only mode and no caches in M1

- **Status:** Accepted for M1. Revised in M2: one conversion cache was added (see the M2 update below). Revised 2026-12-01: an inference cache was added (ADR-018). There is still no infer-only mode.
- **Context:** The reference kernel has an `inferOnly` flag that skips checks, plus infer, whnf and defeq caches. Each is a soundness hazard if it meets unchecked input or is keyed wrongly (arena tests `open-term-cache-context`, `pi-closure-context`, `closure-level-subst`).
- **Decision:**
  - `infer-type` always checks every premise.
  - There are no caches. Inference called from conversion (eta) only sees reducts of checked terms.
- **Alternatives:** Port the caches now. Rejected: there is no measurement yet showing they are needed.
- **Consequences:**
  - Performance is quadratic in some cases.
  - Any future cache must come with (a) a written key invariant, (b) a property test that compares cached and uncached verdicts on generated inputs (cache transparency), and (c) an entry in SOUNDNESS.md.
- **M2 update [PERF]:** `defeq-p` has a cache for each declaration (`*defeq-cache*`, bound by `with-checking-context`). The key is the EQ identity of both terms (ADR-040: both terms compared with `expr-equal`). It stores T and NIL. (a) The key invariant and the soundness argument are in the header of `src/kernel/defeq.lisp`. (b) Transparency tests: `prop-defeq-cache-transparency`, `defeq-cache-hit-and-exhaustion`. (c) SOUNDNESS.md R-CACHE-1.

### ADR-008 Resource control

- **Status:** Accepted.
- **Context:** Lean's conversion is undecidable (the Abel–Coquand counterexample) [MATH]. Deep terms can exhaust the Lisp stack. In SBCL, control stack exhaustion is sometimes fatal rather than a catchable condition. We observed this in development.
- **Decision:**
  - **Fuel.** Every `whnf-core`, `defeq-p`, `infer-type` and unfold step decrements `*fuel*` (default 10^8 per declaration since ADR-034; 10^7 before). Exhaustion signals RESOURCE-EXHAUSTED, which gives UNKNOWN. Fuel never produces "not equal".
  - **Depth limit.** `*max-depth*` (kernel default 20000; the shell sets stack size / 4096, ADR-021) bounds the nesting of `infer-type`, `whnf`, `whnf-core` and `defeq-p`.
  - **Level split limit.** `*level-split-limit*` (16).
  - **Large stack.** The shell runs checking in a thread with a 1 GiB control stack. It sets SBCL's `thread_control_stack_size` runtime variable, an internal interface; if that fails it falls back to the current thread.
  - **Iteration.** Traversals that do not need recursion, such as `%fold-expr`, are iterative.
- **Consequences:**
  - Resource limits can only move a verdict to UNKNOWN.
  - A process crash prints no ACCEPTED line and exits non-zero, so even a fatal SBCL error is not an acceptance [ASSUMPTION: SBCL exits non-zero on fatal error; true for `--script`].
  - The limits are a completeness trade-off. M5 tunes them against Mathlib.

### ADR-009 Coalton: declined for now

- **Status:** Declined. Revisit on demand.
- **Decision:** We do not use Coalton.
  - It would add a large typed-language implementation (type checker, code generator, standard library) to the TCB.
  - The invariants that matter most here are about binding, scoping, closedness and validated-versus-unvalidated objects. Hindley–Milner types do not capture binding and scoping without indexed types.
  - CL `defstruct` with read-only, typed slots under the safety floor, together with distinct struct types for `DECL` and `CONSTANT-INFO`, gives most of the practical value at no TCB cost.
- **Revisit when:** a concrete invariant appears that Coalton would enforce statically and that our structs and tests cannot.

### ADR-010 Hash-consing and structural sharing

- **Status:** Deferred until measurement.
- **Context:** Real exports share subterms heavily. The export format already expresses sharing through expression indices [LEAN].
- **Decision:**
  - M1 builds fresh nodes and compares structurally (`expr-equal`, with an `EQ` fast path).
  - The M4 reader will map each export index to one Lisp object, so sharing from the file is kept for free.
  - Full hash-consing (a global table, `EQ` = structural equality) is a [PERF] option for M5.
- **Consequences:**
  - Hash-consing makes `EQ` a semantic statement, so the hash table and its equality become trusted. It must come with a property test: `expr-equal` iff `EQ` for interned nodes.
  - Caches keyed by `EQ` become possible after that.
  - **Known limit, fixed in M2 [PERF]:** `expr-equal`, `instantiate`, `lift`, `abstract1`, `expr-instantiate-levels` and `%fold-expr` walked the tree, not the DAG, so heavy sharing (arena `perf/shared-subterm`) took exponential time. They now memoise by node identity, with one table for each call. The key is (node, binder offset) for the substitution walkers and the node pair for `expr-equal` (true results only). `%fold-expr` uses a visited set, so `expr-size` now gives the DAG size. Tests: `expr-dag-walkers-are-linear` (a tower of height 60), `expr-dag-memo-respects-offset`, `prop-dag-walkers-are-transparent`. Reduction (whnf, defeq) is still not DAG-aware.

### ADR-011 Environment: mutable, add-only table

- **Status:** Accepted.
- **Context:** Checking adds declarations in order. Lean's environment is persistent.
- **Decision:**
  - The environment is a hash table (`EQ` on interned names) plus an insertion-order list.
  - It is monotone: entries are added and never removed or replaced (ENV-2), and `%env-add` signals an invariant violation on a duplicate.
  - `check-declaration` does not modify the environment; only `add-declaration` does.
- **Alternatives:** A persistent map. It is useful for parallel checking of independent declarations, which we may want later. It is not needed for soundness now.
- **Consequences:** Judgments made in environment E stay valid in every extension, because only the freshness check depends on absence. There is a property test for this (`decl-environment-monotone`).

### ADR-012 Axiom provenance

- **Status:** Accepted.
- **Decision:**
  - Each `CONSTANT-INFO` stores its transitive axiom set: the union of the axiom sets of every constant in its type and value, plus itself if it is an axiom.
  - The shell's `axiom-policy` lists the allowed axioms (`--allow-axioms`, `--no-axioms`). A violation gives REJECTED [axiom-policy].
  - The constant stays in the environment, and its dependents inherit the violation through their own axiom sets.
- **Consequences:**
  - ACCEPTED means "valid relative to the reported axioms", not "the axioms are consistent" [MATH].
  - `sorryAx` and `_native` axioms (ValidatingProofs) will be caught by a policy that does not allow them. A default policy for arena runs is an M4 decision.

### ADR-013 Testing architecture

- **Status:** Accepted.
- **Decision:**
  - We use our own framework (`deftest`, `check`, `check-signals`).
  - Properties use `for-all` with a SplitMix64 PRNG, which is platform-independent, unlike `cl:random`.
  - `L4L_SEED`, `L4L_TEST` and `L4L_CASES` replay a failing case exactly. Each failure prints its replay line.
  - Well-typed terms are generated **by construction** over a simply typed fixture environment, so the oracle does not depend on the kernel.
  - Ill-typed mutants come from three defect classes whose ill-typedness follows from the fixture's precondition (distinct base axioms, no definitions).
  - Levels are checked against a brute-force evaluator.
  - TCB tests read the source and enforce the package rules.
- **Consequences:**
  - Tests give evidence, not proof (SOUNDNESS.md separates tested, invariant and proven).
  - The simply typed fragment does not exercise dependent types well. M2 adds a dependent generator.

### ADR-014 Reproducible environment

- **Status:** Accepted. The Nix part is **unverified locally**.
- **Decision:**
  - A Nix flake provides SBCL and the tools.
  - The Makefile has the targets `build`, `test`, `exe`, `rules` and `tcb-size`.
  - All runs use `sbcl --script`, so `~/.sbclrc` and Quicklisp cannot leak in.
  - CI runs the test suite on every push.
- **Consequences:**
  - Nix is not installed on the development machine, so the flake has not been run there. CI must build through Nix for the flake to be verified.
  - Until then, the reproducibility claim covers the `--script` discipline and the pinned SBCL version (2.6.11 in development).

### ADR-015 KC is the trusted path; the CL kernel becomes a prototype and oracle

- **Status:** Accepted (2026-12-01). Implementation in progress.
- **Context:**
  - To trust the CL kernel, a reader must know Common Lisp well: its reader, conditions, the safety policy, `EQ` and struct identity. SOUNDNESS.md lists several risks of this kind (R-CL-*).
  - The mission is to minimise the intellectual burden of trust. Each fact about the host language that the reader must know adds to that burden.
- **Decision:**
  - The canonical kernel is a program in KC, a small first-order calculus with data, pattern matching, closures and integers. `doc/design/calculus.md` specifies KC in about two pages of rules, plus clarifications (§10) and a result format (§11).
  - Two independent reference interpreters implement KC: `kc/ref/interp.lisp` (a small CL subset) and `kc/ref/interp.py` (Python standard library only). They have 398 and 425 lines (target 400). Each lists, in its header, the machine transition for each rule.
  - `kc/compile.lisp` (with `kc/strategy.lisp`, ADR-030) compiles KC to CL for speed. It is not trusted. Differential tests (`make kc-diff`) compare all three paths byte for byte.
  - The CL kernel in `src/kernel/` stays. It becomes a prototype and a differential oracle for the KC kernel. For example, `kc-level-agrees-with-cl-kernel` compares `level<=` in `kernel/level.kc` with `src/kernel/level.lisp`.
- **Status of the implementation:**
  - Done: the KC interpreters, the compiler, the differential harness, and the port of the level decision procedure (`kernel/level.kc`).
  - Done (2026-12-01): the M1+M2 kernel in KC (`kernel/*.kc`, encoding in `kernel/encoding.md`), the bridge from the CL readers (`src/shell/kc-bridge.lisp`), `lean4lisp check --engine cl|kc|kc-ref` and `--certify`. The default engine is still `cl`. A verdict is KC-certified only with `--certify`.
  - Done (2026-12-01, ADR-024): the export reader in KC (`kernel/export.kc`). Since then the CL reader and the bridge are not in the trust chain of a CERTIFIED verdict on an export file; the driver is `src/shell/kc-driver.lisp` (SOUNDNESS.md §2.4).
  - The verdict layer maps KC abort tags to the condition classes of the CL kernel (`*kc-abort-conditions*` in verdict.lisp), so both engines reach ACCEPTED through the same single construction site (V-1).
- **Consequences:**
  - The certified-path TCB is `kernel/*.kc` plus one reference interpreter. `make tcb-size` reports it separately.
  - Measured cost (200 random `level<=` comparisons, `make kc-bench`): KC compiled is about 4 times slower than the CL kernel, the CL reference interpreter about 65 times, and the Python reference interpreter about 280 times. These levels are small (depth 4, three parameters). So the reference interpreters are for certification runs, not for the fast path.
  - Measured cost of the whole kernel (`make kc-kernel-bench`, kernel time only): on the unit corpus KC compiled is about 13 times slower than the CL kernel and the reference interpreter about 150 times; on the 46 arena files that the CL kernel decides, about 15 and 90 times. In absolute terms this is 7 ms and 42 ms for all 46 files, so on real inputs process start and reading dominate (ROADMAP.md, KC port).
  - KC has no mutation and no host identity. The kernel must use de Bruijn levels for fresh variables and names as data (calculus.md §6).

### ADR-016 Sharing as an interpreter strategy: hash-consing and `define-memo`

- **Status:** Accepted and implemented 2026-12-01 (calculus.md C-13): part (g) of `kc/ref/interp.lisp`, part (h) of `kc/ref/interp.py`, and `kc/compile.lisp` (which reused the functions of interp.lisp; since ADR-030 it has its own implementation, `kc/strategy.lisp`). The kernel declares its term walks (`instantiate-at`, `abstract-at`, `subst-levels`, `bvars-below?`, `has-fvar?`, `mentions?`, `constants-of`) and its judgments (`whnf-core`, `whnf`, `infer`, `defeq`) with `define-memo`.
- **Context:**
  - Real exports share subterms heavily (ADR-010). Without sharing, some kernel functions take exponential time.
  - In the CL prototype, caches keyed by object identity or by a partial key are a known source of bugs. The arena bug class `open-term-cache-context` is an example: a cache key that omits the context depth.
- **Decision:**
  - Sharing is a strategy of an interpreter, not part of the KC semantics. KC values have no identity, so hash-consing and memoisation cannot change a value result.
  - A function declared with `define-memo` may be memoised. The memo key is the **complete argument tuple**, compared with structural equality (`equal`), never with host object identity. Context information, such as the de Bruijn depth, is an argument, so it is always part of the key.
  - Each strategy in a reference interpreter must be at most 50 lines and documented in the interpreter's header (calculus.md §7).
- **Consequences:**
  - The bug class "cache key omits context" is excluded by construction.
  - A memo hit costs a different amount of fuel from a full evaluation. So an `OutOfFuel` result can differ between strategies, but a value result cannot (calculus.md §4). The differential tests must run with memoisation off on all paths, or exclude `OutOfFuel` results from the comparison.
  - Today `define-memo` has exactly the meaning and the fuel cost of `define` on all three paths.
  - Measured need (2026-12-01, M3 in KC): without the strategies, arena `perf/shared-subterm` exhausted the 1 GiB heap in `instantiate-at`, and `perf/repeated-subproblem` took 37 s (CL kernel: 0.1 s).
  - Earlier measurement (M1+M2 only): none. The KC kernel walks terms as trees, but no arena input that the M1+M2 fragment decides is large enough to show it: the KC kernel time on all 234 arena files equals the CL kernel time. `perf/shared-subterm` uses inductive types, so every engine declines it. Implement this ADR when M3 makes such inputs decidable.

### ADR-017 Conversion strategy for real modules: iterative loops and the reference order

- **Status:** Accepted (2026-12-01). Strategy only: no rule is added, removed or changed.
- **Context:** `Init.Data.Nat.Gcd` declined 7 declarations at the depth limit (`*max-depth*`), first `Nat.gcd._unary.eq_def`, and full `Init` did not finish (arena-corpus.md). Two causes:
  1. A defect of `lazy-delta-step`: for two occurrences of one definition with no arguments and with levels that are equivalent but not syntactically equal (`PSigma.casesOn.{1,1,1}` against `PSigma.casesOn.{max 1 1,…}`), the congruence branch called `app-congruence-p`, which called `defeq-p` on the same pair again. The recursion ended only at the depth limit. A larger limit cannot fix this.
  2. `whnf-core` and lazy delta were recursive in each step. Each beta, iota or delta step added one nesting level, so a long chain of steps reached the depth limit although the terms were small.
- **Decision:**
  - `lazy-delta-step` has a C-CONST branch: the same constant, no arguments, equivalent levels. The congruence branch applies only to two applications (as in the reference kernel, which requires `is_app` on both sides).
  - `whnf-core` is a loop over `whnf-core-step`. One iteration applies one head rule (beta, zeta, zeta-fvar, iota, quot, proj). Only the reduction of the head of an application, and the reductions inside iota, proj and quot (major premise), are nested calls.
  - Lazy delta is a loop, as in the reference kernel (`lazy_delta_reduction`). One iteration tries the Nat rules, then one `lazy-delta-step`. The step returns `:equal` (a rule applies), `:stuck` (neither side unfolds; continue with `structural-p`) or the next pair, where each side is the side or the whnf-core of its one-step unfolding. After each step the loop tries C-REFL and the conversion cache on the new pair.
- **Soundness argument:** each iteration replaces a side by a reduct (R-DELTA followed by whnf-core steps), so A₀ ~>* A and B₀ ~>* B hold for the current pair at every iteration. The loop returns T only when a rule (C-CONST, C-APP, C-REFL, a cached T, or `structural-p`) shows A ≡ B, and then A₀ ≡ B₀ follows by C-RED. This is the same derivation that the recursive form built, with fewer intermediate `defeq-p` calls. The loop stops proof irrelevance from running again at each intermediate pair; that changes only cost and completeness. A cached NIL can still only give NIL (R-CACHE-1).
- **Consequences:**
  - `Init.Data.Nat.Gcd` is ACCEPTED (7630 declarations). The depth limit now bounds the nesting of terms and of sub-derivations, not the length of a reduction chain.
  - Test: `defeq-same-constant-equivalent-levels` (fails at the depth limit without the C-CONST branch). Mutant: `lazy-const-ignores-levels`.
  - KC (added 2026-12-03, WP-KC-INIT; the port had missed it): `delta-step` in `kernel/defeq.kc` tries C-CONST (`same-const-equiv?`) before the congruence branch. Without it, compiled KC recursed without end on full Init (`Std.IterM.toArray.go`: `InvImage`; `Nat.gcd._unary.eq_def`: `PSigma.casesOn`) and exhausted the host control stack. Test: `kc-kernel-lazy-delta-same-constant-equivalent-levels` (CL, KC compiled, KC reference). Mutants: `kc-lazy-const-ignores-levels`, `kc-lazy-const-branch-missing`.

### ADR-018 Inference cache, lazy memo tables, one constant scan, GC tuning, incremental output

- **Status:** Accepted (2026-12-01). [PERF] Strategy and shell only: no rule changes.
- **Context:** After ADR-017, profiles (sb-sprof) of `Init.Data.Nat.Gcd` showed: garbage collection about 70 % of the time (SBCL default nursery of about 50 MB with a large live heap), `expr-instantiate-levels` in INFER-CONST (the same constant types were instantiated again and again), a new hash table for each substitution walk (`__bzero`, `%alloc-hash-table`), and five or six walks of each declaration to collect its constants (`%fold-expr`).
- **Decision:**
  1. **Inference cache.** `infer-type` stores each result in `*infer-cache*`, one EQ table for each declaration (bound by `with-checking-context`, renewed by `%stage`). The table is used only while `*level-params*` is the list it was made for.
  2. **Lazy memo tables.** The DAG walkers (`lift`, `instantiate`, `abstract1`, `expr-instantiate-levels`, `expr-equal`) create their memo table only after `+memo-threshold+` (64) node results.
  3. **One constant scan.** `%constant-scan` walks a term once for its constants and its literals, and keeps the last 8 results (keyed by EQ node). `expr-constants` and `expr-literal-constants` use it.
  4. **GC tuning (shell).** The checker process sets `bytes-consed-between-gcs` to 1/8 of the dynamic space (at most 1 GiB). The executable has an 8 GiB dynamic space.
  5. **Incremental output (shell).** `check-file` prints each verdict when it is decided (callback `on-verdict` of `check-all`). The RESULT line stays last, and the exit code (status file of the supervised child, R-RES-2) stays authoritative.
- **Soundness argument:**
  1. INFER-TYPE is a function of the term, the environment and Δ. The key is the EQ node; nodes are immutable, a term given to INFER-TYPE has no loose bound variable, and each fvar has a unique id and carries its type and value, so the local context is in the key (the bug class `open-term-cache-context` needs a context outside the key). Δ is checked at each use (owner test). The environment only grows during the life of a table (ENV-2: a judgment stays valid in each extension). Only a normal return is stored; a rejection or a resource condition unwinds before the store. So a hit returns a type whose premises were all checked, in this declaration, for this node (SOUNDNESS.md R-CACHE-2).
  2. and 3. A memo entry is the value of a pure function of the node (and offset); before the table exists, the value is computed again, which is the same value.
  4. and 5. They change when the collector runs and when lines are printed, not which verdicts are computed. A crash after some ACCEPTED lines still gives exit 3 (R-RES-2), and an ACCEPTED line is about one declaration, never about the file.
- **Tests:** `prop-infer-cache-transparency` (types and rejections equal with the cache on and off), `infer-cache-respects-level-params`, `infer-cache-skips-failures`, `expr-memo-threshold-is-transparent`, and the existing DAG tests. Mutant: `infer-cache-ignores-level-params`.
- **Consequences (measured, executable, same laptop):** `Init.Core` 7.6 s → 1.8 s; `Init.Data.Nat.Gcd` 19 s (UNKNOWN) → 3.9 s (ACCEPTED). Results for full `Init` are in doc/research/arena-corpus.md.

### ADR-019 Reducibility hints order lazy delta

- **Status:** Accepted (2026-12-01). Strategy only.
- **Context:** The export records a hint for each definition (`abbrev`, `opaque`, `regular n`), and the reference kernel uses it in lazy delta (kernel-rules.md §4): an abbreviation unfolds first, an opaque-hint constant (and every theorem) last, else the larger height; the same-head argument comparison is tried only for a regular hint. Our lazy delta used only the computed height, so for example `outParam` and `instLENat` (abbreviations) waited behind higher regular definitions, and a same-head pair of abbreviations compared arguments before it unfolded.
- **Decision:** `delta-class` gives 2 (definition with hint `:abbrev`), 0 (theorem, or definition with hint `:opaque`), 1 (other definitions). `delta-order` unfolds the higher class first; in class 1 the larger computed height first; else both. The same-head congruence shortcut applies only in class 1. `--no-hints` (`*use-hints*` NIL) restores the old order for comparison.
- **Soundness argument:** `delta-info` alone still decides which constants unfold. The class only chooses which side lazy delta unfolds first, and whether it tries argument congruence before it unfolds. Each branch still returns T only through C-RED with a rule (ADR-017). A wrong hint in the input can only make the check slower or give UNKNOWN, never add or remove an equation.
- **Measured trade-off:** with the hints, `perf/proj-lazy-struct` is decided at once (`Prod.fst` is an abbreviation: unfold, then project). `perf/proj-applied-struct` becomes slow (about 7 s with `--no-hints`, timeout at 120 s with hints): like the reference kernel, which needs 19 s there, the abbreviation is unfolded before the arguments are compared, and the structure is evaluated. Both orders are sound; we follow the reference order.
- **Tests:** `delta-order-follows-hints`, `hints-are-transparent` (verdicts equal with hints on and off), plus the verdict comparison with `--no-hints` on real modules (doc/research/arena-corpus.md). No mutant: an order change is not observable as a verdict, so any mutant is equivalent.
- **KC note (2026-12-03, WP-KC-HINTS):** the KC kernel follows the same order. `kernel/defeq.kc`: `delta-class` (2, 0, 1 as above, from `constant-kind` and the new accessor `constant-hint`), `delta-order` ((GT) first side, (LT) second side, (EQ) both: the decisions of the CL `delta-order`), and in `delta-step` the same-head congruence shortcut only in class 1. Before, KC ordered by height only and tried congruence for every class, so `--certify` compared two kernels that took different strategy decisions (verdicts still agreed, fuel did not). The soundness argument above applies unchanged: `delta-info` alone decides what unfolds, and every branch still answers through C-RED, C-CONST or C-APP. KC has no `--no-hints` switch; the CL flag does not reach KC. The sentence "No mutant" above no longer holds for the order: with fuel as the observable, as in ADR-028, `kc-kernel-lazy-delta-follows-hints` (CL, KC compiled, KC reference: each theorem is cheap in the reference order and exhausts the fuel in another) and the white-box `kc-kernel-delta-order-follows-hints` (KC `delta-order` against CL `delta-order` on every pair of seven constants) kill the mutants `kc-delta-*` and the CL mutant `lazy-delta-congruence-any-class`. Measured: `String.utf8EncodeChar_lt_utf8EncodeChar_of_utf8Size_lt` (OutOfFuel in KC, ADR-029 "Limits") is ACCEPTED (doc/CHECKPOINT.md, WP-KC-HINTS). Known trade-off (Arena, 60 s, accepted by the user): with the hints, KC times out on `perf/proj-cheap-struct`, `perf/proj-app-lazy-delta` and `perf/proj-applied-struct` (0.5 to 0.7 s before), and the CL kernel is slow on the same tests (6.9 s, 11.7 s and UNKNOWN [resource] at 50.6 s, against 0.06 s each with `--no-hints`). KC now accepts `perf/let-fold` (1.7 s), `perf/proj-lazy-struct` (0.2 s) and `perf/ite-taken-branch` (45 s), which timed out before. The Arena counts are unchanged (KC 121/92/0/0/25, `--certify` 117/92/0/1/28) and there is no WRONG ACCEPT. Root cause, the same in both kernels: a projection function such as `C.re` is an abbreviation, so there is no argument congruence; it unfolds to a projection, and R-PROJ puts the structure in whnf with delta (`proj-reduce`, `proj-step`), which evaluates the whole structure (`S`, a fold over 2^17 elements), where congruence on the arguments would answer at once. The likely remedy is the cheap projections of the reference kernel (whnf-core with `cheap_proj` in the conversion check, and comparison of two projections by their structures in lazy delta; not verified against its source). It is a separate work package (WP-CHEAP-PROJ, both kernels, new ADR).

### ADR-020 Reduction cache, two-level conversion cache, structural hash

- **Status:** Accepted (2026-12-01). [PERF] Strategy only.
- **Context:** Arena `perf/discarded-argument` exhausted 10^7 fuel: the same subterms were reduced again and again (the reference kernel caches `whnf` and `whnf_core`), the conversion cache kept one alist for each left term and the alist grew to thousands of entries (`%assoc-eq` 50 % of the time), and `expr-equal` walked long numerals that differ only at the end.
- **Decision:**
  1. **Reduction cache.** `whnf-core` and `whnf` store their results in `*whnf-cache*`, two EQ tables for each declaration (bound by `with-checking-context`, renewed by `%stage`, ignored under another Δ). Sorts, binders, constants, literals and fvars without a value are not stored. When the live heap passes half of the heap budget of the declaration (ADR-021), both tables are emptied before the next store (they keep every reduced term alive; `Init` in mode `validated` exhausted the heap without this). A fixed cap of 200000 entries was tried first and rejected: it made `perf/discarded-argument` exhaust its fuel (2.4 s without the cap).
  2. **Two-level conversion cache.** The entry of a left term in `*defeq-cache*` is an alist, and an EQ hash table after 16 entries. The key and the stored values are unchanged (R-CACHE-1).
  3. **Structural hash (invariant E-2).** Each expression node has a hash slot, computed at construction from the hashes of its children (names: SXHASH of the components). It ignores binder names, binder info and levels. `expr-equal` answers NIL at once when the hashes differ.
- **Soundness argument:**
  1. A stored value is a reduct of its key (key ~>* value), computed in this declaration. Reduction is a function of the term (nodes are immutable; an fvar carries its type and value), of the environment, which only grows while the table lives (ENV-2: a step in E is a step in each extension), and of the Nat trust mode, which does not change during a check. A reduct is not a judgment about Δ. Exhaustion unwinds before the store (SOUNDNESS.md R-CACHE-3).
  2. The same map from (a, b) to a result, in another data structure.
  3. E-2 holds by construction: two EXPR-EQUAL terms have the same node kinds, the same indices, fvar ids, constant names and literals, and recursively equal children, and the hash reads only these. `expr-equal` uses the hash only to answer NIL. A NIL from `expr-equal` can only make a rule fail, never give T. If E-2 were false, the result would be a false REJECTED or UNKNOWN, never a false ACCEPTED.
- **Fuel:** a hit in any of the three caches costs one unit of fuel, so fuel still bounds the work of a declaration (ADR-008). Without this, a declaration that exhausts its fuel did much more work first (mode `validated` on `Init`: several minutes for each fuel decline).
- **Tests:** `prop-whnf-cache-transparency`, `prop-expr-hash-consistent`, the existing `prop-alpha-renaming-invariance` and DAG tests. Mutants: `whnf-cache-wrong-entry`, `expr-hash-uses-binder-name`, `cache-key-ignores-second-term` (moved to the two-level entry). Equivalent: `whnf-cache-ignores-level-params`. `--no-whnf-cache` switches the reduction cache off for comparison on real input.

### ADR-021 Resource limits sized to the machine: depth from the stack, a heap guard, no dynamic bindings per level

- **Status:** Accepted (2026-12-01). Resource control only (ADR-008).
- **Context:** With `*max-depth*` 20000 the deep arena tests (`perf/gf3-matrix-product`, `bugs/nat-shift-huge`) stopped at the depth limit. A larger limit crashed in SBCL's binding stack (1 MiB for each thread), because `with-depth` and `with-rule` bound `*depth*` and `*current-rules*` with LET at each level. Measured on gf3: about 600 bytes of control stack for each depth level. A deep evaluation can also fill the heap; a heap exhaustion inside the collector is fatal (R-RES-2: exit 3, "error" for the arena).
- **Decision:**
  - `with-depth` and `with-rule` set and restore their variable with UNWIND-PROTECT (no binding stack). `whnf` now counts as one depth level, like `whnf-core`.
  - The shell sets `*max-depth*` in the checking thread to the stack size / 4096 bytes (262144 for the 1 GiB stack), never below the kernel default 20000.
  - Heap budget (`*heap-limit*` = (growth cap)): when a check starts, its ceiling is min(cap, live heap + growth). A hook after each garbage collection sets a flag when the heap in use is above the ceiling; the next fuel tick runs a full collection and signals RESOURCE-EXHAUSTED only if the live heap is still above the ceiling. Above half of the growth budget, the reduction cache is emptied (ADR-020). The shell sets growth = 1/4 and cap = 1/2 of the dynamic space (the copying collector needs free space). Cost: arena `perf/app-lam` needs more than 2 GiB of live heap; it was ACCEPTED without the budget (74 s) and is now UNKNOWN (heap limit). With 3/8 and 5/8 it still declined and `perf/gf3-matrix-product` crashed in the collector again. A first version checked the heap every 4096 ticks with a full collection at 75 % and then 40 % of the heap; the collection itself exhausted the heap on `perf/gf3-matrix-product`, so the check now starts from the growth of one declaration.
- **Soundness argument:** the value of each variable inside and after the form is the same as with LET (single checking thread; every exit runs the cleanup). The limits only move a verdict to UNKNOWN (ADR-008). Exhaustion unwinds before every cache store (R-CACHE-1..3).
- **Tests:** `depth-and-rule-stack-restored-after-unwind`, `heap-limit-gives-resource-exhausted`, the existing `verdict-deep-term-is-unknown`. Mutants: `depth-not-restored`, `depth-limit-off-by-many`.

### ADR-022 No literal folding of open terms: tried and rejected

- **Status:** Rejected (2026-12-01). Recorded so that it is not tried again without new evidence.
- **Context:** Arena `perf/let-fold` checks `let d := bits n 0; (rfl : d + 0 = Nat.add d 0)`. The body is checked with `d` as a local whose value is `bits n 0`. `nat-reduce` reaches the value of `d` (zeta-fvar inside `whnf-nat-value`) and evaluates it (2^n steps) before delta can unfold `HAdd.hAdd`. The task description says that the reference kernel folds only terms without free variables.
- **Experiment:** (1) `nat-reduce` returned NIL for every term with a free variable; (2) only lazy delta skipped the fold on such terms. Both made `perf/let-fold` ACCEPTED in 0.04 s. Both made `Init` decline declarations that were ACCEPTED before (`Char.ofOrdinal_ordinal._proof_1_5` in mode `assume`: structural `Nat.sub` and `Nat.pow` on numerals near 10^4 exhausted the fuel, because the open terms were no longer folded).
- **Decision:** keep folding open terms. `Init` outranks one perf test. (ADR-028 later restricts the folding of open terms in lazy delta to the case where the other side cannot unfold; that keeps these declarations.) A future attempt needs a cheaper unfolding path for open numerals first (for example, binary representations or a fold that stops at let-bound locals only).

### ADR-023 KC literals: the trust mode is part of the environment; extension IDs are found by a new run

- **Status:** Accepted and implemented 2026-12-01 (`kernel/literal.kc`, `kernel/env.kc`, `src/shell/kc-bridge.lisp`; kernel/encoding.md §5). Since ADR-024 the driver loop is in `src/shell/kc-driver.lisp`.
- **Context:**
  - R-NATOP has three trust modes (SPECIFICATION.md §5.3). NATOP-VALID must check equations with every acceleration off, in the same run.
  - In mode `assume` the CL kernel records each extension ID that a check uses in a dynamic variable. The KC kernel is pure: it has no state to record into, and it cannot catch an abort.
  - An over-approximation (every unvalidated operation in the dependency closure) is sound, but it changes verdicts under an extension policy, so the two kernels would disagree.
- **Decision:**
  - The environment value is `(Env tree mode)`. The mode is part of every scope, so it is part of every memo key (ADR-016). NATOP-VALID uses `(Env tree' (NatOff))`.
  - The mode `assume` is `(NatAssume allowed)`. R-NATOP uses an unvalidated operation only if its ID `(Ext op)` is in `allowed`; otherwise it aborts with tag `(NeedExtension)` and the ID. Every constant checked in this mode records all of `allowed` in its assumption set.
  - The driver starts with an empty `allowed` and, on `(NeedExtension)`, runs the check again with the ID added.
- **Consequences:**
  - Soundness of the report does not depend on the driver loop: a constant records every ID that its check may have used.
  - The list is exact: KC is deterministic, so each new run is the same as the previous one up to the abort, where the new ID now fires. So the final list is the set of IDs that fire in the run, the same set as the CL kernel's.
  - Cost: at most one extra run per distinct operation (14), and only in mode `assume`.
  - The calculus has one more abort tag (calculus.md §5). It never reaches the verdict layer.

### ADR-024 The export reader in KC; a fixed JSON step in each interpreter

- **Status:** Accepted. Implemented and verified 2026-12-02 (ROADMAP.md, WP-R) (`kernel/export.kc`, part (i) of `kc/ref/interp.lisp` and `kc/ref/interp.py`, `src/shell/kc-driver.lisp`; doc/design/calculus.md §9 item 6, §10 C-14; SPECIFICATION.md §8.7).
- **Context:**
  - Until now a CERTIFIED verdict depended on Common Lisp code for its input: the JSON parser `src/shell/json.lisp`, the reader `src/shell/export.lisp` and the translation `src/shell/kc-bridge.lisp` (about 720 code lines). A bug there could make the KC kernel check a term that is not in the file (R-READ-1, R-BRIDGE-1).
  - KC has no input primitive. Some fixed step must turn bytes into KC values.
  - KC has no construct that catches an abort, so one KC run cannot check a declaration, record a failure and go on with the next one.
- **Decision:**
  - Each reference interpreter has a JSON step (calculus.md §10 C-14), at most 90 lines in a marked part (i): bytes → one KC value per line, `(JNull) (JTrue) (JFalse) (JInt n) (JStr cs) (JArr vs) (JObj fields)` with keys in file order, or `(JBad)` for a line that is not exactly one JSON value. The step knows nothing of the export format. It checks UTF-8, the integer-only number grammar, escapes and surrogate pairs, and the depth of 512 (so no deep value reaches a KC run). It does not compare keys: `kernel/export.kc` rejects a duplicate key. The step stays assumption A-JSON.
  - `kernel/export.kc` implements RD-1 … RD-13 and M-1 … M-7 (SPECIFICATION.md §8.7), the rules that `export.lisp` implements. It returns the input items: `(Check name names decl)` with the kernel declaration value, or `(Pending names unsafe)`. The index tables are the AVL tree of `kernel/env.kc`, keyed by `(Num (Anon) i)`, so a lookup costs a logarithmic number of steps for an index of any size. A natVal is converted by divide and conquer (calculus.md §3: fuel does not bound the cost of one multiplication).
  - The driver `src/shell/kc-driver.lisp` runs `read-header`, then `read-lines` on chunks of 20 000 lines, then `read-items`. This is `read-export` by the left-fold contract of `read-lines`. Then it runs `check-declaration` once per item and threads the environment, as before. The `(NeedExtension)` loop (ADR-023) stays in the driver: a KC run cannot catch the abort, so each new attempt must be a new run.
  - The driver decodes the names of each item (from the reader's `names` field) and computes the constants that it uses, for the verdict layer. The KC value that the kernel checks is the reader's value, unchanged. The used constants (V-4, V-6) only select a category: a missing constant gives REJECTED instead of UNKNOWN, never ACCEPTED, because a constant that failed is not in the KC environment. The decoded names are trusted for V-5 and for marking the names of a failed or pending item: a lost name could let a later redeclaration of that name be checked instead of rejected (SOUNDNESS.md R-DRIVER-1).
  - Each reader run gets 10^6 KC fuel per line of the run (`*kc-read-fuel-per-line*`). An abort of a reader run (Malformed, Unsupported, OutOfFuel, any other tag) gives one verdict for the whole file and checks nothing (SPECIFICATION.md §8.6).
  - The file is read once, as bytes (`kc-read-octets` in part (i) of interp.lisp; for standard input, `%read-octets` in `cli.lisp`). The engine reader and the reference reader get the same bytes.
  - CLI: `--reader cl|kc` selects the reader of the engine run (default `cl`; `kc` needs a KC engine, else exit 4). `--certify` always reads the file again with `kernel/export.kc` on the reference interpreter. The certification report also compares the number of verdicts and the name of each one, and it compares the axiom set and the extension set of each one. So a reader difference that changes a name, a status, a category, an axiom or an extension is a certification failure (SOUNDNESS.md §2.4).
  - The CL reader and `kc-bridge.lisp` stay as the differential oracle and as the fast default path.
- **Consequences:**
  - A CERTIFIED verdict depends on: the reference interpreter with its JSON step, `kernel/*.kc` (with `export.kc`), the driver `kc-driver.lisp` and `verdict.lisp`. `make tcb-size` (certified path with interp.lisp): 3 867 → 3 978 code lines. The CL code in the chain goes from 935 to 496 lines; KC gains 460 lines (`export.kc`) and interp.lisp 90 lines (part i).
  - The interpreter budget changes (calculus.md §7): at most 460 lines without part (i), and at most 90 lines in part (i).
  - Cost on the reference interpreter (2026-12-01, this machine): `init-prelude` (3.8 MB, 65 406 lines) reads in about 34 s, `perf/fueled-chain` (0.9 MB) in about 8 s, `perf/grind-ring-5` (10 MB) in about 180 s. One run with the whole file as one argument took more than 6 minutes on `init-prelude`: the hash-consing table of the interpreter (C-13 S-1) is emptied at 2 million entries, and a value larger than that is walked again after each clear. Chunks keep each argument small (R-KC-8).
  - The used constants were first computed in KC (`expr-dependencies` per declaration). That took about 40 % of the reading time, and with chunks the memo table is new for each run. Because these constants only select a verdict category, the driver computes them.

### ADR-025 Validate div, mod and shiftRight by step equations and a decision bridge

- **Status:** Accepted 2026-12-02. CL kernel implemented (`src/kernel/literal.lisp`: `natop-fuel-equations`, the checked-term builder `%t-*`). KC port done 2026-12-02 (`kernel/literal.kc`: `natop-fuel-equations`, `fuel-equation-holds?`, the builder `t-*`); the two kernels validate the same sets (differential test `kc-kernel-natop-corpus-agrees`).
- **Context:**
  - In mode `validated`, `Nat.div`, `Nat.mod` and `Nat.shiftRight` were not validated, so they unfolded. On numerals of 2^8 … 2^64 the unfolding runs out of fuel (`Init` declines, ROADMAP.md; arena `bugs/nat-shift-huge` was UNKNOWN after 11 s and 4.5 GB).
  - v4.36.0 defines `div` and `modCore` by a wrapper `dite (0 < y) (Nat.decLt 0 y) (λ hy. go y hy (succ x) x _) (λ _. 0 or x)`, and `go` by structural recursion on a fuel, with one step `dite (y ≤ x) (Nat.decLe y x) (λ h. go y hy f (x - y) _ (+ 1)) (λ _. 0 or x)`. `Decidable` is a structure (fields `decide : Bool` and a `Bool.Reflects` proof), and `dite` is `Bool.casesOn` on the field `decide`. `mod` is a match on the first argument, then `ite` on `Nat.decLe`. `shiftRight x (succ y) = shiftRight x y / 2`.
  - For variables the case split on `y ≤ x` is stuck on `Nat.ble y x`, so no single equation `go … (succ f) … ≡ (closed form)` holds by conversion.
- **Decision (D1):** check the step equations of the definitions for variables (W-DIV, G-DIV, W-MOD, G-MOD, M-0, M-1, S-0, S-1) plus a decision bridge that holds for every proposition (B-LE, B-LT: the field `decide` of `Nat.decLe`/`Nat.decLt` is `Nat.ble`; D-T, D-F, I-T, I-F: `dite` and `ite` on a constructor application take the branch). The soundness argument evaluates a decision on numerals by structure eta, B-LE and the lemma for `ble`, and then inducts on the fuel (SPECIFICATION.md §5.3, doc/proofs/O-LIT.md §3). Each term is built by checked typing rules (NATOP-TERM), so a forged constant gives "not validated", never an error. Changes from the first draft of D1: (1) the wrappers are stated by their definition through `Nat.decLt` and B-LT, not as `div x (succ y) ≡ go (succ y) (Nat.zero_lt_succ y) …`, because `Nat.zero_lt_succ` is declared after `Nat.mod` in Init.Prelude and is missing from other exports; (2) B-LE uses the projection, not `Decidable.decide`, so that eta applies without the value of `Decidable.decide`; (3) the type premises (`x < f + 1` against `x < succ f`, `x - y` against `Nat.sub x y`, `c` against `Bool.Reflects true c`) are checked by conversion while the terms are built, instead of separate type-bridge equations.
- **Alternatives:**
  - D2, a shape check: compare the values of `Nat.div`, `Nat.div.go`, `Nat.modCore`, … with the expected Init.Prelude terms. Rejected: it is brittle (any change of elaboration, auxiliary names such as `Nat.div.go._f` or matchers breaks it), it ties the kernel to one Lean version, and it still needs the same mathematical argument to say why the expected terms compute division. Equations checked by conversion accept every definition that has the same steps.
  - D3, a generic fuel fixpoint rule: validate any function defined by structural recursion on a fuel bounded by an argument, as a schema. Deferred: it would also cover `WellFounded.Nat.fix` (gcd, land, lor, xor), but it is a new meta-theorem about a class of definitions, with more trusted code than the three operations need now.
- **Consequences:**
  - On Init.Prelude in export order, `Nat.div` and `Nat.mod` are validated; `Nat.shiftRight` (Init.Data.Nat.Bitwise.Basic) is validated in exports that contain it. Arena `bugs/nat-shift-huge`: UNKNOWN (11 s) → ACCEPTED (0.05 s) in mode `validated`.
  - `gcd`, `land`, `lor` and `xor` stayed unvalidated here. They use `WellFounded.Nat.fix`, which recurses by `Nat.rec` on a fuel (decoded from arena `perf/loop-unfolded-once`). ADR-027 validates them with the same design (D1) on the step of `WellFounded.Nat.fix.go`, not with D3.
  - `make tcb-size`: `literal.lisp` 354 → 535 code lines, trusted total 4127 → 4309 (+182, with one export line in `package.lisp`). The equations run once per operation, when it is declared.
  - Measured (CLI, mode `validated`, the test fixture plus one theorem): `Nat.div (2^64 − 1) 7 = 2635249153387078802` and `Nat.mod (2^64 − 1) 7 = 1` were UNKNOWN (heap limit or fuel, about 13 s and 3.4 GB) and are ACCEPTED in 0.09 s; in mode `assume` the first no longer reports `ext:Nat.div`.
  - Before the KC port, CL and KC differed on these operations: on a theorem `Nat.div 1000 7 = 142` over the fixture, mode `assume` gave no extension on the CL engine and `ext:Nat.div` on `--engine kc`, and `--certify` reported a certification difference (exit 3); no differential input computed with a real `div` or `mod`. Since the port both engines validate the three operations and `--certify` succeeds. The differential suite now computes with them: the fixture `natop/prelude-div-mod-thms.ndjson`, and the natop inputs of test-literal.lisp (forgeries, dependency splits) replayed in the three modes with probe theorems (`kc-kernel-natop-corpus-agrees`).
  - KC port: `make tcb-size`: `kernel/literal.kc` 334 → 572 code lines, `kernel/*.kc` 3055 → 3293 (+238). A fresh variable of the builder is pushed onto the scope (`with-local`, `t-lam`), because KC variables are de Bruijn levels of the context; every term is built and compared in a scope that declares its variables. KC cannot catch an abort, so the builder discipline is what keeps a forged environment from aborting the check.
  - Arena `perf/gf3-matrix-product` in mode `validated` now computes further (div and mod accelerate, xor and land unfold) and ends in a heap exhaustion inside SBCL's collector (R-RES-2: the supervisor reports UNKNOWN) instead of the heap-limit UNKNOWN. Not a soundness issue; the heap budget (ADR-021) does not stop a single large bignum step. Fixed by ADR-026: it is now UNKNOWN [resource] (fuel) in 0.2 s.

### ADR-026 Literal steps charge fuel by the size of their numbers

- **Status:** Accepted (2026-12-02). Resource control only (ADR-008).
- **Context:** Each literal step (R-NATOP, the succ folding and C-NATLIT expansion) cost one unit of fuel whatever the size of its numbers. After ADR-025, a declaration of arena `perf/gf3-matrix-product` loops on literals of about 600 000 bits: tens of thousands of C-NATLIT expansions (`natLit n ≡ Nat.succ (natLit (n-1))`, in R-IOTA or in conversion), each of which builds a fresh 75 KB bignum, plus `Nat.beq n 0`. The allocation of one unit of fuel was unbounded, so the default fuel (10⁷) allowed about 750 GB of allocation; the live heap reached the cap of the heap guard (ADR-021), and SBCL's copying collector then exhausted the heap (fatal; exit 3 through the supervisor, R-RES-2). ADR-021 records that other cap ratios also crash on this input, so the ratios are not the fix.
- **Decision:** a literal step costs max(1, ⌈L/64⌉) units, L the bit length of its largest number (SPEC §5.3, Fuel cost): `tick-units` and `bits-words` in `reduce.lisp`; `natop-cost` (the result length is estimated from the bit lengths, as for the size guard, before computing) and the charges in `nat-lit-expand`, `%nat-lit-vs-p` and the succ folding in `literal.lisp`. Numbers below 2⁶⁴ cost 1, as before (the succ folding of n ≥ 2⁶³ costs 2, because its result may need 65 bits), so ordinary inputs (Init) use essentially the same fuel; arena `init-prelude` and the natop fixtures are unchanged.
- **Cost model:** allocation is proportional to the result (sub, div, mod, the folding and the expansion build one new number); the time of add, sub, comparisons and bitwise operations is linear in the operands; mul, div, mod and pow are superlinear but bounded by the size guard (B = 2²² bits). One unit per word of the largest number covers both the linear time and the allocation. Literal equality (`=`) and the hash of a new literal are linear in time and allocate nothing; they are not charged.
- **Soundness argument:** fuel only turns a verdict into UNKNOWN [resource] (R-T-1); a charge never changes a result.
- **KC kernel:** not changed. KC fuel counts KC calls, and the KC arithmetic primitives are not charged by size, so KC presumably has the same property. The differential tests compare only verdicts that are not resource verdicts; `kc-kernel-natop-corpus-agrees` excludes 13 resource verdicts before and after this change. On gf3, `--certify` times out (the reference interpreter alone needs more than 60 s for arena `init-prelude`) without a crash.
- **Cost:** `make tcb-size`: `literal.lisp` 535 → 550, `reduce.lisp` 392 → 403, trusted total 4309 → 4335 (+26).
- **Tests:** `r-res-3-natop-charges-literal-size`, `r-res-3-iota-expansion-charges-literal-size`, `r-res-3-conversion-expansion-charges-literal-size`, `r-res-3-succ-folding-charges-literal-size`. Mutants: `natop-res-3-size-not-charged`, `res-3-expand-size-not-charged`, `res-3-conv-expand-size-not-charged`, `res-3-succ-fold-size-not-charged`, `res-3-tick-units-one`.

### ADR-027 Validate gcd, land, lor and xor by the step of WellFounded.Nat.fix.go

- **Status:** Accepted 2026-12-02. CL kernel implemented (`src/kernel/literal.lisp`: `natop-fuel-equations`, `%fix-parts`, `%t-app-inversion`). KC port done 2026-12-02 (`kernel/literal.kc`: `fix-equation-holds?`, `fix-parts`, `t-app-inversion`, `checked-value`); the two kernels validate the same sets (see Consequences).
- **Context:**
  - After ADR-025, `Nat.gcd`, `Nat.land`, `Nat.lor` and `Nat.xor` were the only operations of R-NATOP that NATOP-VALID did not validate. In mode `validated` they unfold; since `div` and `mod` accelerate, the unfolding is cheap for a few thousand steps (gcd of 2^64-size numbers, xor of 4000-bit numbers: ACCEPTED in under 1 s), but gcd of consecutive Fibonacci numbers F(30001), F(30000) and xor of 30000-bit numbers were UNKNOWN [resource]. In mode `assume`, arena `perf/loop-unfolded-once` reported `ext:Nat.gcd` (9 declarations) and `ext:Nat.land` (41).
  - v4.36.0 compiles them by well-founded recursion: `Nat.gcd x y = Nat.gcd._unary ⟨x, y⟩` and `Nat.bitwise f x y = Nat.bitwise._unary f ⟨x, y⟩` (a `PSigma` pair), and `_unary` is `WellFounded.Nat.fix.{1,1} α C h F` with anonymous terms h (the measure: the first component) and F (the step). `fix α C h F a = go (eager (h a + 1)) a _`, and `go` recurses by `Nat.rec` on the fuel: `go (succ k) a p = F a (λ b hb. go k b _)`, `go 0 = False.elim`. `eager n = ite (Nat.beq n n = true) _ n n`, so that the fuel is evaluated before the recursion. `Nat.land = Nat.bitwise Bool.and`, `lor` uses `Bool.or`, `xor` uses `bne` over `instDecidableEqBool`.
  - A research prototype (2026-12-02) checked the candidate equations by conversion on a v4.36.0 export with every acceleration off. The naive equation `gcd (succ x) y ≡ gcd (y % succ x) (succ x)` does not hold: its two sides start `go` with different fuel. `eager x ≡ x` does not hold: the `ite` is stuck on `Nat.beq x x`. The step of `go` on the fuel `succ f`, the wrapper with the fuel `eager (succ x)` and the definition of `eager` hold.
- **Decision (D1 again):** check the steps of the definitions for variables, as ADR-025 does for `Nat.div.go` (SPECIFICATION.md §7.3 NATOP-GCD, NATOP-BW): W-FIX (the wrapper), G-GCD or G-BW (one step of `go` on `succ f`), E-DEF (the definition of `eager`), the decision bridges B-EQN (`Nat.decEq` decides by `Nat.beq`) and B-EQB (`Bool.decEq b true` decides by b) plus D-T, D-F and I-T of ADR-025, and for bitwise the truth table R-BW of the Boolean function, read from the Lisp function of the operation. Dependencies: gcd needs `beq` and `mod` validated; land, lor and xor need `beq`, `mod`, `div` and `add`. The soundness argument inducts on the fuel with the invariant "fuel > first component", which only uses literal arithmetic (SPECIFICATION.md §5.3, doc/proofs/O-LIT.md §3).
  - **The extraction step.** h and F have no names. FIX-PARTS reads them from the value of the helper (`Nat.gcd._unary`; `Nat.bitwise._unary` applied to `fn`, which is read from the value `Nat.bitwise fn` of the operation). The value must be `WellFounded.Nat.fix.{u,v}` applied to exactly four arguments; each argument gets the domain of the type of `fix` at that position as its type (T-APP inversion: the value of a checked declaration is well typed). The extraction is not trusted for what the parts compute: they only build the terms of W-FIX and the step equation, and both are checked by conversion. A helper with other parts can only make an equation fail. What the extraction must get right is the typing of the parts, so it checks the head constant, the number of arguments, the Π of each domain, the λ and the type of its binder (for bitwise), and a declaration without a value; every other shape gives NIL ("not validated"), never a signal. It also requires that the helper (and the operation, for `fn`) was checked with no assumed extension: in mode `assume` the typing premises of a value checked with `ext:Nat.<op>` hold only modulo that extension, and a validated flag reports none, so it must not rest on them (`%checked-value`; test `r-lit-8-helper-with-extension-is-not-validated`, mutant `natop-fix-parts-ignores-extensions`).
  - **The natLit rule.** The constants 0, 1 and 2 in the equations are literals, not `OfNat.ofNat Nat n (instOfNatNat n)`. The definitions use `OfNat.ofNat`; an equation that also used it would contain a forged `instOfNatNat` on both sides, and the forgery would cancel (test `r-lit-8-ofnat-forgery-is-not-validated`, mutant `natop-bw-ofnat-constants`). The 0 is also pinned by B-LT of `div` (ADR-025), which uses `OfNat.ofNat 0`; 1 and 2 are not pinned elsewhere.
  - **Proof terms.** The proofs that `go` takes are terms, built by NATOP-TERM from public lemmas of the dependency cone: `fix._proof_2 α h ⟨x, y⟩` in W-FIX, and `fix._proof_1 α h f ⟨x, y⟩ p ⟨a, b⟩ lemma` with `lemma = Nat.mod_lt y x (Nat.zero_lt_of_ne_zero x hn)` (gcd) or `Nat.bitwise_rec_lemma x hn` (bitwise) in the recursive calls; p, the proof that the step receives, is a hypothesis of the step equation. So every closed instance of an equation has closed proof terms, and no fresh proof variable must be instantiated by an argument outside the kernel. Only the types of the lemmas matter (test `r-lit-8-proof-lemmas-as-axioms-validate`). The private lemmas that the definitions use (`Nat.gcd._unary._proof_1`, …) are not named.
- **Alternatives:**
  - Fresh proof variables q for the proofs of the recursive calls (the prototype's form; the equations hold by proof irrelevance). Rejected: the argument would then need a closed inhabitant of the type of q at each instance, which the kernel has not checked; or a strengthening lemma for propositional hypotheses, which is a new meta-theorem. The terms built from the lemmas cost three constant names.
  - Naming the steps instead of extracting them: there is no name for h and F (they are λ-terms inside `_unary`); a match on the expected terms is D2 of ADR-025 (brittle, Lean-version specific).
  - D3, a generic rule for `WellFounded.Nat.fix`: validate a schema "fix with a measure bounded by an argument" once. Deferred again: it is a meta-theorem about a class of definitions, with more trusted code than four operations need. The four step equations share `w-fix`, `g-fix` and the bridges, so a later D3 can start from them.
  - Equations about `fix` or about the operation itself instead of `go` (`gcd (succ x) y ≡ gcd (y % succ x) (succ x)`): they would need `go k b ≡ go k′ b` for different fuels, which does not hold by conversion for variables (the prototype's negative result above).
- **Consequences:**
  - On the fixture `natop/prelude-gcd-bitwise` (the cone of the four operations in arena `perf/loop-unfolded-once` and `perf/gf3-matrix-product`, 342 declarations), `Nat.gcd`, `Nat.land`, `Nat.lor` and `Nat.xor` are validated. Measured with the CLI (fixture plus one theorem, mode `validated`): the Fibonacci gcd and the 30000-bit xor above, UNKNOWN [resource] in 0.7 s → ACCEPTED in 0.13–0.17 s. Arena `perf/loop-unfolded-once`: ACCEPTED before and after (0.6 s); in mode `assume` it no longer reports `ext:Nat.gcd` or `ext:Nat.land`. Arena `perf/gf3-matrix-product`: UNKNOWN [resource] (fuel, in `Gf3Bench.big._proof_1_1`) before and after, 0.2 s → 0.4 s.
  - Each validation checks 8 (gcd) or 12 (bitwise) equations once, when the operation is declared.
  - `make tcb-size`: `literal.lisp` 550 → 669 code lines, trusted total 4335 → 4454 (+119). KC unchanged.
  - KC: before the port, `--engine kc` and `--certify` differed from the CL kernel on inputs that compute with these operations on literals. Measured on the fixture plus one theorem: `Nat.gcd 12 18 = 6` and the 2^64-size gcd are ACCEPTED by both engines in mode `validated` (KC unfolds, 1.2 s), but in mode `assume` KC reports `ext:Nat.gcd` where CL reports none, and `--certify` fails (exit 3, "CERTIFICATION FAILED (1 differences)" on the theorem; both report ACCEPTED, so the difference is presumably its extension set). `Nat.xor` of two 4000-bit numbers: CL ACCEPTED in 0.1 s, KC UNKNOWN [resource] after 583 s. The differential tests did not cover these inputs: the fixture had no theorems, and `kc-kernel-natop-corpus-agrees` recorded only the tests `literal-natop-*` and `r-lit-7-*`.
  - KC port (2026-12-02): `kernel/literal.kc` checks the same equations with the same dependencies, built by the checked-term builder, so a forged environment gives "not validated", never an abort. FIX-PARTS is `fix-parts` and `t-app-inversion`; the guard of `%checked-value` is `checked-value`: a KC constant carries one assumption list of axioms and extension IDs (kernel/encoding.md §5), and the helper's value is used only if that list has no `(Ext op)` (axioms are allowed, as in CL). The equations are checked one at a time (W-FIX and the step each read the parts again; the cost differs, not the flag). FIX-PARTS in both kernels requires exactly the two levels of `fix.{u,v}` (W-FIX and the step build `fix._proof_1`/`_proof_2` at u). Before this check, CL built those lemmas with a NIL level when `fix` and `fix.go` had no levels, and the operation got UNKNOWN [internal] instead of "not validated" (test `r-lit-8-fix-without-two-levels-is-not-validated`, replayed on KC; mutants `natop-fix-parts-level-count`, `kc-natop-fix-parts-level-count`). Differential coverage: `kc-kernel-natop-corpus-agrees` now records `literal-gcd-bitwise-*` and `r-lit-8-*` too (17 inputs on `prelude-gcd-bitwise`, with probe theorems for gcd, land, lor and xor), `kc-kernel-natop-fix-parts-and-equations` (white box), and the fixture `natop/prelude-gcd-bitwise-thms` (theorems that compute with the four operations) in `kc-kernel-export-fixtures-agree` on the reference interpreter. 24 mutants `kc-natop-fix-*`, `kc-natop-gcd-*`, `kc-natop-bw-*`, all killed (`kc-natop-bw-rows-ignore-op` in about 100 s since the recorded theorems of the real prelude get the fuel `*gcd-bw-theorem-fuel*`: a KC kernel that does not validate lor and xor unfolds the 30000-bit xor, which with the default fuel took many minutes). `make tcb-size`: `kernel/literal.kc` 572 → 736 code lines, `kernel/*.kc` 3293 → 3457 (+164).
  - Test time: `make test` 107 s → 148 s. The new tests take about 2 s; the rest is the 789 KB fixture in the suites that run every export fixture on the KC engines (`kc-reader-*` about +26 s, mostly the reference interpreter; `kc-kernel-export-fixtures-agree` +8 s). With the KC port: 123 to 136 s in five runs (147 s measured on the same machine before it; the 115 s target was not reached: the gcd and bitwise inputs of the natop corpus cost 26 s of KC replay). The four natop fixtures (300 to 800 KB, Init cones) no longer run in `kc-reader-verdicts-agree` and `kc-reader-certify-fixtures`, and are read on the compiled engine only in `kc-reader-fixtures-agree` (their record kinds are those of the other Lean exports; `make kc-reader-diff` reads the arena files up to 1 MB on the reference interpreter); a fixture that is a byte prefix of its `-thms` variant is skipped where the variant runs; in `kc-kernel-export-fixtures-agree` the natop fixtures run on the reference interpreter only, because `kc-kernel-natop-corpus-agrees` replays the same preludes on the compiled engine. The extended natop corpus costs +26 s (the gcd prelude is 2.4 s of KC time per replay).

### ADR-028 Lazy delta folds an open side only when the other side is stuck

- **Status:** Accepted (2026-12-03). Strategy only: no rule is added, removed or changed. Both kernels.
- **Context:** Full `Init` in mode `validated` declined 5 declarations of `Init.Data.Range.Polymorphic.SInt` (`Int16/32/64.instRxcHasSize_eq`, `Int32/64.instRxiHasSize_eq`; 16 more by dependency). The proofs (by `simp`) end in a conversion between two open terms that differ only in `16` against `Nat.succ 15` (or 32, 64) under `BitVec.toNat`, for example `Nat.sub (toNat 16 (rotate 16 (toBitVec hi)) + 1) …` against the same term with `Nat.succ 15`. Before each delta step, lazy delta tried R-NATOP on both sides. `nat-reduce` puts the arguments of `Nat.sub` in whnf to find literals; on these open terms that whnf unfolds the BitVec arithmetic, and iota expands the literal 65536 (2^32, 2^64 for Int32, Int64) one `Nat.succ` at a time. Measured on a slice: the whnf of one argument used 2 to 4 × 10⁶ fuel and found no literal; Int16 exhausted the fuel, Int32 and Int64 the heap or the depth. The reference kernel (v4.36.0, `lazy_delta_reduction`) tries `reduce_nat` there only when both sides have no free variable, or under `eagerReduce`.
- **Experiments:**
  1. Lean's guard alone (no folding of open terms in lazy delta): the 5 are ACCEPTED in about 1 s each, but `Init.Data.Char.Ordinal` declines `Char.ofOrdinal_ordinal._proof_1_5` and `Char.succ?._proof_7`: these are ADR-022's regression. Their omega certificates compare `Nat.beq 4294967296 (…let-bound p…)` with `Bool.true`; Lean folds them only because the argument is `eagerReduce _ _`, which sets its eager mode in T-APP. This kernel has no eager mode.
  2. Argument congruence first when both sides apply the same Nat operation: Int16 passes, Int32 and Int64 do not (one side reaches `Nat.sub` while the other side is still `Rxc.HasSize.size …`).
- **Decision:** in lazy delta, `nat-reduce` is tried on a side when the side has no free variable, or when the other side cannot unfold by delta (`%nat-fold-now-p` in `defeq.lisp`, `nat-step-now` in `kernel/defeq.kc`). While the other side can unfold, delta and congruence go first; when it is stuck (a constructor such as `Bool.true`, a literal, a variable), the open side folds as before. `whnf` is not changed.
- **Soundness argument:** the change only decides whether a reduction step (R-NATOP, the succ folding) is tried before a delta step. Each branch still returns T only through its own rule (C-RED, C-APP, …), so the change affects cost and completeness, never soundness. No new trusted assumption.
- **Consequences:**
  - Full `Init`, mode `validated`: 58,547 ACCEPTED, 0 REJECTED, 0 UNKNOWN (before: 58,526 / 0 / 21), 127 s (before 208 s).
  - `Init.Data.Char.Ordinal` (the ADR-022 regression) stays ACCEPTED in modes `validated` and `assume`.
  - The two kernels keep the same strategy. `--engine kc` could not reach the SInt declarations then: it ended in a control-stack exhaustion (the missing C-CONST branch of ADR-017 in KC, fixed by WP-KC-INIT).
  - Test: `kc-kernel-lazy-delta-open-natop-order` (both kernels, fuel 200 000: the SInt shape, a closed fold, and the ADR-022 shape where the other side is a literal). Mutants: `lazy-delta-folds-open-terms-early`, `lazy-delta-never-folds-open-terms` and their `kc-` versions.
- **Alternative not taken:** Lean's guard plus an eager mode for `eagerReduce _ _` arguments in T-APP. It is closer to the reference kernel but special-cases a constant name in a typing rule, and KC would need the mode in its scope (and its memo keys, `kernel/encoding.md`). The rule above gives the same results on Init without it.

### ADR-029 S-2 memo bound of 2 000 000 entries (KC, WP-KC-INIT)

- **Status:** Accepted (2026-12-03, approved by the user).
- **Context:** On full `Init`, after the C-CONST fix (ADR-017 in KC), `--engine kc` gave OutOfFuel (10^9 KC steps, about 8 min) on `ByteArray.utf8DecodeChar?_utf8EncodeChar_append`, and 22 more declarations by dependency in the first 15 000. The CL kernel needs 1 to 3 × 10^6 ticks there, and more than 10^7 without its reduction cache (`--no-whnf-cache`). The S-2 memo table (calculus.md C-13) was emptied at 500 000 entries; this declaration fills it many times, so `whnf`, `infer` and `instantiate-at` recompute what they had stored. With 10 times the fuel the compiled engine did not finish in 40 min.
- **Measured** (prefix of `Init` up to that declaration, 4393 declarations, compiled engine; the two first runs concurrent, so their times are noisy): memo bound 500 000: OutOfFuel; 2 000 000: ACCEPTED, 763 s, 2.9 GB RSS; 10 000 000: ACCEPTED, 509 s, 3.8 GB; 10 000 000 with the info bound also raised to 20 000 000: 377 s, 7.3 GB.
- **Decision:** the memo bound is 2 000 000 entries in `kc/ref/interp.lisp` (`*memo-limit*`, also used by the compiled path) and `kc/ref/interp.py` (`MEMO_LIMIT`). The info bound stays 2 000 000.
- **Soundness argument:** S-2 is invisible to values (C-13): a hit returns the value that the body computed for an equal argument tuple, and an abort is never stored. The bound only decides when the table is emptied. It changes fuel use (a hit skips the body), so it changes which declarations end as UNKNOWN [resource], never an ACCEPTED or REJECTED verdict. The three paths keep the same bound, so `make kc-diff` still compares fuel exactly. No new trusted assumption.
- **Consequences:** more memory per declaration (the table lives for one run, R-KC-4). The compiled engine has no heap guard of its own, so a larger table can turn an OutOfFuel into a heap exhaustion (exit 3 for the whole file) on some input; the full-`Init` run below is the measurement.
- **Limits:** the bound does not rescue every declaration. `String.utf8EncodeChar_lt_utf8EncodeChar_of_utf8Size_lt` (`Init.Data.String.Lemmas.Decode`) is OutOfFuel with the bound 2 000 000 (about 25 min) and had no verdict after 45 min with 10 000 000 (full `Init` run with 10 000 000: the first 11 294 declarations ACCEPTED in about 70 min, 4.2 GB RSS, then stopped). The CL kernel accepts it within 3 × 10^5 ticks, also with either cache off (not with all three of `--no-hints`, `--no-whnf-cache`, `--no-infer-cache`). That is the KC step cost (doc/CHECKPOINT.md, WP-KC-INIT), not the memo bound.
- **Alternative not taken:** raise `*kc-fuel-per-cl-tick*`. It does not help here (10 times the fuel did not finish), and it is a trust-policy parameter.

### ADR-030 S-1 and S-2 of the compiled path in their own file (KC, WP-KC-MEMO)

- **Status:** Accepted (2026-12-03, approved by the user). Untrusted code only: `kc/strategy.lisp` (new) and `kc/compile.lisp`. The interpreters and `kernel/*.kc` are unchanged.
- **Context:** The compiled path used the strategy functions of `kc/ref/interp.lisp` part (g): an EQ hash table from each node to its (hash closure-flag) list, a structural-hash table for hash-consing, and one memo table keyed by hash with `kc-equal` on each candidate. A profile of the compiled engine on full-`Init` declarations (WP-KC-INIT) put about 85 % of the samples in that machinery (`memo-find` 64 % inclusive, `kc-equal` 39 %, `info` 32 %, `gethash` self 26 %); the kernel bodies took less than 5 %. Part (g) is written for auditability (50 lines, C-12), not for speed, and an EQ table keyed by address must be rehashed after a garbage collection moves its keys.
- **Decision:** the compiled path implements S-1 and S-2 itself, with the observable behaviour that C-13 fixes:
  - Inside a run a constructed value is `#(C v1..vk INFO TWIN)`: INFO is 2 × hash + closure bit, computed from the fields when the node is built; TWIN is the exported form. The fields keep their positions, so the compiled pattern matching is unchanged.
  - S-1: one open-addressing table of canonical nodes (constructor and EQL fields), emptied at 1 000 000 entries. A construction looks the node up before it allocates one. Equality (`equal`, memo keys) is EQ, else different INFO means different, else a structural comparison with a work list. Hash-consing is best effort, so no result depends on it.
  - S-2: one open-addressing table per `define-memo` function, keyed by the argument (one parameter) or the argument list. One store counter for all tables; all are emptied at the start of a run and before a store when the counter has reached `*memo-limit*` (the variable of interp.lisp). Arguments with a closure are not looked up. A body that aborts stores nothing.
  - `kc-compiled-run` imports its arguments and exports its result (and an abort payload), so outside a run every value has the representation of interp.lisp: the driver, the printer and the tests see no change. Both directions cost O(new nodes): an exported node keeps its twin, and the twins near the root of a result are found again when the driver passes them back (the KC environment of the next declaration). `kc-compiled-run` also returns the fuel used as a second value.
- **Soundness argument:** none needed for `--certify`, which re-checks on a reference interpreter. For the uncertified `--engine kc`: values are unchanged because S-1 only returns a node with the same constructor and EQL fields, and a memo hit returns the value stored for a structurally equal argument tuple. Fuel is unchanged because the memo hit/miss decisions and the store counter are the ones of C-13; the S-1 bound and the hash function only change time. Tests: `kc-compiled-memo-agrees` (random calls, memo bounds down to 1, S-1 bounds down to 1 on the compiled path and info bounds down to 10 on the reference: exact fuel equality, F gives the result and F-1 gives OutOfFuel on both paths), `kc-compiled-memo-store-after-clear`, `kc-compiled-values-cross-the-boundary`, and `kc/test/programs/memo.kc` in `make kc-diff` (exact fuel boundaries on all three paths); mutants `kc-strategy-*`.
- **Consequences:** the compiled engine is about 4 to 5 times faster on the WP-KC-INIT inputs, with the same fuel per declaration (doc/CHECKPOINT.md, WP-KC-MEMO). An exported value is held twice (internal node and twin) while both are live, for example the KC environment: RSS rose from 2.7 to 3.4 GB on the 2,905-declaration input. C-13 now says "the same observable behaviour" instead of "in the same way".
- **Alternative not taken:** full hash-consing (equality by EQ alone). It needs a table that is never emptied in a run, so memory grows with every node built, and any construction site that misses the table would silently turn a hit into a miss.

### ADR-032 R-IOTA-K before the whnf of the major premise (WP-STD)

(ADR-031 is the parked cheap-projection proposal on branch `wp-cheapproj`.)

- **Status:** Accepted (2026-12-05, merged with WP-STD by the user's decision). Strategy only: no rule is added, removed or changed. Both kernels.
- **Context:** `leanexport Std` (v4.36.0) gave 21 UNKNOWN [resource] roots in `Std.Time` (heap limit, depth limit; 170 more declarations by dependency), all `_proof_1` of a unit conversion such as `Std.Time.Nanosecond.Offset.ofHours`: `by decide +kernel` on a `Rat` equation with `3600000000000`. Under an `Eq.rec` (K-like) the major premise is a proof built by `Nat.eq_of_beq_eq_true`, structural recursion on `Nat`. Our iota put the major premise in whnf first and tried R-IOTA-K after, so it evaluated that proof: `Nat.rec` on 10^9 and more, one `Nat.succ` per step. The reference kernel (v4.36.0 `inductive.h`, `inductive_reduce_rec`) calls `to_cnstr_when_K` on the major premise as it is, and only then `whnf`: K replaces the proof by `Eq.refl a` from its type, and the proof is never evaluated.
- **Decision:** in `iota-reduce` (`reduce.lisp`) and `iota-step` (`kernel/reduce.kc`), R-IOTA-K is tried on the major premise before its whnf; then the whnf, the literal expansion (C-NATLIT, C-STRLIT) and R-IOTA-ETA as before. If K does not apply, the major premise is unchanged and is put in whnf as before.
- **Soundness argument:** R-IOTA-K is unchanged: it builds `c ps` from the whnf of the type of the major premise and replaces the premise only if `type(c ps) ≡ type(m)`, indices included (R-K-5). The major premise m and its whnf have convertible types, so the check decides the same question on either; only the cost differs. The change only orders two steps of one reduction, so it affects cost and completeness, never soundness. No new trusted assumption.
- **Consequences:**
  - Std, CL kernel: 96,411 ACCEPTED, 0 REJECTED, 216 UNKNOWN (before: 96,220 / 0 / 407), 4 min 37 s and 5.1 GB (before: 10 min 49 s, 8.0 GB; both on a partly loaded machine). The 21 `Std.Time` roots are ACCEPTED; the closure of `ofHours._proof_1` (1,625 declarations) takes 1.7 s instead of a heap limit after 9 s. `--engine kc` on Std: before, heap exhaustion of the compiled engine at `ofHours._proof_1` (exit 3 after 13 min); after, 96,570 ACCEPTED, 0 REJECTED, 57 UNKNOWN (fuel), no decided disagreement with the CL kernel.
  - Test: `kc-kernel-iota-k-before-whnf` (CL, KC compiled, KC reference, fuel 20 000; a proof whose whnf runs `Nat.rec` on 1 000 000, and the R-K-5 case with a major premise of type `0 = 1`). Mutants `iota-k-after-whnf`, `kc-iota-k-after-whnf`.

### ADR-033 T-PROJ on recursive structures (WP-STD)

- **Status:** Accepted (2026-12-05, approved by the user). A change of a typing rule (trusted code). Both kernels.
- **Context:** `Mathlib.Algebra.Group.Defs` (with its imports: Lean, Lake, Batteries, Mathlib) gave 25 REJECTED: the projection functions of 8 structures whose block is recursive, for example `Lean.Language.SnapshotTree` (`children : Array SnapshotTree`), `Lean.Doc.Part`, `Lake.BuildTrace`, `Mathlib.Tactic.Translate.ArgReorder` (`argReorders : Array (Nat × ArgReorder)`). T-PROJ required a structure-like type (block not recursive, zero indices, one constructor). The reference kernel (v4.36.0 `type_checker.cpp:247-290`, `infer_proj`) requires only an inductive type with one constructor whose type has `nparams + nindices` arguments; it has no `isRec` test. It uses `is_non_rec_structure` only for the eta rules (`try_eta_struct_core`, `is_def_eq_unit_like`, `to_cnstr_when_structure`). Lean elaborates such structures with primitive projections, so every export that imports `Lean` has them. `leanexport Lean -- Lean.Language.SnapshotTree.element` reproduces it with the toolchain alone.
- **Decision:** T-PROJ requires a *projectable* type: an inductive type with zero indices and exactly one constructor (`projectable-val` in `env.lisp`, `projectable?` in `kernel/env.kc`). The block may be recursive, directly, mutually or nested. Structure-like (C-ETA-STRUCT, C-UNIT, R-IOTA-ETA) is unchanged: projectable and not recursive. We keep zero indices, so we are stricter than the reference kernel on a one-constructor indexed family (no export needs it; a false REJECTED, never a false ACCEPTED).
- **Soundness argument:** [MATH] `proj S i e` is the i-th field of the only constructor, definable by the recursor of S with a motive that ignores the induction hypotheses (casesOn): `S.rec (fun _ => Fᵢ[…]) (fun b₀ … bₙ₋₁ _ih => bᵢ) e`. That definition needs neither non-recursion nor eta; recursion only adds induction hypotheses, which the minor premise ignores. The field types are those of the constructor instantiated with the parameters and the earlier projections, as before. The Prop restriction (R-PROP-1) is unchanged: data cannot be projected out of a proof, recursive or not. R-PROJ already reduced `proj S i (c ps bs)` for any S. The eta rules, whose soundness for recursive types is not covered here, keep their non-recursive condition. New risk: SOUNDNESS.md R-PROJ-1.
- **Consequences:** the 25 REJECTED of the Mathlib module are ACCEPTED (see doc/CHECKPOINT.md, WP-STD). Tests `r-proj-1-projections-out-of-recursive-structures` (direct, mutual and nested recursion; R-PROJ; no eta for a recursive block; the Prop restriction on a recursive proposition; still REJECTED for an indexed type and for two constructors), replayed on KC (compiled and reference) by `kc-kernel-m3-corpus-agrees`; `proj-typing` changed (`proj Inf 0` and `proj RB 0` were REJECTED and are now ACCEPTED). Mutants `projectable-allows-many-ctors`, `proj-needs-non-recursive` and their `kc-` versions; `structure-like-allows-recursion` (both kernels) is now killed by the eta cases.
- **Alternative not taken:** the reference condition with indices (`|args| = nparams + nindices`). It is sound by the same argument, but no input needs it.

### ADR-034 Default fuel 10^8 per declaration (WP-FUEL)

- **Status:** Accepted (2026-12-05, approved by the user). A resource bound (strategy, ADR-008); no typing rule changes. Both kernels.
- **Context:** WP-STD (doc/CHECKPOINT.md) found that every remaining UNKNOWN on Std and on the Mathlib runs was the fuel bound of 10^7 steps per declaration (`[resource] reduction fuel exhausted`), and each sampled root is ACCEPTED with `--fuel 100000000`: `Std.Tactic.BVDecide.BVExpr.bitblast.blastAdd.go._unary.eq_def` and `…mkOverflowBit.go._unary.eq_def` (closure, 82 s), `_private.Batteries.Data.Char.Basic.0.Char.any._proof_1` (24 s), and `HasFTaylorSeriesUpToOn` (Mathlib, closure of 14,662 declarations). The first 37 % of full Mathlib gave 215 such roots.
- **Decision:** `+default-fuel+` (`src/kernel/reduce.lisp`) is 10^8. The KC machine default (calculus.md C-9) is 10^10 = 10^8 × `*kc-fuel-per-cl-tick*` (100), in `kc/ref/interp.lisp` (`*default-fuel*`, also the default of the compiled path `kc-compiled-run`), `kc/ref/interp.py` and `kc/test/diff.py` (`make kc-diff` compares fuel exactly). The ratio of 100 KC steps per CL step is unchanged. Test `default-fuel-agrees-across-engines` checks the five places; mutants `default-fuel-*`.
- **Soundness argument:** fuel only bounds work. Exhaustion signals RESOURCE-EXHAUSTED (UNKNOWN), never "not equal" and never ACCEPTED (R-T-1), and no branch of `defeq-p` returns T because fuel ran out (§4). So more fuel can only turn an UNKNOWN [resource] into a decided verdict, which a run with unlimited fuel would also give; it never changes a decided verdict.
- **Consequences:** a check that does not terminate (an Arena `bad/` loop, a slow `good/` test) runs up to 10 times longer before UNKNOWN; the heap budget (ADR-021) and the depth limit are unchanged and may now stop such a check first. Measured in doc/CHECKPOINT.md (WP-FUEL).
- **Alternative not taken:** a per-input or adaptive fuel. The bound is a plain constant; `--fuel N` still overrides it.

### ADR-035 S-1 generations that keep the exported nodes (KC compiled path, WP-KC-STEP)

- **Status:** Accepted (2026-12-05). Untrusted code only: `kc/strategy.lisp` and `kc/compile.lisp`. The interpreters, `kernel/*.kc` and the driver are unchanged, and so is the fuel of every run.
- **Context:** on the BVDecide roots of Std (`bitblast.goCache._mutual.eq_def` and others, which run out of 10^10 KC steps) the compiled engine made about 1.2 × 10^6 KC steps per second, against 2 × 10^7 on other inputs. A profile put two thirds of the time in `cequal-nodes`, called from the memo key comparison, and most of that in its EQ hash table of visited pairs. Cause: the S-1 table (ADR-030) was emptied at 1 000 000 nodes. The KC environment is built over many runs, so its nodes come from earlier table generations; a term of the environment that a later run built again (an instantiated constant type, for example) became a new node, structurally equal but not EQ, and each memo hit on it compared two large terms field by field. With a table that is never emptied the same root ran 5.6 times faster, which confirmed the cause; that is not an option for whole modules (memory grows with every node built).
- **Decision:** (1) S-1 has three tables: the current generation, a kept table, and the previous generation. At the bound, the nodes of the current table that have a twin (exported nodes: part of a result that the driver holds, such as the environment, so keeping them costs table slots but no node memory) are added to the kept table, the current table becomes the previous generation, and an empty one starts. (2) A construction that misses the current table looks in the kept table, then in the previous generation, and moves an equal node from the previous generation into the current table. (3) A `define-memo` lookup compares the arguments with the stored key without building a key list; only a miss builds it (`memo-get-args-K`). (4) The fixnum cases of `+`, `-`, `<`, `=` are open-coded, and the fuel is a fixnum (a budget above `most-positive-fixnum`, more than 4 × 10^18 steps, is capped).
- **Soundness argument:** none needed for `--certify`. For `--engine kc`: S-1 still returns only a node with the requested constructor and EQL fields (a node of the previous generation is taken only after the same field comparison), and every equality test still falls back to a structural comparison, so values are unchanged. The memo hit/miss decisions and the store counter are those of C-13, so fuel is unchanged. Evidence: identical KC fuel per declaration between dev c7250cf and this tree on the closures of the three roots (13,378 declarations, 8.2 × 10^9 steps), `make kc-diff`, and the tests `kc-compiled-node-generations-transparent` (a `for-all` session in which earlier runs export trees and lists and later runs build them again or receive them back, S-1 bounds down to 1: exact fuel against the reference; the kept table is hit), `kc-compiled-node-generations`, `kc-compiled-memo-args-compare-every-argument`, `kc-compiled-memo-agrees`; mutants `kc-strategy-old-node-*`, `kc-strategy-exported-nodes-not-kept`, `kc-strategy-kept-node-not-compared`, `kc-strategy-memo-args-first-only`, `kc-prim-fixnum-*`, `kc-fuel-cap-too-low`.
- **Consequences:** measured in doc/CHECKPOINT.md (WP-KC-STEP). The kept table holds one word per slot (at most half full; the hash is read from the node) for every exported node while the process lives, and keeps alive exported nodes that the driver has dropped (for example the replaced paths of the environment tree): 0.4 to 0.7 million entries on the closures of the roots, about one per line of the export. Memory was the design constraint: a first version rebuilt one table with the kept nodes at every switch, and on full `Init` the copies (twice the table at each switch, every 10^6 new nodes) exhausted the 8 GiB heap after 20 minutes; a second version with a kept table of three-word slots exhausted it on Std after 84,768 declarations (87 min). The engine has no heap guard (ADR-029), so a heap exhaustion ends the run with UNKNOWN for the rest of the input.
- **Alternative not taken:** a weak hash table for S-1 (SBCL weak tables add work to every garbage collection, proportional to the table), and a larger bound alone (WP-KC-MEMO: 4 × 10^6 gave no gain, because the environment still spans many generations).

### ADR-036 KC judgment memo keys cut to the free variables of the term, and substitution that skips closed subterms

- **Status:** Accepted (2026-12-05, approved by the user). Proposed the same day in WP-KC-STEP; implemented in WP-KC-CTX (doc/CHECKPOINT.md): obligations O-STR-1 and O-SUB-3 (CORRECTNESS.md), risk R-KC-9 (SOUNDNESS.md). It changes `kernel/*.kc` (trusted) and the fuel of KC runs on all three paths.
- **Context:** after ADR-035 the three Std roots `bitblast.goCache._mutual.eq_def`, `blastAdd.go_denote_eq._unary` and `BVPred.bitblast.eq_1` are still OutOfFuel at 10^10 KC steps (`blastAdd` also at 3.8 × 10^10), where CL needs at most 3 × 10^6 ticks (doc/CHECKPOINT.md, WP-KC-STEP). An exact step count of the `goCache` root shows two structural differences from the CL kernel:
  1. `infer`, `whnf`, `whnf-core` and `defeq` are `define-memo` functions whose first argument is the scope `(Scope env uparams ctx)`, so a memo entry is found only in the same local context. Below a binder the context is longer, so a subterm is judged again in each deeper context. The CL kernel keys its caches by the term (ADR-018), and a free variable carries its own type, so a judgment on a subterm is found again under any deeper binder.
  2. `instantiate-at` walks every node of the body, also the subterms without a loose bound variable, and its memo key contains the substituted value, so instantiating the same body with another argument walks it all again. With change 1 alone, 86 % of the steps of the `goCache` root are `instantiate-at`. The CL kernel (like Lean's) returns such a subterm at once (its loose-bound-variable range is cached in the node) and charges no fuel for substitution.
- **Proposal:**
  1. `(infer s e) = (infer-in (scope-truncate s (fvar-bound e)) e)`, the same for `whnf`, `whnf-core` and `defeq` (with the larger bound of the two sides); the memo moves to the `-in` functions. `fvar-bound` (new `define-memo` walk, `kernel/expr.kc`) is 1 + the greatest free-variable level of the term, 0 if none; `scope-truncate` (`kernel/context.kc`) keeps the k oldest locals when k is below the depth, and otherwise returns the scope unchanged (so a term that breaks ENC-3 aborts as before).
  2. `(instantiate-at e v off)` returns e when `(bvars-below? e off)` (an existing `define-memo` walk whose key does not contain v); else as now.
- **Soundness argument (to be written as proof obligations):** (1) strengthening: with de Bruijn levels, the local of level j has a type (and value) that mentions only levels below j (ENC-3, `scope-push`); a judgment on e reads the context only through the free variables of e and, transitively, of their types and values, all below k = `fvar-bound e`; a fresh variable is created at the depth of the scope it is created in and abstracted before any function returns (O-SUB-2), so its level is not observable in a result. Hence E; Δ; Γ ⊢ J(e) iff E; Δ; Γ|k ⊢ J(e), with the same result. (2) If every loose bound variable of e is below off, e[v/off] = e and no index above off exists to lower (the contract of `instantiate-at`). Both are memo keys and a shortcut of one pure function; no typing, reduction or conversion rule changes.
- **Measured (scratch copy of this tree with both changes; compiled path, 8 GiB heap):** all three roots ACCEPTED: `goCache` in 1.4 × 10^8 KC steps (10 s), `blastAdd` in 1.1 × 10^7 (1 s), `BVPred` in 4.2 × 10^6 (0.3 s). Their closures, all ACCEPTED, take 80 s, 31 s and 69 s with the root (CL: 97 s, 42 s, 133 s); the declarations before the roots take 3.6 to 3.7 times fewer KC steps (for example 9.3 × 10^8 instead of 3.39 × 10^9 for `goCache`). Each change alone: change 1 decides `blastAdd` (1.7 × 10^7 steps) and `BVPred` (4.3 × 10^8) but not `goCache` (OutOfFuel at 10^10); change 2 alone decides only `BVPred` (3.0 × 10^9 steps). Two other trials did not decide `blastAdd`: a memo bound per table instead of one shared counter, and the empty context for closed terms only. With both changes and ADR-035, executable with 8 GiB heap: Std `--engine kc` ACCEPTED, all 96,627 declarations, in 22 min 34 s, 6.7 GB (this tree: 1 h 52 min, 57 UNKNOWN; CL: 9 min 27 s); full `Init` ACCEPTED, 58,547, in 12 min 42 s, 4.7 GB (this tree: 25 min 8 s); Arena `--engine kc` WRONG ACCEPT 0, 129 accept, 95 reject, 14 timeout (this tree in a comparable run: 125, 92, 2 error, 19 timeout), and the three Arena tests of the bug class that a context-dependent memo key could bring back (`bugs/open-term-cache-context`, `bugs/pi-closure-context`, `bugs/closure-level-subst`) are correct rejects; with change 1 only: WRONG ACCEPT 0, 126, 93, 19 timeout.
- **Consequences:** KC fuel changes on all three paths together, so `make kc-diff` stays exact (639 cases + 300 random, 0 failures). Trusted code: `kernel/*.kc` 3,503 → 3,524 code lines; certified path 4,426 → 4,447. Obligations CORRECTNESS.md O-STR-1 and O-SUB-3 (sketched, §4.1), risk SOUNDNESS.md R-KC-9, regression and cache-transparency tests `r-kc-9-*`, 18 mutants (all killed). Measured on the tree (doc/CHECKPOINT.md WP-KC-CTX, loaded machine): `Init --engine kc` ACCEPTED 58,547 in 13 min 40 s, 4.75 GB; Std `--engine kc` ACCEPTED 96,627 in 19 min 56 s, 6.36 GB, equal per declaration to CL; Arena `--engine kc` WRONG ACCEPT 0; `--certify` on the SnapshotTree closure 24 min instead of 69 min. Full `Init --certify` still does not finish in 3 h.

### ADR-037 Split only on the zero-relevant parameters of imax right arguments (WP-LEVELS)

- **Status:** Accepted (2026-12-07, approved by the user). Both kernels; a change of a trusted procedure (SPECIFICATION.md §3.3).
- **Context:** a full Mathlib run (CL, fuel 10^8) has 9 UNKNOWN roots "level comparison needs 18 (20, 24) case splits", for example `CategoryTheory.Limits.CatCospanTransformMorphism.whiskerLeft._proof_2` and `CatCospanTransform.associator._proof_2`. In each root the comparison that hit the limit is `X ≤ 0` with X an `imax` chain: `imax a1 (imax a2 … (imax an 0))` in 8 roots (the level of a proposition with n binders, equal to 0), a chain ending in `succ` in one (positive, so false). Step 1 of ADR-004 splits on every parameter that occurs anywhere in an `imax` right argument, so all 18 to 24 parameters are split, although every right argument is decided by syntax (here 0). Lean v4.36.0 decides these: `normalize` rebuilds each `imax` with `mk_imax`, which folds `imax u 0` to `0` and `imax u l` to `max u l` when `is_not_zero(l)` (src/kernel/level.cpp). Our procedure is not weaker in what it decides (it is complete); its split set is too large.
- **Decision:** step 1 splits only on the zero-relevant parameters (SPECIFICATION.md §3.3, zr) of every `imax` right argument, nested ones included. The test "definitely zero" becomes a three-valued zero status st ∈ {Z, P, U} (`%zero-status`, `zero-status`) that is defined for levels with parameters and does not depend on the order of the arguments of `max`. Step 2 removes an `imax` by st of its right argument; U there is an internal error (INVARIANT; KC abort `MatchFailure`). Steps 2 and 3, the split itself, the limit (16) and the resource verdict are unchanged.
- **Soundness argument:** (1) any split set is sound: each split is the existing bijection of valuations, so `a ≤ b` holds iff it holds in both branches, whatever parameters are chosen. (2) L-ZERO (st Z ⇒ value 0, st P ⇒ value ≥ 1, for every valuation) is a short induction on the syntax; it is the only fact step 2 uses to remove an `imax`. (3) If the split set were too small, step 2 meets st U and signals an internal error, never a guess. (4) L-ZR: replacing the zero-relevant parameters by `zero` or `succ p` decides st, so (3) does not happen (completeness is kept). The new split set is a subset of the old one, so no comparison needs more splits than before.
- **Alternatives:** raise the limit (2^24 branches over terms of about 1,500 symbols per comparison; the next module has more parameters); simplify `imax` bottom-up before splitting, as Lean's `mk_imax` does (the same effect on these inputs, but a second rewrite system to trust next to step 2); re-compute the split set after each split (fewer branches in some cases, more code).
- **Consequences:** trusted code `src/kernel/level.lisp` 155 → 175 code lines, `kernel/level.kc` 108 → 126 (certified path 4,447 → 4,465). The 9 roots are ACCEPTED on CL and `--engine kc` (closure `levels9.ndjson`, 1,178 declarations); the 9 limit-hitting comparisons need no split at all (old split sets 18 to 24); over the whole closure the largest split set is 3. Tests `r-lvl-1-*` (R-LVL-1), `level-zero-status-sound`, `level-split-set-agrees-with-full-split` (against the ADR-004 split and the brute-force oracle), `kc-level-split-set-agrees-with-cl-kernel`, `kc-level-undecided-imax-aborts`, `kc-level-zero-status-known-cases`; kc-diff cases in `kc/test/programs/level.kc`; 23 mutants `level-status-*`, `level-relevant-*`, `level-split-skips-nested-rhs`, `level-unknown-imax-guessed-zero` and their `kc-` twins. CORRECTNESS.md O-LVL-1 lists the new KC functions.

### ADR-038 The certified path at module scale: the JSON step per chunk, and kept S-1 data in the reference interpreter (WP-CERTIFY)

- **Status:** Accepted (2026-12-07, approved by the user). Implemented in WP-CERTIFY (doc/CHECKPOINT.md): it changes trusted code (`kc/ref/interp.lisp`, `src/shell/kc-driver.lisp`, which gains a new job, cutting the file into chunks of whole lines) without changing a rule, a value or the fuel of any run.
- **Context:** `check --engine kc --certify` did not finish on full `Init` (doc/CHECKPOINT.md, WP-KC-CTX): with an 8 GiB heap the reference re-read of the file (`kc-read-export` on the reference interpreter) exhausted the heap after 11 min; with 24 GiB the reference re-check passed the 3 h cap. Measured causes (WP-CERTIFY):
  1. Memory: the driver ran the JSON step (C-14) on the whole file before the first reader run, so the line values of every line were live at once. They take about 33 bytes per byte of input (0.17 GB for the 5.2 MB `ofHours` closure), so more than 11 GB for `Init` (348 MB).
  2. Time: part (g) emptied the S-1 tables `*INFO*` and `*HC*` together at 2 million entries. A value that the driver passes from run to run (the reader state, the KC environment) then lost its hash data, and the next run walked it again and `HC-VALUE` copied it node by node (R-KC-8). On the SnapshotTree closure (508,644 lines) the read made 254 million new nodes but 554 million INFO visits and 37 million copies; on `Init` the environment alone is far above the bound, so every run after a clear re-walks it.
  3. Constant factors of part (g): INFO was a two-cons list per node, `PARTS` copied each node twice, and `EVERY`/`SOME` on unknown sequences went through SBCL's generic `%MAP` (with a type parse at run time), about 13 % of the check phase.
- **Decision:**
  1. Driver: `kc-read-export` runs the JSON step on the bytes of one chunk of lines at a time (`kc-lines-end`: each chunk ends just after a byte 10 or at the end of the file). The JSON step splits at each byte 10 and drops only an empty last line, so the line values of the chunks, in order, are those of the whole file; each run gets the same arguments as before.
  2. `interp.lisp` part (g): a third S-1 table `*KEPT*` holds the INFO of every node of the value of each run (`KEEP`, called by `KC-RUN`); it is never emptied. INFO looks in `*INFO*`, then in `*KEPT*`; `HC-VALUE` takes a kept node as it is. INFO is one fixnum (the hash, or its LOGNOT when the node has a closure), computed in one pass over the fields.
  3. `interp.lisp`, other parts: loops instead of `FIND-IF`, `EVERY`, `SOME` and `DESTRUCTURING-BIND` on the hot paths, the two Bool nodes built once, and the integer primitives found by their source symbol instead of string comparisons.
- **Soundness argument:** (1) is the argument above (property test `kc-reader-chunked-json-step`; mutants `kc-read-chunk-ends-before-newline`, `kc-read-chunk-header-two-lines`, and the updated `kc-read-line-numbers-off`, `kc-read-driver-drops-last-chunk`). (2) and (3) change no value and no fuel: S-1 data is a function of the value (hash and closure flag), so a kept entry is the entry an equal fresh node gets; S-1 is invisible (C-13) and S-2, which decides fuel, is unchanged (same table, bound, counter and hit/miss rule). `make kc-diff` (exact values and fuel on the three paths) and the tests `kc-ref-s1-run-values-are-kept`, `kc-ref-kept-values-transparent` (cache transparency: runs that get earlier run values, S-1 bounds down to 1, tables emptied between runs, exact fuel against the compiled path), `kc-ref-hc-collision-keeps-node`; mutants `kc-ref-*`. The closure flag rests on a new fact: the code of an integer or a symbol (`SXHASH`) is never negative.
- **Consequences:** `*KEPT*` grows with every node of every run value while the process lives, also with nodes that the driver has dropped (old environment paths, the reader state after `read-items`); one EQ-table entry per node, keyed by address, so a garbage collection that moves kept nodes makes SBCL rehash the table (about 15 ns per entry per such collection, measured). Trusted code: part (g) stays at 50 lines; `interp.lisp` 427 → 433 code lines; `kc-driver.lisp` 245 → 266; certified path 4,447 → 4,474. Measurements: doc/CHECKPOINT.md (WP-CERTIFY).
- **Alternatives not taken:** a larger S-1 bound alone (bound 10^8 on `ofHours`, run while another profile ran: check 108 s with 52 s of GC and 14 GB RSS, against 44 s and 1.8 GB earlier on a quieter machine; the strong table keeps every intermediate node alive); SBCL weak tables for `*INFO*` and `*HC*` (2 lines; side by side on the SnapshotTree closure the read took 993 s instead of 486 s, with 277 s of GC instead of 46 s; the SBCL source says that weak tables are created synchronized, which may explain part of it, not measured); feeding the items of the compiled reader to the reference check (ADR-024 requires the reference run to read the file itself).

### ADR-039 Next steps for the reference interpreter's cost (proposals, not implemented)

- **Status:** Proposed (2026-12-07, WP-CERTIFY). Nothing here is implemented: each item changes the value representation, the trust boundary or the size budget of calculus.md §7, so it needs the user.
- **Context:** after ADR-038, full `Init --certify` is CERTIFIED in 4 h 46 min (load 15 to 16). The reference phase alone (harness, same load) is a read of 74 min (2.6 TB allocated) and a check of 2 h 53 min (8.1 TB allocated, 34 min of GC). Profiles of the check: the machine loop itself about 36 % of the samples, EQ and EQL hash lookups about 21 % (S-1 tables, the program table, S-2), `HC` 27 % and `MEMO-FIND` 17 % inclusive (profile of the `ofHours` check). `*KEPT*` is an EQ table keyed by address, so it is rehashed after a collection that moves its keys, and it never shrinks.
- **Proposals:**
  1. Keep INFO inside a node inside the reference interpreter, as the compiled path does (ADR-030): `#(C v1..vk INFO)`. It removes `*INFO*`, `*KEPT*` and their rehashing. Cost: every field access, the printer, the JSON step and the boundary (`kc-run` arguments and results, the driver, `kc-bridge.lisp`, the compiled path's import) must change, or a conversion at the boundary must be added; the representation of §1 values in the interp.lisp header changes. Trusted code; likely more than the §7 budget of part (g).
  2. A bound for `*KEPT*`: rebuild it from the values the driver still holds (environment tree, items) when it passes a size, with the driver passing those roots. Trusted interface change between the driver and part (g).
  3. A larger budget for part (g) (calculus.md §7: 50 lines) so that the remaining constant factors can be removed without compressing the code (for example the program lookup per GLOBAL step and the frame lists of the machine).
- **Expected effect:** not measured. Item 1 would remove most of the 21 % of hash lookups and part of the GC; item 2 only bounds memory (peak RSS was 7.4 GB on `Init`).

### ADR-040 Term tables: the caches compare their keys with `expr-equal` (WP-MATHLIB-FUEL)

- **Status:** Approved (2026-12-14). Originally proposed 2026-12-08 on branch `wp-mathlib-fuel`, merged to `dev`. It changes trusted code (`src/kernel/expr.lisp`, `defeq.lisp`, `reduce.lisp`, `infer.lisp`, `inductive.lisp`); no typing, reduction or conversion rule changes. CL kernel only (see "KC" below).
- **Context:** the full Mathlib run of WP-FUEL (CL, fuel 10^8) has 78 UNKNOWN roots `[resource] reduction fuel exhausted` (27 INFER-APP, 14 PROJ-REDUCE, 12 DELTA, 11 CONV-REDUCE, …), 0 REJECTED; Lean checks them quickly. Measured on the closure of `PresheafOfModules` (1,046 declarations; `lake env leanexport Mathlib -- PresheafOfModules`), with counters in a scratch harness: the root makes 24.27 × 10^6 conversion-cache misses, of which 24.06 × 10^6 (99.1 %) are pairs `expr-equal` to a pair computed earlier in the same declaration, and 53.4 × 10^6 inference-cache misses, of which 52.9 × 10^6 (98.9 %) are repeats; 4.4 × 10^6 delta steps, mostly abbreviations (`Functor.obj`, `RingCat.carrier`, `Ring.toSemiring`, …). The caches were keyed by EQ identity (ADR-007, ADR-018, ADR-020), and delta, beta and level instantiation build new nodes for the same term again and again, so the entries were almost never found. With `--fuel 10^9` the root stops at the heap limit after 1.2 × 10^8 steps (16 GiB build), so more fuel does not help. The KC kernel, whose memo compares arguments with `equal` (ADR-016), accepts the same closure in 2.2 s (`--engine kc`, dev build). The reference kernel keys its caches structurally (lean4 tag v4.36.0, `src/kernel/type_checker.h`, class `state`): `typedef expr_map<expr> infer_cache;`, `typedef lean::unordered_set<expr_pair, expr_pair_hash, expr_pair_eq> expr_pair_set;`, `infer_cache m_infer_type[2]; expr_map<expr> m_whnf_core; expr_map<expr> m_whnf; expr_pair_set m_success; expr_pair_set m_failure;` (comment: "the result of `is_def_eq` is a function of its two arguments, so both results can be cached"); `src/kernel/expr_maps.h`: `using expr_map = typename lean::unordered_map<expr, T, expr_hash, std::equal_to<expr>>;`, documented as "based on structural equality". The definition of `expr_pair_eq` was not read.
- **Decision:** `make-term-table` (expr.lisp) makes an SBCL hash table with the test `expr-equal` and the hash `expr-hash` (`sb-ext:define-hash-table-test`). The conversion cache (outer table and the per-term table after 16 entries), the inference cache and the two reduction tables are term tables (`with-checking-context`, `%stage`); the small alist of a conversion entry uses `assoc :test #'expr-equal`. Fuel is unchanged in kind: a hit still costs one unit (ADR-008, ADR-020).
- **Soundness argument:** the stored value and the store discipline are those of R-CACHE-1..3 (one table per declaration and per staging environment, Δ owner test, only normal returns stored). Only key identity changes, from EQ to `expr-equal`. (1) `expr-equal` is already trusted: it is C-REFL. Two `expr-equal` terms have the same node kinds, de Bruijn indices, fvar ids, constant names, syntactically equal levels and equal literals; they differ at most in binder names and binder info, which no rule reads (binder names only name fresh locals and appear in messages). De Bruijn terms that differ only there are the same term of the calculus, so every judgment (type, reduct, conversion result) of one is a judgment of the other; an inferred type may carry the other copy's binder names, which is alpha-equivalent. (2) Fvar ids are unique: `mk-fvar` is the only constructor and increments `*fvar-counter*`, which nothing rebinds; input with an fvar is malformed. So equal ids are the same local with the same type and value. (3) The hash only selects a bucket; a key is never identified by its hash (the hash ignores levels). A wrong hash (E-2 false) gives only misses. New risk R-CACHE-4 (SOUNDNESS.md): a key comparison coarser than `expr-equal`.
- **Measured:** closures of all 78 roots (`lake env leanexport Mathlib -- <root>`, one per root, 1,046 to 34,277 declarations; `exports/mf/NN.ndjson` in the Mathlib project): see doc/CHECKPOINT.md, WP-MATHLIB-FUEL. On `PresheafOfModules`, one cache at a time (fuel 10^8): conversion cache alone ACCEPTED (root 7.9 × 10^6 steps, 1.7 s), inference cache alone and reduction cache alone UNKNOWN; all three 7.8 × 10^6 steps. On `continuousMultilinearCurryRightEquiv` the root needs 6.4 × 10^5 steps with the conversion cache alone and 2.4 × 10^5 with all three.
- **KC:** no change. The KC memo (ADR-016, ADR-036) already compares its keys structurally, so `kernel/*.kc`, the interpreters and `make kc-diff` (which compares the three KC paths, not CL with KC) are unchanged. CL and KC fuel were already different budgets (ADR-016: a memo hit costs a different amount of fuel); verdicts are what the differential tests compare.
- **Trade-offs:**
  - Trusted CL code 4,500 → 4,507 lines (`make tcb-size`); `kernel/*.kc` and the certified path unchanged. The trust moves from "EQ identity" (the host) to `expr-equal` and SBCL's user-defined hash tables; `expr-equal` was trusted already.
  - Cost of a lookup: a hit on a copy that is not EQ walks both terms (`expr-equal`, linear in the DAG with its memo); terms that differ only in levels share a hash bucket (all sorts share one), so such buckets are scanned with level comparisons. Measured overall: faster everywhere we looked (doc/CHECKPOINT.md).
  - Fuel per declaration drops (hits replace recomputation). A test that used CL fuel exhaustion as the observable of a strategy choice may need more work to fail; the mutant run checks this.
  - The tables are no longer address-based, so the collector does not force rehashing.
  - It supersedes the sentence of §5.1 "an infer cache … must be keyed by `EQ` term identity".
- **Alternatives not taken:** (a) hash-consing at construction (ADR-010, M5 option): makes EQ semantic and needs a global table that keeps every node alive; more trusted code. (b) An infer-only mode for inference inside conversion, as the reference kernel (`infer_type(e)` = `infer_type_core(e, true)` in `is_def_eq_proof_irrel`): it would remove most of the inference work, but it is excluded by R-K-4 and is not needed here. (c) More fuel: does not decide `PresheafOfModules` (heap limit). (d) Only the conversion cache: decides the sampled roots too (see the CHECKPOINT table), but leaves two key disciplines side by side; the same argument covers all three tables.

### ADR-041 Advice boundary and in-run theorem-body shelving (IP-7)
- **Date:** 2026-12-20
- **Context:** Large corpora (`Init`, `Std`, Mathlib v4.36.0 with 721k declarations) retain hundreds of thousands of theorem proof bodies in the live environment even though proof irrelevance short-circuits them and only rare `Q-3` cases unfold a theorem body. Simultaneously, parallel worker pools (`--jobs N`), optional external pre-passes (`--advice`, `gpu/l4l_gpu.c`), unfolding hints, and cache eviction policies are performance heuristics that must never be confused with trusted typing rules.
- **Decision:**
  1. **Explicit advice boundary:** Runtime heuristics are strictly *untrusted advice* — they may affect scheduling, memory layout, or unfolding order, and may never turn a `REJECTED` declaration into `ACCEPTED` or alter axiom/extension sets:
     - **Reducibility hints** (`hint` on definitions): affect only lazy-delta unfolding order (ADR-019), never which constants unfold.
     - **Parallel theorem scheduling** (`--jobs N`) and external **`--advice` weight files** (e.g. from `gpu/l4l_gpu.c`): affect only dispatch order across worker threads; every worker checks against the exact immutable prefix environment `E_i` and results are committed in file order (with sequential fallback on error).
     - **Cache eviction & S-1/S-2 bounds** (`HC_CAP`, `MEMO_LIMIT`, `GC_THRESHOLD`): pure memoization/sharing strategies; transparent to verdicts.
     - **In-run theorem-body shelving** (`--shelve-theorems`): strictly single-run and in-memory (never persisted across invocations). After a theorem is checked, its proof body is packed into a compact DAG-shared byte buffer (unboxed `(simple-array (unsigned-byte 8) (*))` in `src/shell/shelf.lisp`; `ShelfBlob` in `kc/ref/interp.c`). If `Q-3` ever requests the body via `constant-value`, it is transparently unpacked to the exact original term. Round-trip equality is verified under `--verify-shelf` / `*shelf-verify-roundtrip*` / `KC_SAN_CHECKS` (`admit::packs` discipline).
  2. **TCB boundary:** `kernel/*.kc` and all 22 mechanised Lean 4 proofs are **unchanged (0 LOC)**. Single-threaded unshelved mode (`-j 1`) remains the default, simplest auditable path.
- **Consequences:** Adversarial `Q-3` tests (`ip-7-shelf-roundtrip-and-q3-unfold`, `ip-7-shelf-verdict-equivalence`) and `make kc-c-san` (`--verify-shelf` under ASan+UBSan) verify lossless round-trip packing and byte-for-byte verdict equivalence.

### Optimization inventory (IP-4 / `--plain`)

Every performance device in CL and KC is listed below alongside its risk/invariant ID and whether `--plain` (or `KC_PLAIN=1`) disables it:

| Engine | Device | Invariant / Risk | Disabled by `--plain`? |
|---|---|---|---|
| CL | `*infer-cache*` (per-decl `expr-equal` term table, ADR-040) | `R-CACHE-2` | Yes (`*use-infer-cache* = nil`) |
| CL | `*whnf-cache*` (`whnf` / `whnf-core` term tables, ADR-040) | `R-CACHE-3` | Yes (`*use-whnf-cache* = nil`) |
| CL | `*defeq-cache*` (conversion result table, ADR-040) | `R-CACHE-1` | Yes (`*use-defeq-cache* = nil`) |
| CL | Reducibility hints (`hint` lazy-delta order, ADR-019) | `DELTA-ORDER` | Yes (`*use-hints* = nil`) |
| CL | In-run theorem-body shelving (`--shelve-theorems`, ADR-041) | `Q-3` | Off by default |
| CL / KC | Wavefront parallel checking (`--jobs N`) | `ENV-2` | Off by default (`-j 1`) |
| KC (`interp.c` / `kc-native`) | S-1 hash-consing table (`g_hc_tab`, ADR-016) | `R-KC-1` | Yes (`--plain` / `KC_PLAIN=1`) |
| KC (`interp.c` / `kc-native`) | S-2 `define-memo` table (`g_memo`, ADR-016) | `R-KC-9` | Yes (`--plain` / `KC_PLAIN=1`) |
| KC (`kernel/*.kc`) | Local-context truncation (`scope-truncate`, `fvar-bound`, ADR-036) | `R-KC-9`, `O-STR-1` | Verified in `O_CORE.lean` |
| KC (`kc-native`) | Inline `expr_meta`, dense NDJSON reader, 2-way L3 memo, C fast-paths | Untrusted fast path; certified by `kc-interp` (`--certify-c`) | S-1/S-2 disabled by `--plain` |
- **Tests and mutants:** `r-cache-4-term-tables-compare-levels`, `r-cache-4-term-tables-compare-fvar-ids`, `term-tables-find-rebuilt-copies` (copies with other binder names hit at one unit of fuel), `prop-term-table-cache-transparency` (originals, alpha-renamed parses and maximally shared copies: conversion, inference and reduction equal with the caches on and off; hits through non-EQ keys). Mutants `term-table-compares-hash-only`, `defeq-cache-alist-compares-hash-only`, `term-table-ignores-fvar-id`, `term-table-eq-keys`; `cache-key-ignores-second-term` and `infer-cache-not-reset-on-stage` re-targeted.

## 4. Mathematical semantics versus evaluation strategy

The checker separates **what is true** from **how we search for it**.

**Meaning (trusted, must match SPECIFICATION.md):**

- Level semantics (`level-eval`) and the judgments `<=` and `==` on levels.
- The typing rules T-* (`DEFRULE` forms in `infer.lisp`).
- The reduction rules R-* (beta, zeta, zeta-fvar, delta) as relations.
- The conversion rules C-* (refl, sort, const, binder, app, reduce, eta).
- The declaration rules D-*.

**Strategy (affects completeness and speed, never soundness):**

- The order in which `defeq-p` tries rules: quick checks, then `whnf-core`, then lazy delta, then structural comparison, then eta.
- Lazy delta order (ADR-019, both kernels): an abbreviation first, a theorem or an opaque-hint definition last, else the side with the greater definitional height, or both. Heights are computed by us; export hints change only the order.
- Fuel, depth and split limits.
- The choice not to unfold theorems (open question Q-3).
- Future caches and hash-consing.

**Why strategy cannot affect soundness.** Every branch of `defeq-p` that returns T applies one conversion rule to sub-results that are themselves derivations. Strategy only chooses which derivation to try and when to give up. Giving up returns NIL, which leads to REJECTED (kernel-rule) or UNKNOWN (resource), never ACCEPTED. A wrong strategy can therefore cause false rejection or timeout, not false acceptance.

The obligation that remains is local: each T-returning branch must be an instance of a listed rule. The auditor checks this branch by branch. `WITH-RULE` names the rule in each branch.

Note on REJECTED: like the reference kernel, we report REJECTED when the conversion algorithm finds no derivation. That is "the algorithmic system cannot derive it", which is the meaning Lean uses. SOUNDNESS.md states this.

## 5. Future architecture (M2–M4)

### 5.1 Proof irrelevance and typed conversion (M2)

Proof irrelevance (`h ≡ h'` when both have the same type `p : Prop`) needs type inference inside conversion. Eta already does this.

- `defeq-p` will call `infer-type` only on terms that are checked or are reducts of checked terms (precondition of `defeq-p`).
- If an infer cache is introduced, it must be keyed by `EQ` term identity, and FVAR ids are already unique. (ADR-018 did so. ADR-040 keys it by `expr-equal` instead.)
- Opaque declarations add a type without a definitional equation.
- Theorem unfolding (Q-3) will be decided with the reference kernel's behaviour as evidence.

### 5.2 Literals (M2)

`nat-lit` and `str-lit` exist as structs today and signal UNSUPPORTED in inference and conversion.

The Nat extension (`lit n ≡ Nat.succ^n Nat.zero`, the binary operations computed on bignums) is trusted by name in the reference kernel (research hazard 2). Our design:

1. A module `extensions.lisp` declares the expected **shape** of `Nat`, `Nat.zero`, `Nat.succ`, `Bool` and each accelerated operation, as terms.
2. When the environment receives those constants, the kernel checks their types and, for definitions, checks the defining equations by conversion on small cases where that is decidable.
3. The extension is enabled only after validation. Otherwise literals give UNKNOWN.
4. Size guards on `pow` and `shiftLeft` give RESOURCE-EXHAUSTED.

The string extension follows the same pattern for the target Lean version's representation.

### 5.3 Inductive types (M3)

Export data that is redundant is untrusted: recursors, rules, `k`, `isRec`, `all`, counts (arena reject tests). Design:

- `inductive.lisp` checks a mutual block:
  - Types, parameters and result level.
  - Constructor types, field universe bounds and strict positivity.
  - Constructor results.
  - Nested occurrences, by the auxiliary-block translation.
- `recursor.lisp` **generates** the recursor type and rules from the checked block. It then compares them with the exported recursor by `expr-equal`, modulo binder names. A mismatch is a REJECTED. We never install exported recursor data.
- The elimination level (large vs Prop-only) and the K flag are computed, never read.
- Iota, K-iota (with the index conversion check), structure eta, unit-like eta and projections join `reduce.lisp` and `defeq.lisp` as registered rules.
- Quotients: fixed types for `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`, checked against their expected shape after `Eq` is validated. Reduction rule Q-LIFT/Q-IND.
- Open research question: can the generation of recursors be written as a declarative template that an auditor compares with the paper definition? M3 will try a template notation before writing imperative code.

### 5.4 Export ingestion (M4)

- The reader for format 3.1.0 (NDJSON) is `src/shell/json.lisp` plus `src/shell/export.lisp`. It is trusted for faithfulness on the CL path (SOUNDNESS.md R-READ-1). Implemented 2026-12-01. Since ADR-024, `kernel/export.kc` implements the same rules for the certified path.
- Three index tables (names `in`, levels `il`, exprs `ie`) are hash tables. Sparse and out-of-order indices are allowed. Duplicate definitions, uses before definition and undefined indices give REJECTED [malformed].
- The reader checks the header format version and gives UNKNOWN for unknown versions.
- `unsafe` and `partial` declarations give UNKNOWN [unsupported] unless a policy rejects them.
- mdata is stripped at ingestion. It is logically transparent [LEAN].
- A small JSON parser is written in the project (no dependency). A round-trip property test checks it (`prop-json-round-trip`).
- A whole file gets one exit code. This matches the arena contract.
