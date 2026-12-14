# Meta-Theory as Meta-Programming (`lean4lisp/meta`)

Status: design + Phase 1 implementation, 2026-12-13.

## 0. Purpose

The canonical Lean4Lisp kernel (`kernel/*.kc`) is written in KC, a pure S-expression calculus with a two-page semantics (`doc/design/calculus.md`). Because both the kernel and the host tooling are S-expressions, the kernel's source code is directly inspectable and transformable as data.

`lean4lisp/meta` is an **untrusted** Common Lisp meta-layer that makes the kernel's meta-theory (`CORRECTNESS.md`, `SPECIFICATION.md` rule tags, `kernel/encoding.md` invariants, and `;; CONTRACT` headers) explicit as S-expression data and operates on the parsed KC AST.

It unlocks five capabilities from one shared representation:

1. **Static meta-auditing:** verify `uses:` lists against the actual KC call graph, compute strongly connected components (recursion/mutual recursion), check the `CORRECTNESS.md` obligation DAG, and generate KC rule traceability.
2. **Executable contract monitoring & testing:** compile `pre:`/`post:` invariants into test-only KC wrappers, instrument rule-derivation tracing, and generate AST-level soundness mutants.
3. **Proof-assistant export:** translate `kernel/*.kc` + obligations directly into Lean 4 or ACL2 definitions and theorem stubs with zero manual transcription drift (`CORRECTNESS.md` §6.4).
4. **Untrusted compiler optimization:** run source-to-source KC AST passes (inlining, specialization) before `kc/compile.lisp`, certified against the untouched reference interpreter.
5. **Parametric kernel variants:** apply S-expression rule overlays to `kernel/*.kc` to test alternative type-theory choices differentially against the canonical kernel.

## 1. The Zero-TCB Boundary (Hard Constraint)

Lean4Lisp's priority order is **soundness > auditability > performance**. The meta-layer obeys four invariants:

1. **Zero TCB footprint.** `lean4lisp/meta` is a separate ASDF system under `meta/`. Neither `lean4lisp/kernel`, `lean4lisp/kc`, nor `lean4lisp` depends on it. `make tcb-size` does not change.
2. **Pure KC stays pure.** `kernel/*.kc` contains only core KC and its existing `;; CONTRACT` comment headers. No macros or meta-evaluation are added to KC or to the reference interpreters (`kc/ref/interp.lisp`, `kc/ref/interp.py`).
3. **Single parser.** `lean4lisp/meta` obtains the KC AST by calling `lean4lisp.kc:kc-load-program` on `lean4lisp:kc-kernel-pathnames`. It never invents a second KC semantics.
4. **Certification is the oracle.** Any transformed or optimized KC program produced by `meta/` is untrusted; soundness always rests on the untouched `kernel/*.kc` + reference interpreter.

## 2. Shared Meta-IR

`lean4lisp/meta` combines two inputs into an in-memory `meta-model`:

### 2.1 KC Program AST (from `kernel/*.kc`)

Loaded via `lean4lisp.kc:kc-load-program`:
- `data` declarations (types and constructor arities);
- `define` / `define-memo` global functions `(name params core-body memo-p file)`, where `core-body` is the desugared, statically checked KC core AST (`:int`, `:var`, `:con`, `:global`, `:prim`, `:lam`, `:call`, `:let`, `:abort`, `:match`);
- parsed `;; CONTRACT` header per function: `pre`, `post`, `rule` tags, and `uses` list.

### 2.2 Explicit Meta-Theory S-Expressions (`meta/theory/*.sexp`)

Sidecar S-expression files capture the structured meta-theory that prose alone cannot check:

```lisp
;; Representation invariant (optional executable KC predicate for Phase 2)
(definv ENC-3
  :params (s e)
  :doc "Every free variable level in e is strictly below (scope-depth s)."
  :source "kernel/encoding.md"
  :pred nil)

;; Proof obligation (mirrors CORRECTNESS.md §4)
(defobligation O-SUB-1
  :status proved
  :proof "doc/proofs/O-SUB.md"
  :functions (instantiate instantiate-at instantiate-at-node open-body)
  :depends (O-SUB-3)
  :doc "instantiate decodes to capture-avoiding substitution.")

;; Optional structured contract refinement (overrides/augments prose CONTRACT)
(defcontract infer
  :obligation O-INF-1
  :pre  ((ENC-3 s e))
  :post ((ENC-2 result) (ENC-3 s result))
  :rules (O-INF-1 O-STR-1))
```

## 3. Phases

| Phase | Scope | Status |
|---|---|---|
| **Phase 1** | Static auditor: KC AST loader, `;; CONTRACT` parser, call-graph extraction, `uses:` vs. actual callees audit, SCC (recursion) analysis, `CORRECTNESS.md` obligation DAG check, CLI report | **Implemented** |
| **Phase 2** | Generic KC AST rewriter: contract-monitor weaving, rule-derivation tracer, AST-level soundness mutator | **Implemented** |
| **Phase 3** | Proof-assistant exporter: `kernel/*.kc` + `defobligation` -> Lean 4 deep embedding + inductive `KC.Eval` (`meta/export-lean.lisp`, `meta/proofs/{O_SUB_3,O_LVL_2,O_SUB_1_2}.lean`, `make meta-proofs-lean`, `make meta-self-verify`) | **Implemented** |
| **Phase 4** | Untrusted AST optimizer feeding `kc/compile.lisp` (`meta/optimize.lisp`: small non-recursive inlining + constant/match folding) | **Implemented** |
| **Phase 5** | Parametric rule overlays for kernel variants and research experiments (`meta/variant.lisp`) | **Implemented** |

## 4. Phase 1 Audit Checks

Phase 1 computes and verifies:

1. **Function coverage:** every `define` / `define-memo` in `kernel/*.kc` is present in the model with its file, arity, memo flag, and parsed `;; CONTRACT` block.
2. **Call-graph extraction:** exact set of direct global KC callees (`:global` nodes in the checked core AST) for every function, separating self-recursion from external calls.
3. **`uses:` correspondence:** compares each function's declared `uses:` list against its actual non-self KC callees:
   - *missing from `uses:`*: a function calls `h` in its body without listing `h` in `;;   uses:`;
   - *unknown in `uses:`*: a name listed in `uses:` is neither a defined KC function nor a known primitive/tag;
   - *unused in `uses:`*: a KC function listed in `uses:` is not directly called in the body (may be transitive or stale).
4. **Recursion structure (Tarjan SCC):** identifies every recursive and mutually recursive function group so inductive proof obligations know the exact mutual-induction cliques.
5. **Obligation DAG (`meta/theory/obligations.sexp`):** checks that every obligation's functions exist in `kernel/*.kc`, that every dependency exists, that the obligation graph is acyclic, and outputs a valid bottom-up topological proof order.
6. **Obligation call-boundary check:** for each obligation `O`, reports every cross-obligation call `(f -> g)` where `f ∈ O` and `g ∈ O'` (`O' ≠ O`), verifying that `O'` is in the transitive `:depends` of `O` (so no proof can silently rely on an unrecorded obligation).
