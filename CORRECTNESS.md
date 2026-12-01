# Correctness argument: the KC kernel implements Lean's type theory

Status: structure defined 2026-12-01; the KC kernel (M1+M2 fragment) and its contracts exist since 2026-12-01. **No obligation is discharged yet.** This document is the third of three specifications:

| # | Specification | Document |
|---|---|---|
| 1 | Semantics of the Kernel Calculus KC | `doc/design/calculus.md` |
| 2 | Lean 4 type theory, as the kernel must decide it | `SPECIFICATION.md` |
| 3 | The argument that the KC kernel, run under (1), decides (2) soundly | this document |

Goal: one competent person can read all three documents and the KC kernel, and can then judge, without other software knowledge, whether ACCEPTED means what it claims.

## 1. The main theorem (target)

> **Soundness.** Let E be an environment value built by the kernel from declarations d₁ … dₙ. Let d be a declaration value. If, under the KC semantics,
>
> `(check-declaration E d) ⇓ ⟨Ok E'⟩`
>
> then `⟦E⟧ ⊢ ⟦d⟧ ok` holds in the type theory of SPECIFICATION.md, and `⟦E'⟧ = ⟦E⟧, ⟦d⟧`.

`⟦·⟧` is the *decoding* function from KC values to mathematical objects (§2). The theorem says nothing about abort results; those never produce ACCEPTED (calculus.md §5).

**Completeness is not claimed.** The kernel may reject or abort on valid input, like every Lean kernel, because conversion is undecidable.

## 2. Decoding (representation invariants)

For each encoded sort of object we state:

- the decoding `⟦·⟧`;
- the **representation invariant** that every value the kernel builds satisfies.

| Object | KC encoding | Invariant |
|---|---|---|
| Name | `(Anon)`, `(Str p cs)`, `(Num p n)` | cs is a list of code points; n ≥ 0 |
| Level | `(Zero)`, `(Succ l)`, `(Max a b)`, `(IMax a b)`, `(Param n)` | well-formed tree |
| Expr | per `kernel/encoding.md` | closed in its context: every loose bvar index < context depth; every fvar level < context depth |
| Context | list of local declarations, de Bruijn levels | each type is well typed in its prefix |
| Environment | balanced tree from names to checked constants | only constants added by `check-declaration` (ENV-1) |

## 3. Proof method

The method is **refinement, one kernel function at a time**. Each KC kernel function carries a *contract* in its header comment:

```
;; CONTRACT  <function>
;;   pre:  <conditions on the arguments, in terms of decoded objects>
;;   post: on result v:     <judgment that holds, in SPECIFICATION.md terms>
;;         on abort:        nothing is claimed
;;   rule: <SPEC tag(s)>
;;   uses: <functions whose contracts this argument relies on>
```

The contract of a function is proved from:

- the KC semantics of its body;
- the contracts of the functions it calls.

Recursion is handled by induction on the KC derivation, which is finite for every terminating run (fuel makes every run finite). So the argument needs no termination proof.

Purity is essential here. A KC function's result depends only on its arguments. So a contract is a statement about a mathematical function, and memoisation and hash-consing cannot affect it (calculus.md §8).

## 4. Obligations

Each line is one proof obligation. Status values:

- **open**: not started;
- **sketched**: a written argument that is not mechanised;
- **tested**: property tests only;
- **proved**: a complete written proof.

The contract column names the KC functions whose CONTRACT headers state the obligation; the proof of the obligation is the proof of those contracts. `tcb-kc-every-function-has-contract` (test/test-tcb.lisp) checks that every KC kernel function has a contract with `pre`, `post`, `rule` and `uses` lines, and that every rule tag exists in the documents.

| ID | Obligation | Contracts (file: functions) | Status |
|---|---|---|---|
| O-LVL-1 | `level<=` returns True iff ⟦a⟧ ≤ ⟦b⟧ for all valuations (SPEC §3.2) | `kernel/level.kc`: level<=, level-equiv, level-split, nf<=, normal-form, definitely-zero? | sketched (SPEC §3); tested against an oracle and the CL kernel |
| O-LVL-2 | `level-instantiate` decodes to semantic substitution | `kernel/level.kc`: level-instantiate; `kernel/subst.kc`: instantiate-levels, levels-instantiate | open |
| O-SUB-1 | `instantiate` decodes to capture-avoiding substitution (for a closed value, ENC-2) | `kernel/subst.kc`: instantiate, instantiate-at, open-body | open |
| O-SUB-2 | `abstract` is inverse to opening with a fresh level variable | `kernel/subst.kc`: abstract, abstract-at | open; tested |
| O-ENV-1 | the environment tree keeps ENC-5 (search order, AVL balance), and `env-lookup` finds exactly the inserted constants | `kernel/env.kc`: env-insert, env-lookup, rebalance, rotate-left, rotate-right; `kernel/name.kc`: name-compare | open |
| O-RED-1 | each `whnf` step is a reduction of SPEC §5 | `kernel/reduce.kc`: head-step, whnf-core, delta-info, unfold, whnf | open |
| O-CONV-1 | `defeq` returning True implies Γ ⊢ a ≡ b (SPEC §6), given the precondition that a and b are well typed | `kernel/defeq.kc`: defeq, defeq-reduce, binder-defeq, lazy-delta, structural, structural-rest, app-congruence?, proof-irrel?, proposition?, eta? | open |
| O-INF-1 | `infer` returning T implies Γ ⊢ e : T (SPEC §4) | `kernel/infer.kc`: infer, infer-sort, infer-const, infer-pi, infer-lam, infer-app, infer-let, ensure-sort, ensure-pi, ensure-defeq, check-expr | open |
| O-DECL-1 | `check-declaration` returning Ok implies E ⊢ d ok (SPEC §7) | `kernel/decl.kc`: check-declaration, check-fresh, check-uparams, check-closed, check-hint, check-kind, make-constant, decl-axioms | open |
| O-IND-* | inductive checks and generated recursors (doc/design/inductive.md) | not written yet | open |
| O-LIT-1 | literals are abbreviations: with NAT-SHAPE / STR-SHAPE, T-NATLIT, T-STRLIT, C-NATLIT and C-STRLIT are conservative (SPEC §4.8, §6.1) | CL prototype `src/kernel/literal.lisp` (KC port: not yet) | sketched (doc/proofs/O-LIT.md) |
| O-LIT-2 | a validated operation (NATOP-VALID) computed by R-NATOP agrees with the core rules on all literals (SPEC §5.3, §7.3) | CL prototype `src/kernel/literal.lisp` (KC port: not yet) | sketched (doc/proofs/O-LIT.md) |
| O-READ-1 | the KC export reader decodes the file to the declarations it denotes (SPEC §8) | not written yet; today the CL reader and `src/shell/kc-bridge.lisp` (SOUNDNESS.md §2.4) | open |
| O-INT-1 | the reference interpreter implements calculus.md §4 (machine-to-rule correspondence, §7 there) | `kc/ref/interp.lisp` header | sketched |

Evidence that is not a proof: the differential tests in `test/test-kc-kernel.lisp` give the same verdict status and category for the CL kernel and the KC kernel (compiled and reference) on the unit corpus, generated terms and the export fixtures. `kc/test/kernel-bench.lisp` does the same on the arena corpus, and `kc/test/programs/kernel.kc` runs the kernel on the Python reference interpreter too (`make kc-diff`).

## 5. Assumptions outside the argument

These are listed so that nothing is assumed implicitly:

- **A-META.** The metatheory of Lean's type theory. Consistency and subject reduction are not proved here. Unique typing and Π-inversion are conjectures (Lean4Lean). A kernel can only be sound *relative to* the type theory.
- **A-HOST.** The interpreter's host computes integer arithmetic correctly and executes its program faithfully.
- **A-JSON.** The JSON-to-value step (calculus.md §9, item 6a) is correct.
- **A-EXT.** An extension ID in a verdict (`ext:Nat.div`, SPEC §9.5) is an assumption of that verdict, exactly as an axiom is. ACCEPTED with an extension ID is a statement relative to it. In the default mode `validated` no extension ID can occur.

## 6. Plan

1. During the port, write the contracts for all kernel functions. Done for the M1+M2 kernel (`kernel/*.kc`, 2026-12-01).
2. Discharge the obligations bottom-up: levels, then substitution, reduction, conversion, inference, declarations.
3. Write each proof as prose in `doc/proofs/O-*.md`, so a person can check it.
4. Later, consider mechanising the obligations (for example in Lean itself, by encoding KC). Mechanising in Lean adds Lean to the trust chain of the *argument*, not of the checker.
