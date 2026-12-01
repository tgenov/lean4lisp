# Correctness argument: the KC kernel implements Lean's type theory

Status: structure defined 2026-12-01. **No obligation is discharged yet.** This document is the third of three specifications:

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

| ID | Obligation | Status |
|---|---|---|
| O-LVL-1 | `level<=` returns True iff ⟦a⟧ ≤ ⟦b⟧ for all valuations (SPEC §3.2) | sketched (SPEC §3); tested against an oracle |
| O-LVL-2 | `level-instantiate` decodes to semantic substitution | open |
| O-SUB-1 | `instantiate` decodes to capture-avoiding substitution | open |
| O-SUB-2 | `abstract` is inverse to opening with a fresh level variable | open; tested |
| O-RED-1 | each `whnf` step is a reduction of SPEC §5 | open |
| O-CONV-1 | `defeq` returning True implies Γ ⊢ a ≡ b (SPEC §6), given the precondition that a and b are well typed | open |
| O-INF-1 | `infer` returning T implies Γ ⊢ e : T (SPEC §4) | open |
| O-DECL-1 | `check-declaration` returning Ok implies E ⊢ d ok (SPEC §7) | open |
| O-IND-* | inductive checks and generated recursors (doc/design/inductive.md) | open |
| O-LIT-1 | literals are abbreviations: with NAT-SHAPE / STR-SHAPE, T-NATLIT, T-STRLIT, C-NATLIT and C-STRLIT are conservative (SPEC §4.8, §6.1) | sketched (doc/proofs/O-LIT.md) |
| O-LIT-2 | a validated operation (NATOP-VALID) computed by R-NATOP agrees with the core rules on all literals (SPEC §5.3, §7.3) | sketched (doc/proofs/O-LIT.md) |
| O-READ-1 | the KC export reader decodes the file to the declarations it denotes (SPEC §8) | open |
| O-INT-1 | the reference interpreter implements calculus.md §4 (machine-to-rule correspondence, §7 there) | sketched |

## 5. Assumptions outside the argument

These are listed so that nothing is assumed implicitly:

- **A-META.** The metatheory of Lean's type theory. Consistency and subject reduction are not proved here. Unique typing and Π-inversion are conjectures (Lean4Lean). A kernel can only be sound *relative to* the type theory.
- **A-HOST.** The interpreter's host computes integer arithmetic correctly and executes its program faithfully.
- **A-JSON.** The JSON-to-value step (calculus.md §9, item 6a) is correct.
- **A-EXT.** An extension ID in a verdict (`ext:Nat.div`, SPEC §9.5) is an assumption of that verdict, exactly as an axiom is. ACCEPTED with an extension ID is a statement relative to it. In the default mode `validated` no extension ID can occur.

## 6. Plan

1. During the port, write the contracts for all kernel functions.
2. Discharge the obligations bottom-up: levels, then substitution, reduction, conversion, inference, declarations.
3. Write each proof as prose in `doc/proofs/O-*.md`, so a person can check it.
4. Later, consider mechanising the obligations (for example in Lean itself, by encoding KC). Mechanising in Lean adds Lean to the trust chain of the *argument*, not of the checker.
