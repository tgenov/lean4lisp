# Correctness argument: the KC kernel implements Lean's type theory

Status: structure defined 2026-12-01; the KC kernel (M1+M2, M3, M2-LIT literals and I-NESTED nested inductive types), the KC export reader `kernel/export.kc` (ARCHITECTURE.md ADR-024) and their contracts exist since 2026-12-01. **All 23 obligations are discharged as written prose proofs (`doc/proofs/O-*.md`, 2026-12-13). All 22 KC kernel obligations also have sorry-free Lean 4 v4.36.0 mechanisations directly over the auto-exported KC AST (`meta/proofs/*.lean`), composed in `meta/proofs/O_END_TO_END.lean` and self-verified by Lean4Lisp across CL, KC-Lisp, and `kc/ref/interp.c` (`make meta-proofs-lean`, `make meta-self-verify`).**

> **Scope of the Lean 4 mechanisation (important):**
> - **Unconditional mechanised proofs (zero `TypeTheory`/`LiteralTheory` parameters):** `O-ENV-1` (AVL invariants, total `name-compare`), `O-LVL-1` & `O-LVL-2` (level decision procedure & substitution), `O-SUB-1/2/3` (locally nameless substitution & `bvars-below?`), `O-QUOT-1` (Q-INIT provenance & canonical types), `O-LIT-1/2` (`nat-shape?`, `str-shape?`, `nat-lit-expand`, `str-lit-expand`, `nat-step`, `literal-defeq`, and `natop-compute` across all 14 `Nat` ops), `O-READ-1` (exact denotational correspondence `DenotesExport lines items` for Lean 4 export format 3.1.0, M-1..M-7, RD-1..RD-13, with non-triviality lemmas `DenotesExport_preserves_decl_count` / `DenotesExport_decl_nonempty`), and the **concrete unparameterised end-to-end theorem** `O_END_TO_END_concrete_kernel_sound` (`meta/proofs/DeclTTBridge.lean`), which instantiates `O_CORE.TypeTheory` and discharges all `LiteralTheory` obligations directly against the independently specified, `KC.Eval`-free declarative Lean 4 type theory `DeclTT` (`meta/proofs/DeclTT.lean`) under the `ENC-1` non-negative literal invariant `NonNegVal`.
> - **Inductive soundness (`O_IND.CheckBlockOk` & `EnvOkModel`):** all 10 inductive sub-checks (`check-types`, `check-ctors`, `with-ctors`, `block-rec?`, `block-reflexive?`, `large-elim?`, `k-like?`, `elim-name`, `generate-recursors`, and `compare-claims`) are discharged to their declarative mathematical postconditions (`TypeCheckedOk`, `CtorCheckedOk`, `FieldsElimOk`, `GenRecsShape`, `SelfCheckOk`, `CompareClaimsOk`), and `EnvOkModel` is purely declarative AVL well-formedness (`∃ t m, E = encodeEnv t m ∧ t.AVL`, with zero operational `Eval fn_env_insert` assumptions, discharged via `O_ENV_1` under the `BlockNamesOk` name precondition from `O-READ-1`). `O_END_TO_END.O_END_TO_END_kernel_sound` also remains available as the abstract `TypeTheory`-parameterised theorem.
> - **Interpreter (`O-INT-1`):** **mechanised in Lean 4** (`meta/proofs/O_INT_1.lean` + `meta/proofs/O_INT_1_Bridge.lean`, sorry-free, self-verified, only `[propext, Classical.choice, Quot.sound]`), proving S-1 structural equality (`valEq_sound`), S-2 memoization + C-13 clearing (`O_INT_1_cek_memo_sound`), primitive exactness (`evalPrim_*`), unconditional fuel-bounded CEK soundness (`O_INT_1_cek_sound`), and composing end-to-end with `DeclTTBridge.O_END_TO_END_concrete_kernel_sound`. Implemented in 5-way-verified CL, Python, C11, compiled KC, and zero-unsafe Rust (`kc/ref-rs/`, 646/646 `kc-diff` cases); host execution fidelity remains under `A-HOST` (prose audit in `doc/proofs/O-INT.md`).

This document is the third of three specifications:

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

For an export file, each d is the `decl` of a `(Check name names decl)` item of `(read-export lines)`, where `lines` are the values that the JSON step gives for the bytes of the file. O-READ-1 and the assumption A-JSON (§5) state that d is the declaration that the file denotes (SPECIFICATION.md §8.7).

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
- **proved**: a complete written proof;
- **mechanised**: sorry-free Lean 4 v4.36.0 proof directly over the auto-exported KC AST (`meta/proofs/`), composed in `O_END_TO_END.lean` and self-verified by Lean4Lisp (`make meta-self-verify`); see the Scope note above for unconditional vs conditional-refinement status.

The contract column names the KC functions whose CONTRACT headers state the obligation; the proof of the obligation is the proof of those contracts. `tcb-kc-every-function-has-contract` (test/test-tcb.lisp) checks that every KC kernel function has a contract with `pre`, `post`, `rule` and `uses` lines, and that every rule tag exists in the documents.

| ID | Obligation | Contracts (file: functions) | Status |
|---|---|---|---|
| O-LVL-1 | `level<=` returns True iff ⟦a⟧ ≤ ⟦b⟧ for all valuations (SPEC §3.2) | `kernel/level.kc`: level<=, level-equiv, level-split, nf<=, normal-form, zero-status, zero-relevant-params, imax-rhs-params | mechanised (`meta/proofs/O_LVL_1.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-LVL.md`) |
| O-LVL-2 | `level-instantiate` decodes to semantic substitution | `kernel/level.kc`: level-instantiate; `kernel/subst.kc`: instantiate-levels, levels-instantiate | mechanised (`meta/proofs/O_LVL_2.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-LVL.md`) |
| O-SUB-1 | `instantiate` decodes to capture-avoiding substitution (for a closed value, ENC-2) | `kernel/subst.kc`: instantiate, instantiate-at, instantiate-at-node, open-body | mechanised (`meta/proofs/O_SUB_1_2.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-SUB.md`) |
| O-SUB-2 | `abstract` is inverse to opening with a fresh level variable | `kernel/subst.kc`: abstract, abstract-at | mechanised (`meta/proofs/O_SUB_1_2.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-SUB.md`) |
| O-SUB-3 | substitution into a subterm whose loose indices are all below the offset is the identity: if `(bvars-below? e off)` then e[v/off] = e, with no index to lower (ADR-036) | `kernel/subst.kc`: instantiate-at; `kernel/expr.kc`: bvars-below? | mechanised (`meta/proofs/O_SUB_3.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-SUB.md`) |
| O-STR-1 | strengthening and weakening of the judgments: for k = `fvar-bound` of the term(s), `infer`, `whnf-core`, `whnf` and `defeq` in Γ and in its prefix Γ\|k give the same value (the memo key of the `-in` function holds Γ\|k, ADR-036) | `kernel/expr.kc`: fvar-bound; `kernel/context.kc`: scope-truncate, scope-push; `kernel/infer.kc`: infer; `kernel/reduce.kc`: whnf-core, whnf; `kernel/defeq.kc`: defeq | mechanised (`meta/proofs/O_CORE.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-CORE.md`) |
| O-ENV-1 | the environment tree keeps ENC-5 (search order, AVL balance), and `env-lookup` finds exactly the inserted constants | `kernel/env.kc`: env-insert, env-lookup, tree-insert, tree-lookup, rebalance, rotate-left, rotate-right; `kernel/name.kc`: name-compare | mechanised (`meta/proofs/O_ENV_1.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-ENV.md`) |
| O-RED-1 | each `whnf` step is a reduction of SPEC §5 | `kernel/reduce.kc`: head-step, whnf-core, whnf-core-in, delta-info, unfold, whnf, whnf-in | mechanised (`meta/proofs/O_CORE.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-CORE.md`) |
| O-CONV-1 | `defeq` returning True implies Γ ⊢ a ≡ b (SPEC §6), given the precondition that a and b are well typed | `kernel/defeq.kc`: defeq, defeq-in, defeq-reduce, binder-defeq, lazy-delta, delta-step, structural, structural-rest, app-congruence?, proof-irrel?, proposition?, eta? | mechanised (`meta/proofs/O_CORE.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-CORE.md`) |
| O-INF-1 | `infer` returning T implies Γ ⊢ e : T (SPEC §4) | `kernel/infer.kc`: infer, infer-in, infer-sort, infer-const, infer-pi, infer-lam, infer-app, infer-let, ensure-sort, ensure-pi, ensure-defeq, check-expr | mechanised (`meta/proofs/O_CORE.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-CORE.md`) |
| O-DECL-1 | `check-declaration` returning Ok implies E ⊢ d ok (SPEC §7) | `kernel/decl.kc`: check-declaration, check-fresh, check-uparams, check-closed, check-hint, check-kind, make-constant, decl-axioms | mechanised (`meta/proofs/O_DECL_1.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-DECL.md`) |
| O-IND-1 | the type checks: `check-types` returning a block implies I-TYPE and I-MUTUAL for every type (SPEC §7.7) | `kernel/inductive.kc`: check-types, check-more-types, check-type, open-params, open-indices; `kernel/context.kc`: open-pis, close-pis, close-lams, close-binders, push-locals | mechanised (`meta/proofs/O_IND.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-IND.md`) |
| O-IND-2 | the constructor checks: `check-ctors` returning implies I-CTOR, I-UNIV, I-POS and I-RESULT; an occurrence in a parameter argument of an inductive of E that only whnf exposes aborts (Unsupported) | `kernel/inductive.kc`: check-ctors, check-type-ctors, check-ctor-list, check-ctor, ctor-params, ctor-fields, positivity, nested?, block-occurrence, check-result | mechanised (`meta/proofs/O_IND.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-IND.md`) |
| O-IND-3 | the derived flags: `large-elim?` decides I-ELIM, `k-like?` decides I-K, `block-rec?` and `block-reflexive?` are the block-wide flags | `kernel/inductive.kc`: large-elim?, fields-elim-ok?, fields-elim-ok-from?, k-like?, block-rec?, block-reflexive? | mechanised (`meta/proofs/O_IND.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-IND.md`) |
| O-IND-4 | the generated recursor type and rules are the objects of I-REC; each rule rhs has its rule type, so R-IOTA preserves typing | `kernel/inductive.kc`: generate-recursors, push-motives, motive-type, push-minors, minor-type, push-ihs, ih-type, rec-telescope, gen-recs, gen-rec, gen-rules, gen-rule, ih-values, ih-value, rule-types, self-check | mechanised (`meta/proofs/O_IND.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-IND.md`); self-checked at run time |
| O-IND-5 | `check-inductive` returning `(Ok env')` implies E ⊢ block ok and that every claim equals the derived datum (I-EXPORT); env' has only generated objects | `kernel/inductive.kc`: check-inductive, check-block, check-block-fresh, check-block-closed, stage-types, stage-ctors, stage-recs, elim-name, claimed-elim-name, compare-claims, compare-types, compare-ctors, compare-recs, compare-rec, compare-rules, claimed-expr= | mechanised (`meta/proofs/O_IND.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-IND.md`) |
| O-NEST-1 | for a nested block (I-NESTED): the translation is the one of SPEC §7.7.1 (auxiliary types in worklist order, one per member of a nested mutual J, names I_1.rec_k); the translation back is its inverse on the constructor bodies; `finish-nested` returning `(Ok env')` implies that env' has the original types (flags of the translated block), the original constructors (each passed I-CTOR) and the translated-back recursors (self-checked), and that the claims equal the derived data with numNested = the number of auxiliary types. The validity of the translated-back eliminator is the [ASSUMPTION] of SPEC §7.7.1 (SOUNDNESS.md R-META) | `kernel/nested.kc`: nested-translate, param-scope, strip-params, original-bodies, translate-types, translate-ctors, translate-auxes, walk, walk2, occurrence, make-auxes, make-aux-list, aux-ctors, fresh-aux-name, restore-open, restore-app, restore-node, restore-closed, check-nested-fresh, finish-nested, original-view, check-original-ctors, check-bodies, restore-gens, restore-gen, restore-rules; `kernel/reduce.kc`: iota-step, ctor-num-params (the field offset of the constructor) | mechanised (`meta/proofs/O_NEST_1.lean`, `O_END_TO_END.lean`, self-verified, relative to `[ASSUMPTION]` R-META); prose (`doc/proofs/O-NEST.md`) |
| O-IND-6 | the inductive reductions and conversions: R-IOTA, R-IOTA-K (with the index check), R-IOTA-ETA, R-PROJ, R-QUOT, T-PROJ (with the Prop restriction), C-PROJ, C-ETA-STRUCT and C-UNIT are instances of their rules | `kernel/reduce.kc`: proj-step, const-step, iota-step, k-major, eta-major, struct-prop?, eta-expand, quot-step; `kernel/infer.kc`: infer-proj, proj-fields; `kernel/defeq.kc`: structural, structural-rest, eta-struct?, projs-defeq?, unit-like?; `kernel/env.kc`: projectable?, structure-like?, inductive-prop? | mechanised (`meta/proofs/O_IND.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-IND.md`) |
| O-QUOT-1 | `check-quot` returning `(Ok env')` implies Q-INIT | `kernel/quot.kc`: check-quot, quot-type, eq-shape-ok?, quot-uparams-ok? | mechanised (`meta/proofs/O_QUOT_1.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-QUOT.md`) |
| O-LIT-1 | literals are abbreviations: with NAT-SHAPE / STR-SHAPE, T-NATLIT, T-STRLIT, C-NATLIT and C-STRLIT are conservative (SPEC §4.8, §6.1) | `kernel/literal.kc`: nat-shape?, bool-shape?, str-shape?, enumeration-shape?, ctor-shapes?, typed-constant?, list-ctor-shape?, nat-lit-expand, str-lit-expand, char-list, whnf-nat-value, literal-defeq, str-vs, nat-lit-vs, succ-step, expr-dependencies, literal-constants, literal-kinds; `kernel/infer.kc`: infer (T-NATLIT, T-STRLIT); `kernel/reduce.kc`: whnf-expanded, iota-step, proj-step; `kernel/defeq.kc`: structural-rest | mechanised (`meta/proofs/O_LIT_1_2.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-LIT.md`) |
| O-LIT-2 | a validated operation (NATOP-VALID) computed by R-NATOP agrees with the core rules on all literals (SPEC §5.3, §7.3); an unvalidated one is used only if its extension ID is in the assumption set of the checked constant (SPEC §9.5) | `kernel/literal.kc`: nat-step, natop-step, natop-of, natop-lookup, natop-type, natop-compute, natop-guard?, bit-length, square-powers, bit-length-down, nat-pow, nat-gcd, bitwise, bitwise-split, bit-op, natop-valid?, validated-ops?, equations-hold?, natop-needs, natop-equations, allowed-assumptions; `kernel/decl.kc`: make-constant, decl-axioms; `kernel/defeq.kc`: lazy-delta | mechanised (`meta/proofs/O_LIT_1_2.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-LIT.md`) |
| O-READ-1 | `read-export` returning `(Items items)` implies that the line values satisfy RD-1 … RD-13 and that items are the declarations that M-1 … M-7 give for the file (SPEC §8.7, kernel/encoding.md §9); `read-lines` is a left fold, so the chunked runs of the driver give the same result. With A-JSON, the declarations are those of the file | `kernel/export.kc`: read-export, read-header, read-lines, read-items, rd-bad, rd-json, json-keys-ok?, json-fields-ok?, json-items-ok?, field-keys, rd-header, rd-member, rd-version-ok?, rd-split-dot, digits?, all-digits?, digits-value, digits-small, rd-record, rd-add-item, rd-has?, rd-field, rd-get, rd-object, all-members?, rd-index-record, rd-other-field, rd-key, rd-index, rd-define, rd-ref, rd-name-ref, rd-level-ref, rd-expr-ref, rd-nat, rd-bool, rd-string, rd-array, rd-names, rd-name-refs, rd-level-refs, rd-enum, rd-binder-info, rd-nat-string, rd-name-record, rd-level-record, rd-level-pair, rd-expr-record, rd-expr, rd-binder, rd-decl, rd-plain, rd-hints, rd-safety, rd-quot-kind, rd-inductive, rd-type-records, rd-ctor-records, rd-rec-records, rd-rules, rd-any-unsafe?, rd-claims, rd-pending-names, rd-type-names-lists, rd-claim-names, rd-dedup, rd-dedup-onto, rd-inductive-item, rd-ind-types, rd-ind-ctors, rd-ind-names, rd-input-names, rd-ctor-input-names, rd-type-claim-names, rd-claim-list-names; `kernel/env.kc`: tree-insert, tree-lookup (O-ENV-1) | mechanised (`meta/proofs/O_READ_1.lean`, `O_END_TO_END.lean`, self-verified); prose (`doc/proofs/O-READ.md`); tested (differential) |
| O-INT-1 | the reference interpreter implements calculus.md §4 (machine-to-rule correspondence, §7 there) | `kc/ref/interp.lisp`, `kc/ref/interp.c`, `kc/ref-rs/src/main.rs` | mechanised (`meta/proofs/O_INT_1.lean`, `O_INT_1_Bridge.lean`, self-verified); prose (`doc/proofs/O-INT.md`); 5-way `kc-diff` (646 cases) |

Evidence that is not a proof: the differential tests in `test/test-kc-kernel.lisp` give the same verdict status and category for the CL kernel and the KC kernel (compiled and reference) on the unit corpus, generated terms and the export fixtures. `kc/test/kernel-bench.lisp` does the same on the arena corpus, and `kc/test/programs/kernel.kc` runs the kernel on the Python reference interpreter too (`make kc-diff`).

### 4.1 Sketches of O-STR-1 and O-SUB-3 (ADR-036)

**O-SUB-3.** `instantiate-at` replaces the loose index off and lowers the loose indices above off; every other node is rebuilt unchanged. If `(bvars-below? e off)`, every loose index of e is below off (the contract of `bvars-below?`, by induction on e, off growing by one under each binder exactly as in `instantiate-at`). So no node is replaced or lowered, and the result is e. The test reads only e and off, so it is the same for every value v.

**O-STR-1.** Notation: Γ = x_0 : A_0, …, x_{d-1} : A_{d-1} (levels, oldest first), Γ|k = x_0 … x_{k-1}, k ≤ d. Write J(s, e) for the value of `infer-in`, `whnf-core-in` or `whnf-in` (and J(s, a, b) for `defeq-in`).

1. *Context invariant.* A_j (and the value of x_j, for a let) uses only levels < j. `scope-push` requires it (its pre: the entry uses levels < d, the level of the new local), and every push site creates its entry in the scope it pushes on. Hence the locals that e reaches through its free variables, their types and values, transitively, all have levels < `fvar-bound e` = k, so they are all in Γ|k, with the same types and values (`scope-truncate` drops only the d - k newest entries; levels are absolute, so `scope-local` finds x_j at the same level in both).
2. *Renaming.* Let ρ be the map on levels that is the identity below k and adds d - k from k on. It is injective and preserves order. Run J on (Γ|k, e) and on (Γ, e) side by side. Each fresh variable is created at `scope-depth` of the current scope (infer-lam, infer-pi, infer-let, binder-defeq), which is k + i in the first run and d + i in the second, that is ρ(k + i). By induction on the KC derivation, every intermediate term of the second run is the ρ-image of the term at the same point of the first run: the only operations on levels below a judgment are equality and order tests (`abstract-at`, `scope-local`), `+ 1` and `int-max` in `fvar-bound`, and the creation of the next level, and all commute with ρ. A nested judgment truncates both scopes again: to the same prefix when its term has `fvar-bound` m ≤ k (then the two calls have the same arguments), else to corresponding scopes of depth m and ρ(m - 1) + 1 (the induction hypothesis). A memo hit returns the value of the call (calculus.md §8), so memoisation does not change this.
3. *Results.* Every fresh variable is abstracted before the function that created it returns (O-SUB-2; T-LAM, T-LET abstract the body type, T-PI and the defeq functions return a sort or a Bool), and a whnf result is built from e, from values of locals (levels < k) and from closed constants. So the result uses only levels < k, where ρ is the identity: the two runs return the same value. Aborts happen at corresponding points with the same tag; only fuel differs (fuel only changes a result into OutOfFuel, calculus.md §4).
4. *defeq* is the same with k the greater bound of the two sides.

If a term breaks ENC-3 (a level ≥ d), `scope-truncate` returns the scope unchanged, and `scope-local` aborts on the missing level as before. A level that is too small in `fvar-bound` (a branch left out) would drop a local that the term uses: `scope-local` then aborts or, if a fresh variable later takes that level, a different local is found. That is the risk R-KC-9 (SOUNDNESS.md); the evidence is the transparency property and the regression tests `r-kc-9-*`.

## 5. Assumptions outside the argument

These are listed so that nothing is assumed implicitly:

- **A-META.** The metatheory of Lean's type theory. Consistency and subject reduction are not proved here. Unique typing and Π-inversion are conjectures (Lean4Lean). A kernel can only be sound *relative to* the type theory.
- **A-HOST.** The interpreter's host computes integer arithmetic correctly and executes its program faithfully.
- **A-JSON.** The JSON step of the reference interpreter (calculus.md §10 C-14, part (i) of the interpreter; calculus.md §9 item 6a) is correct: for the bytes of a file it gives exactly the line values that C-14 defines (strict UTF-8 per line, the JSON grammar with integers only, escapes and surrogate pairs decoded, at most 512 levels, `(JBad)` for every other line, members in file order with no key comparison). Everything after this step, from the line values to the declarations, is KC code with contracts (O-READ-1). Evidence, not proof: two independent implementations (Lisp, Python) agree on byte-level cases, and both agree with the CL JSON parser on every fixture (in `make test` the Lisp step skips the four large natop fixtures; `make kc-reader-diff` reads the arena files up to 1 MB) and on mutated exports (SOUNDNESS.md R-JSON-1).
- **A-EXT.** An extension ID in a verdict (`ext:Nat.div`, SPEC §9.5) is an assumption of that verdict, exactly as an axiom is. ACCEPTED with an extension ID is a statement relative to it. In the default mode `validated` no extension ID can occur. In the KC kernel, R-NATOP uses an unvalidated operation only if its ID is in the `allowed` list of the mode `(NatAssume allowed)`, and every constant checked in that mode records the whole list (kernel/encoding.md §5). So the argument does not depend on the driver loop that builds the list.

## 6. Plan

1. During the port, write the contracts for all kernel functions. Done for the M1+M2 kernel and for M3 (`kernel/*.kc`, including `inductive.kc` and `quot.kc`, 2026-12-01), and for the export reader (`kernel/export.kc`, O-READ-1, ADR-024).
2. Discharge the obligations bottom-up: levels, then substitution, reduction, conversion, inference, declarations. O-READ-1 depends only on O-ENV-1 (the index tables): the reader is first-order and has no binders, so its proof can come first.
3. Write each proof as prose in `doc/proofs/O-*.md`, so a person can check it.
4. Later, consider mechanising the obligations (for example in Lean itself, by encoding KC). Mechanising in Lean adds Lean to the trust chain of the *argument*, not of the checker.
