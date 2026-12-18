# O-IND-1 to O-IND-6: soundness of inductive declarations, recursor generation, and inductive rules

Status: mechanised sorry-free in Lean 4 v4.36.0 (`meta/proofs/O_IND.lean`, composed in `meta/proofs/O_END_TO_END.lean`, self-verified across CL, KC-Lisp, and `kc/ref/interp.c`); written proof 2026-12-13. Obligations O-IND-1, O-IND-2, O-IND-3, O-IND-4, O-IND-5, and O-IND-6 of `CORRECTNESS.md`.
Code: `kernel/inductive.kc`, `kernel/context.kc` (`push-locals`, `open-pis`, `close-pis`, `close-lams`, `close-binders`), `kernel/env.kc` (`projectable?`, `structure-like?`, `inductive-prop?`, `ctor-num-fields`), and the inductive branches of `kernel/reduce.kc`, `kernel/infer.kc`, and `kernel/defeq.kc`.
Specification: `SPECIFICATION.md §4.9`, `§5.1`, `§6.1`, `§7.7`, and `kernel/encoding.md §5–§7` (ENC-8).
Dependencies: `O-ENV-1` (`doc/proofs/O-ENV.md`), `O-LVL-1/2` (`doc/proofs/O-LVL.md`), `O-SUB-1/2/3` (`doc/proofs/O-SUB.md`), `O-CORE` (`O-STR-1`, `O-RED-1`, `O-CONV-1`, `O-INF-1`), `O-DECL-1` (`doc/proofs/O-DECL.md`), `O-QUOT-1` (`doc/proofs/O-QUOT.md`), and `O-LIT-1` (`doc/proofs/O-LIT.md`); nested blocks (`nest = (Some tr)`) delegate to `O-NEST-1`.

---

## 1. O-IND-1: telescope helpers and type checks (`context.kc`, `inductive.kc:249-338`)

### Lemma 1.1 (Telescope opening and closing, `kernel/context.kc:119-170`)
Let `s` satisfy CTX-OK (`O-CORE` Lemma 1.3) with depth `d`.
1. **`push-locals s tys`:** if `tys = [t₀, …, t_{n-1}]` with `LC(tᵢ, 0)` and `fvar-bound(tᵢ) ≤ d + i`, then `(push-locals s tys)` satisfies CTX-OK with depth `d + n` and locals `d + i ↦ (LocalDecl tᵢ)`.
2. **`open-pis s e`:** if `LC(e, 0)` and `fvar-bound(e) ≤ d`, then `(open-pis s e) = (MkPair s' body)` where `e = Π (x_d : A_d) … (x_{d+n-1} : A_{d+n-1}), body` (manifest `Pi` prefix), `body` is not a `Pi`, `s'` satisfies CTX-OK with depth `d + n`, and `LC(body, 0)` with `fvar-bound(body) ≤ d + n` (by induction on the `Pi` prefix and `O-SUB-1`).
3. **`close-binders s lo k body pi` (`close-pis`, `close-lams`):** if `0 ≤ lo ≤ d`, every local of level `j ∈ [lo, d - 1]` is `(LocalDecl A_j)`, `LC(body, 0)`, and `fvar-bound(body) ≤ d`, then by induction on `k - lo + 1` (from `k = d - 1` down to `lo`) and `O-SUB-2` (Theorem 4.1), `(close-pis s lo body)` (resp. `close-lams`) returns `Π (x_lo : A_lo) … (x_{d-1} : A_{d-1}), body` (resp. `λ …`) with `LC(_, 0)` and `fvar-bound ≤ lo` (ENC-8).

### Theorem 1.2 (`O-IND-1`: `check-types`, `check-more-types`, `check-type`, `open-params`, `open-indices`)
Assume `s0 = (Scope env us ·)` with `env` satisfying ENC-5/ENC-6, `us` distinct ENC-1 names, `p ≥ 0`, and `types` non-empty with every type closed (`check-block-closed`).
If `(check-types s0 us p names types)` returns `(Block us p names pctx ℓ infos (Nil))`, then:
1. For every type `t_j = (IndType name_j ty_j ctors_j)`:
   - `env; us; · ⊢ ty_j : Sort s_j` (`ensure-sort s0 (infer s0 ty_j)`, `O-INF-1` — **I-TYPE**);
   - `open-params` (`inductive.kc:307-319`) unfolds `ty_j` by `whnf` (`O-RED-1`) at each of the `p` parameter binders, verifying `ty_j` has at least `p` binders (**I-TYPE**), and for `j ≥ 2` checks `(defeq s d r)` against the `i`-th parameter type `r` of the first type (**I-MUTUAL**, `O-CONV-1`), pushing `(LocalDecl r)` so every type uses the exact parameter context `pctx` (levels `0 … p-1`, ENC-8);
   - `open-indices` (`inductive.kc:327-331`) unfolds the remaining binders by `whnf` and requires the body to be `(Sort ℓ_j)` (**I-TYPE**);
   - `tele_j = (close-pis si p (Sort ℓ_j))` satisfies ENC-8 (`LC(_, 0)`, `fvar-bound ≤ p`, Lemma 1.1) and `nindices_j = depth(si) - p`.
2. For every `j ≥ 2`, `check-more-types` (`inductive.kc:262-270`) checks `(level-equiv ℓ_j ℓ)` (`O-LVL-1` — **I-MUTUAL**). ∎

---

## 2. O-IND-2: constructor checks (`inductive.kc:467-675`)

In `check-block`, `env1 = (stage-types env blk0 (False) (False) (Nil))` adds each `I_j` (fresh by `I-FRESH`, `O-ENV-1`) as `(InductiveK p nidx names (ctor-names cs) …)`.

### Theorem 2.1 (`O-IND-2`: `check-ctors`, `check-ctor`, `ctor-params`, `ctor-fields`, `positivity`, `nested?`, `block-occurrence`, `check-result`)
If `(check-ctors env1 blk0)` returns `ctors`, then for every constructor `c = (IndCtor name ty)` of type `I_owner`:
1. **I-CTOR:** `ensure-sort s1 (infer s1 ty)` derives `env1; us; · ⊢ ty : Sort s` (`O-INF-1`). `ctor-params` (`inductive.kc:527-536`) strips `p` **manifest** `Pi` binders (no reduction), checks `(defeq s d pt)` against parameter `i` of `pctx` (`O-CONV-1`), and opens them as `(FVar 0) … (FVar (p-1))` (`O-SUB-1`), yielding `ctele` satisfying ENC-8.
2. **I-UNIV:** `ctor-fields` (`inductive.kc:549-562`) strips each manifest field binder `d` of `ctele`, derives `sl = ensure-sort s (infer s d)` (`O-INF-1`), and checks `(or (level-equiv lvl (Zero)) (level<= sl lvl))` (`O-LVL-1`).
3. **I-POS and I-NESTED:** For each field `d`, `positivity s blk d 0` (`inductive.kc:578-594`) reduces `w = whnf s d` (`O-RED-1`):
   - if `¬(mentions? w names)`, returns `(NotRec)` (no block type occurs);
   - if `w = (Pi dom body)`, rejects if `(mentions? dom names)` (no negative occurrence), else recurses on `(open-body body (scope-depth s))` with `nys + 1`;
   - otherwise calls `block-occurrence blk w` (`inductive.kc:625-644`): if the head is `I_j ∈ names`, it requires `ls = params-as-levels us`, `|args| = p + nindices(I_j)`, `(take p args) = (fvar-range 0 p)` (exact parameter variables), and no block type in `(drop p args)`, returning `(Rec nys j)` (else aborts `(Reject)`). If the head is not a block type, `nested? s w names` (`inductive.kc:603-612`) checks whether the head is an `InductiveK` of `E` with a block type in its first `p` arguments: if so, aborts `(Unsupported)` (reduction-exposed nesting, **I-NESTED**); else aborts `(Reject)`.
4. **I-RESULT:** `check-result` (`inductive.kc:668-675`) verifies that the body `res` (syntactically, no reduction) has head `I_owner` and satisfies `block-occurrence blk res` with `j = owner`, returning the index arguments `idx`. ∎

---

## 3. O-IND-3: derived flags (`inductive.kc:685-757`)

### Theorem 3.1 (`O-IND-3`: `block-rec?`, `block-reflexive?`, `large-elim?`, `k-like?`)
Given `blk` with its checked `CtorInfos`:
1. `(block-rec? blk)` (`inductive.kc:685-690`) returns `(True)` iff some constructor has a field whose positivity is `(Rec _ _)` (by De Morgan's law on `not (all? …)`).
2. `(block-reflexive? blk)` (`inductive.kc:698-704`) returns `(True)` iff some constructor has a field with `(Rec nys _)` and `nys ≠ 0` (i.e., `nys ≥ 1`, non-empty `ys` telescope).
3. `(large-elim? blk)` (`inductive.kc:714-741`) returns `(True)` iff either `(level<= (Succ (Zero)) lvl)` (`1 ≤ ℓ` for all valuations, `O-LVL-1`), or `|types| = 1` and either `ctors = (Nil)` or `ctors = [c]` where `fields-elim-ok?` verifies for every field `i` (level `p + i`) that `(level-equiv sl_i (Zero))` (`sl_i == 0`) or `(FVar (p + i)) ∈ result-idx` (**I-ELIM**).
4. `(k-like? blk)` (`inductive.kc:749-757`) returns `(True)` iff `(level-equiv lvl (Zero))` (`ℓ == 0`, `O-LVL-1`), `|types| = 1`, and `ctors = [c]` with `nfields(c) = 0` (**I-K**). ∎

---

## 4. O-IND-4: recursor generation and self-check (`inductive.kc:771-1174`)

### Theorem 4.1 (`O-IND-4`: `generate-recursors`, `self-check`, `rules-typed?`)
In `generate-recursors env2 blk elim k axioms` (`inductive.kc:857-865`):
1. **Elimination universe (`elim-name`, `inductive.kc:771-823`):** if `large = (True)`, `elim = (Some u)` with `u` a valid name not in `us` (either the agreed first universe parameter of all `RecClaim`s, or a fresh `u`/`u_i`), giving `rec-us = (Cons u us)` (pairwise distinct) and `elim-level = (Param u)`. If `large = (False)`, `elim = (None)`, `rec-us = us`, and `elim-level = (Zero)`.
2. **Context layout and generated objects (`inductive.kc:867-1132`):**
   - `s0` holds the `p` parameters at levels `0 … p-1`.
   - `push-motives` pushes `m = |types|` motives at levels `p … p+m-1`, with `motive_j : Π (is : X_j) (t : I_j.{us} ps is), Sort elim-level` (`motive-type`, closed to `fvar-bound ≤ p` by Lemma 1.1).
   - `push-minors` pushes `|ctors|` minor premises at levels `p+m … q-1` (`q = p + m + |ctors|`), with `minor_i : Π (bs : F_i) (ihs …), motive_{owner} idx_i (c_i.{us} ps bs)` (`minor-type`, `push-ihs`, `ih-type`).
   - For each type `I_j`, `gen-rec` builds `I_j.rec.{rec-us}` (`RecK`) with type `Π ps motives minors (is : X_j) (t : I_j.{us} ps is), motive_j is t` (`close-pis st 0 …`, closed), rules `(Rule n nf rhs)` for each constructor `c_i` of `I_j` (`gen-rule`: `rhs = λ ps motives minors bs, minor_i bs (λ ys, I_m.rec.{rec-us} ps motives minors idx' (b ys))…`, closed via `close-lams sf 0 …`), and corresponding rule types `rt_i = Π ps motives minors bs, motive_j idx_c (c_i.{us} ps bs)` (`rule-types`).
3. **Runtime self-check (`self-check`, `rules-typed?`, `inductive.kc:1146-1173`):**
   After `env3 = (stage-recs env2 gens)`, `self-check` verifies in `env3` for every generated recursor `c` and every rule `(Rule ctor nf rhs)` with rule type `rt`:
   - `whnf s (infer s (constant-type c)) = (Sort l)` (`O-INF-1`, `O-RED-1`: the recursor type is a well-formed type in `env3`);
   - `(defeq s (infer s rhs) rt) = (True)` (`O-INF-1`, `O-CONV-1`: `env3; rec-us; · ⊢ rhs : rt`).
   Any failure aborts `(MatchFailure)`. Hence every installed recursor is well-typed and every iota rule RHS has the exact rule type required for **R-IOTA** to preserve typing! ∎

---

## 5. O-IND-5: I-EXPORT comparison and environment installation (`inductive.kc:90-135, 1187-1441`)

### Theorem 5.1 (`O-IND-5`: `check-inductive`, `check-block`, `compare-claims`)
For a non-nested block (`nest = (None)`):
1. `check-block-fresh` (`inductive.kc:196-202`) verifies `types ≠ (Nil)`, every type, constructor, and recursor name is absent from `env` (`O-ENV-1`), and all names are pairwise distinct (**I-FRESH**).
2. `check-uparams` (`O-DECL-1`, **D-UPARAMS**), `check-num-params` (`p ≥ 0`), and `check-block-closed` (**I-CLOSED**) run before `check-block`.
3. `block-axioms` (`inductive.kc:424-456`) collects every constant (and literal expansion via `expr-dependencies`) occurring in all types and constructor types, removes the block's own type names, and builds the strictly increasing transitive assumption set (ENC-7) with `allowed-assumptions` (`O-DECL-1`).
4. `compare-claims` (`inductive.kc:1187-1441`) checks `(NoClaims)` trivially, and for `(Claims tcs ccs rcs)`:
   - `compare-types`: exact length `|tcs| = |types|` and syntactic `equal` on all 10 fields of each `TypeClaim` against the derived data (`name`, `us`, `ty`, `p`, `nidx`, `names`, `ctor-names`, `nnested = 0`, `is-rec`, `is-refl`).
   - `compare-ctors`: exact length `|ccs| = |ctors|`, every claim names a derived constructor with `equal` on all 6 fields, and `(distinct? (ctor-claim-names ccs))` ensures a bijection.
   - `compare-recs`: exact length `|rcs| = |gens|`, for each generated recursor exactly one `RecClaim` with its name (`rec-claims-named`), `equal` on all metadata fields and rule count/constructor order/`nfields`, and `claimed-expr=` on the recursor type and every rule RHS.
   - `claimed-expr=` (`inductive.kc:1430-1441`): if not syntactically `equal`, checks `check-closed claimed`, type-checks `claimed` (`defeq(infer claimed, rt)` or `ensure-sort(infer claimed)`, preventing proof-irrelevance from equating an ill-typed claim, R-IND-1), and then checks `defeq claimed generated` (`O-INF-1`, `O-CONV-1`).
5. **ENV-1 / R-IND-1:** `env3` is built exclusively from the kernel-derived objects (`stage-types`, `stage-ctors`, `stage-recs`), never from `claims`, and satisfies ENC-5 and ENC-6 (`O-ENV-1`). ∎

---

## 6. O-IND-6: inductive reductions, projections, and eta (`env.kc`, `reduce.kc`, `infer.kc`, `defeq.kc`)

1. **`projectable?` (`env.kc:164-180`):** returns `(Some (MkPair ind cinfo))` iff `name` is an `InductiveK` of `env` with `nidx = 0` and `ctors = [c]` where `c` is a `CtorK` in `env` (recursive blocks permitted, ADR-033, R-PROJ-1).
2. **`structure-like?` (`env.kc:188-196`):** returns `(projectable? env name)` only when `is-rec = (False)` (non-recursive structures only, R-PROJ-1).
3. **`inductive-prop?` (`env.kc:216-223`) and `struct-prop?` (`reduce.kc:304-306`):** `inductive-prop?` instantiates the declared result level `lvl` of `InductiveK` with `ls` (checking `|ls| = |us|`, else `MatchFailure`) and tests `(level-equiv _ (Zero))` (`O-LVL-1`, `O-LVL-2`). `struct-prop?` takes `(or (inductive-prop? …) (proposition? s ty))`, conservatively detecting propositions even when reduction would be required (R-PROP-1).
4. **Inductive rules:** Soundness of `proj-step` (`R-PROJ`), `const-step`/`iota-step`/`k-major`/`eta-major`/`eta-expand` (`R-IOTA`, `R-IOTA-K` with index check R-K-5, `R-IOTA-ETA` guarded by `structure-like?` and `not (struct-prop?)`), `quot-step` (`R-QUOT`), `infer-proj`/`proj-fields` (`T-PROJ` with Prop restriction R-PROP-1), `structural` (`C-PROJ`), `eta-struct?`/`projs-defeq?` (`C-ETA-STRUCT`), and `unit-like?` (`C-UNIT`) are proved in `doc/proofs/O-CORE.md` §3 and `doc/proofs/O-QUOT.md` §3, using the derived `InductiveK`/`CtorK`/`RecK` invariants of Theorems 1.2–5.1. ∎

---

## 7. Obligation status

Every function listed under `O-IND-1`, `O-IND-2`, `O-IND-3`, `O-IND-4`, `O-IND-5`, and `O-IND-6` in `CORRECTNESS.md` has been proved against its CONTRACT header and `SPECIFICATION.md §4.9, §5.1, §6.1, §7.7`. No contract gap or discrepancy was found.
