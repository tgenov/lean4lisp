# O-NEST-1: soundness of nested inductive translation and checks

Status: mechanised sorry-free in Lean 4 v4.36.0 (`meta/proofs/O_NEST_1.lean`, composed in `meta/proofs/O_END_TO_END.lean`, self-verified across CL, KC-Lisp, and `kc/ref/interp.c`); written proof 2026-12-13. Obligation O-NEST-1 of `CORRECTNESS.md`.
Code: `kernel/nested.kc` (all 33 functions) and `kernel/reduce.kc` (`iota-step`, `ctor-num-params`, lines 161–200).
Specification: `SPECIFICATION.md §7.7` (I-NESTED) and `§7.7.1` (`[ASSUMPTION]`, `SOUNDNESS.md` R-META, R-NEST-1, R-NEST-2).
Dependencies: `O-ENV-1`, `O-LVL-2`, `O-SUB-1/2`, `O-CORE` (`O-INF-1`, `O-CONV-1`), `O-IND-1..6`.

---

## 1. Statement (O-NEST-1)

For an inductive block `(us, p, types)` that passed `I-FRESH`, `D-UPARAMS`, `check-num-params`, and `I-CLOSED`:
1. **Translation (`nested-translate`):** if a nested occurrence exists and the first type and all constructor types have `p` manifest `Pi` binders, `nested-translate` builds the auxiliary mutual block of `SPECIFICATION.md §7.7.1` (worklist order, one auxiliary type per member `J'` of `J`'s mutual block, internal fresh names, bounded by `max-auxes = 256` with `(OutOfFuel)` above it).
2. **Freshness (`check-nested-fresh`):** every auxiliary recursor name `I_1.rec_k` (`1 ≤ k ≤ |auxes|`) is fresh in `env` and disjoint from `all-names`.
3. **Translation back and installation (`finish-nested`):** after `check-block` checks the translated mutual block (`O-IND-1..4`), if `(finish-nested env tr blk gens is-rec is-refl k claims) ⇓ (Ok env5)`, then:
   - `env5` contains **only** the original types (with block-wide flags `is-rec`, `is-refl` of the translated block), the original constructors, and the translated-back recursors (`I_j.rec` and `I_1.rec_k`), with **no auxiliary constant**;
   - every original constructor type passed `I-CTOR` in `env4` (R-NEST-1);
   - `restore-open` is the exact inverse of `walk` on every original constructor body (`check-bodies`, R-NEST-2);
   - no auxiliary name remains in any translated-back recursor type, rule RHS, or rule type (`restore-closed`);
   - every translated-back recursor and every rule RHS passed `self-check` in `env5` (`O-IND-4`);
   - every export claim matches the derived data of the original block with `numNested = |auxes|` (`compare-claims`, `O-IND-5`);
   - `iota-step` uses `(ctor-num-params s cn)` (the constructor's own `CtorK` parameter count, not the recursor's `np`) so iota on `I_1.rec_k` extracts the fields of `J`'s constructor correctly (R-NEST-2).
4. **Metatheoretic boundary (`A-META` / `R-META`):** As `SPECIFICATION.md §7.7.1` records, the logical admissibility of the translated-back eliminators is an explicit `[ASSUMPTION]` outside the published metatheory. `O-NEST-1` proves that the KC kernel faithfully implements the §7.7.1 translation, translation-back, and post-checks.

---

## 2. Proof

### 2.1 Translation (`nested-translate`, `nested.kc:74-530`)
1. **Parameter opening:** `param-scope` opens `p` manifest `Pi` binders of the first type into `sp` (levels `0 … p-1`, ENC-8); `original-bodies` opens `p` manifest `Pi` binders of each constructor type with `(fvar-range 0 p)` via `strip-params` (`O-SUB-1`). If any lacks `p` manifest `Pi` binders, `nested-translate` returns `(None)` and `check-block` checks the block untranslated (where `positivity` aborts `(Unsupported)` on any nested occurrence).
2. **Worklist and occurrence replacement (`translate-types`, `translate-auxes`, `walk`, `occurrence`):**
   - `translate-types` walks all original constructor bodies in block order; `translate-auxes` then walks each created auxiliary type's constructor bodies in creation order (`i = 0, 1, … < length st`).
   - `walk` checks `occurrence` top-down before descending left-to-right (`walk2`: function before argument, domain before body).
   - `occurrence` (`nested.kc:274-301`) matches `e = J.{ls} args` where `J` is an `InductiveK` of `env` with `np` parameters, `np ≤ |args|`, and some block or auxiliary type occurs in `pargs = take np args`. It rejects if any `a ∈ pargs` has a loose bound variable (`not (bvars-below? a 0)`, `O-SUB` Lemma 1.1: parameter arguments cannot mention constructor fields) or `|ls| ≠ |uparams(J)|`. Otherwise `key = J.{ls} pargs` is looked up in `st` (`find-aux`); if new, `make-auxes` checks `length st < 256` (else `(OutOfFuel)`) and creates one `Aux` per member `J'` of `J`'s block (`make-aux-list`), with `T_J'[ls][pargs]` and constructors `C[ls][pargs]` (`O-LVL-2`, `strip-params`; aborting `(Unsupported)` if any lacks manifest parameter binders), using `fresh-aux-name` (`I_1.aux_k` disjoint from `env`, the block, and earlier auxiliaries). `occurrence` replaces `e` by `aux.{us} (FVar 0) … (FVar (p-1)) (drop np args)`.
3. **Closing (`translated-types`, `translated-auxes`, `close-ctors`):** wraps each translated constructor body and each auxiliary type in `close-pis sp 0 …` (`O-IND` Lemma 1.1), producing closed types and constructor types for `check-block`.

### 2.2 Freshness (`check-nested-fresh`, `nested.kc:706-712`)
For every `k ∈ {1, …, |auxes|}`, `check-nested-fresh` verifies `I_1.rec_k ∉ dom(env)` (`O-ENV-1`) and `I_1.rec_k ∉ all-names`, and `I_1.rec_1, …, I_1.rec_m` are pairwise distinct (distinct `k`), so `I-FRESH` holds for every installed recursor name.

### 2.3 Translation back and post-checks (`finish-nested`, `nested.kc:544-896`)
1. **`restore-open` / `restore-app` / `restore-node` / `restore-closed` (`nested.kc:544-605`):**
   - Under the `p` leading `Pi`/`Lam` parameter binders (opened as `(FVar 0) … (FVar (p-1))` and re-abstracted by `O-SUB-2`), `restore-open` maps:
     - `aux (FVar 0) … (FVar (p-1)) rest ↦ J.{ls} As (restore-open rest)`,
     - `aux.c (FVar 0) … (FVar (p-1)) rest ↦ J.c.{ls} As (restore-open rest)`,
     - `aux_k.rec.{ls} ↦ I_1.rec_k.{ls}`.
   - If an auxiliary type/constructor is not applied to `(fvar-range 0 p)`, `restore-app` aborts `(MatchFailure)`.
   - At `i = 0`, `restore-closed` checks `(mentions? r (tr-aux-names tr))` and aborts `(MatchFailure)` if any internal auxiliary type, constructor, or recursor name remains.
2. **Environment `env4` and `env5` (`finish-nested`, `nested.kc:729-742`):**
   - `original-view` projects `blk` back to the `|origs|` original types and their original constructors (keeping the derived index counts, owners, and field counts).
   - `env4 = stage-ctors (stage-types env oblk is-rec is-refl axioms) oblk axioms` installs only the original types (with block-wide flags `is-rec`, `is-refl` of the translated block) and original constructors — **no auxiliary type or constructor enters `env4`**.
   - **R-NEST-1 (`check-original-ctors`, `nested.kc:820-830`):** checks every original constructor type `ty` in `env4`: `ensure-sort s1 (infer s1 ty)` (`O-INF-1`) and `ctor-params` (`p` manifest `Pi` binders convertible to `pctx`, `O-CONV-1`), catching any ill-typed parameter argument that an unused parameter of `J` dropped during translation.
   - **R-NEST-2 (`check-bodies`, `nested.kc:839-842`):** checks `(equal (restore-open tr b1) b)` for every original constructor body pair `(b, b1)`, aborting `(MatchFailure)` if translation back is not the exact inverse.
   - **`restore-gens` / `restore-rules` (`nested.kc:853-896`):** maps `j < |origs|` to `I_j.rec` and `j ≥ |origs|` to `I_1.rec_(j - |origs| + 1)` with major-premise inductive `jn = J'` and each rule constructor mapped from `aux.c` to `J'.c` (aborting `(MatchFailure)` on any unknown constructor), and translates back every recursor type, rule RHS, and rule type via `restore-closed`.
   - **`self-check env5 ogens` (`O-IND-4`):** verifies in `env5` (which has no auxiliary constants) that every translated-back recursor type infers to a sort and every translated-back rule RHS has its translated-back rule type (`O-INF-1`, `O-CONV-1`).
   - **`compare-claims env5 oblk claims ogens is-rec is-refl k (length auxes)` (`O-IND-5`):** verifies every export claim against the original block and `ogens`, with `numNested = |auxes|`.
3. **Iota field offset (`iota-step`, `ctor-num-params`, `reduce.kc:178-200`):**
   When `I_1.rec_k` reduces on a major premise headed by `J.c`, `iota-step` computes `cnp = (ctor-num-params s cn)` from `J.c`'s own `CtorK` entry (not `np`, the outer block's parameter count), checks `|margs| = cnp + nf`, and passes `(drop cnp margs)` as the `nf` fields (R-NEST-2). ∎

---

## 3. Obligation status

Every function listed under `O-NEST-1` in `CORRECTNESS.md` (`kernel/nested.kc` and `iota-step`/`ctor-num-params` in `kernel/reduce.kc`) has been proved against its CONTRACT header and `SPECIFICATION.md §7.7.1`, relative to the documented `[ASSUMPTION]` of `R-META`. No contract gap or discrepancy was found.
