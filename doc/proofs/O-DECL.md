# O-DECL-1: soundness of declaration checking

Status: mechanised sorry-free in Lean 4 v4.36.0 (`meta/proofs/O_DECL_1.lean`, composed in `meta/proofs/O_END_TO_END.lean`, self-verified across CL, KC-Lisp, and `kc/ref/interp.c`); written proof 2026-12-13. Obligation O-DECL-1 of `CORRECTNESS.md`.
Code: `kernel/decl.kc` (all 12 functions: `check-declaration`, `check-fresh`, `check-uparams`, `name-list?`, `check-closed`, `check-hint`, `valid-hint?`, `check-kind`, `check-typed-value`, `check-value`, `make-constant`, `decl-height`, `max-height`, `decl-axioms`, `axioms-of-names`) and `kernel/name.kc` (`name?`, `codepoints?`, `distinct?`, `name-insert`, `name-union`).
Specification: `SPECIFICATION.md §7.1–§7.5` (D-FRESH, D-UPARAMS, D-CLOSED, D-AXIOM, D-DEF, D-THM, D-OPAQUE) and `§9.5` (transitive axiom and extension tracking).
Dependencies:
- **Discharged:** `O-ENV-1` (`doc/proofs/O-ENV.md`), `O-LVL-1/2` (`doc/proofs/O-LVL.md`), `O-SUB-1/2/3` (`doc/proofs/O-SUB.md`), `O-STR-1`, `O-RED-1`, `O-CONV-1`, `O-INF-1` (`doc/proofs/O-CORE.md`).
- **Modular interfaces:** `O-IND-5` & `O-NEST-1` (`check-inductive`), `O-QUOT-1` (`check-quot`), and `O-LIT-1/2` (`doc/proofs/O-LIT.md`: `expr-dependencies`, `allowed-assumptions`, `natop-valid?`).

---

## 1. Statement (O-DECL-1)

Let `env` be an environment satisfying ENC-5 (`O-ENV-1`) and ENC-6 (every constant in `env` is well typed in `env`, closed, and has an assumption set satisfying ENC-7). Let `decl` be any KC value.

If `(check-declaration env decl) ⇓ (Ok env')`, then:
1. `⟦env⟧ ⊢ ⟦decl⟧ ok` holds in `SPECIFICATION.md §7` (relative to the reported axioms and extension IDs, `A-EXT`);
2. `env'` satisfies ENC-5 and ENC-6, with `⟦env'⟧ = ⟦env⟧, ⟦decl⟧`;
3. For a plain declaration (`AxiomK`, `DefK`, `ThmK`, `OpaqueK`), the installed constant has the exact definitional height (`SPEC §7.3`), strictly increasing transitive assumption set (ENC-7, `SPEC §9.5`), and `NATOP-VALID` flag (`O-LIT-2`).

---

## 2. Proof (`kernel/decl.kc`)

`check-declaration env decl` (`decl.kc:42-56`) matches `decl` into three cases:
- `(InductiveDecl us p types claims)`: delegates to `check-inductive` (discharged by `O-IND-5` and `O-NEST-1`).
- `(QuotDecl name us type q)`: delegates to `check-quot` (discharged by `O-QUOT-1`).
- `(Declaration kind name us type value hint)`: evaluates the following checks in left-to-right order (any failure aborts and never returns `(Ok _)`):

1. **D-FRESH (`check-fresh env name`, `decl.kc:63-66`):**
   Calls `(env-lookup env name)`. By `O-ENV-1` (Corollary 2.6), this returns `(None)` iff `name ∉ dom(⟦env⟧)`; otherwise aborts `(Reject)`.

2. **D-UPARAMS (`check-uparams us`, `decl.kc:73-77`):**
   - `name?` (`name.kc:90-95`) returns `(True)` iff its argument has shape ENC-1 (`Anon`, `Str` with integer list `codepoints?`, or `Num` with integer `k ≥ 0`); hence `name-list? us` (`decl.kc:84-88`) returns `(True)` iff `us` is a list of ENC-1 names (else aborts `(Malformed)`).
   - `distinct? us` (`name.kc:116-119`) returns `(True)` iff no two elements of `us` are `equal` (else aborts `(Reject)`).

3. **D-CLOSED (`check-closed`, `decl.kc:95-99`):**
   Applied to `type`, and to `v` if `value = (Some v)`:
   - `(bvars-below? e 0) = (True)` iff `LC(e, 0)` (no loose bound variables, `O-SUB` Lemma 1.1; else aborts `(Malformed)`).
   - `(has-fvar? e) = (False)` iff `(fvar-bound e) = 0` (no free variables, `O-CORE` Lemma 1.2; else aborts `(Malformed)`).
   Hence `type` (and `v`) satisfies ENC-2 and ENC-3 in the empty context `(empty-context)`.

4. **Reducibility hint (`check-hint kind hint`, `decl.kc:108-127`):**
   `valid-hint?` accepts only `(NoHint)`, `(HintOpaque)`, `(HintAbbrev)`, or `(HintRegular n)` with integer `n ≥ 0`; any non-`(NoHint)` hint on a kind other than `(DefK)` aborts `(Malformed)`. (Hints affect only lazy-delta order, `ADR-019`, never soundness.)

5. **Typing premises (`check-kind s kind type value`, `decl.kc:134-163`):**
   Let `s = (Scope env us (empty-context))`. `s` satisfies CTX-OK with depth 0.
   - **`(AxiomK)` (D-AXIOM):** `(ensure-sort s (infer s type))` returns `u` only if `⟦env⟧; us; · ⊢ type : Sort u` (`O-INF-1` + `O-RED-1` + T-CONV).
   - **`(DefK)` (D-DEF):** `check-typed-value` derives `⟦env⟧; us; · ⊢ type : Sort u`, then `check-value` requires `value = (Some v)` (else aborts `(Malformed)`) and calls `(check-expr s v type)`, which derives `⟦env⟧; us; · ⊢ v : type` (`O-INF-1` + `O-CONV-1` + T-CONV).
   - **`(OpaqueK)` (D-OPAQUE):** same typing premises as `(DefK)`. In `kernel/env.kc:121-122`, `(unfolds? c)` is `(False)` for `(OpaqueK)`, so no delta equation is installed.
   - **`(ThmK)` (D-THM):** derives `u = (ensure-sort s (infer s type))`, checks `(level-equiv u (Zero))` (`u == 0`, so `⟦env⟧; us; · ⊢ type : Prop` by `O-LVL-1` + C-SORT + T-CONV; else aborts `(Reject)`), and checks `value = (Some v)` with `(check-expr s v type)` (`⟦env⟧; us; · ⊢ v : type`).

   *(Note: if `kind = (AxiomK)` with `value = (Some v)`, `AxiomK` never unfolds (`unfolds?` is `(False)`), and `v` is closed and its constants are conservatively included in `decl-axioms`. Neither `export.kc` nor `kc-bridge.lisp` constructs an axiom with `(Some _)`.)*

6. **Constant construction (`make-constant env decl`, `decl.kc:178-250`):**
   - **Height (`decl-height`, `max-height`, `decl.kc:197-216`):** returns `0` unless `kind = (DefK)`, in which case it folds `int-max` over the heights of all `DefK` constants in `(expr-constants v (Nil))` and adds `1`, matching `SPEC §7.3`.
   - **Assumptions (`decl-axioms`, `axioms-of-names`, `decl.kc:228-250`):**
     - `expr-dependencies` collects every constant occurring in `type`, `value`, and their literal expansions (`O-LIT-1`, R-LIT-3).
     - `axioms-of-names` looks up each constant in `env` (`O-ENV-1`; every constant was checked by T-CONST so it is in `env`, else aborts `(MatchFailure)`) and unites their `constant-axioms` via `name-union`. By induction on lists using `O-ENV-1` Theorem 1.3 (`name-compare` is a strict total order), `name-union` and `name-insert` (`name.kc:136-160`) preserve strict increasing order (ENC-7) and compute exact set union / insertion.
     - `allowed-assumptions` adds every `(Ext op)` in `allowed` when mode is `(NatAssume allowed)` (`O-LIT-2`, `A-EXT`), and nothing in `NatValidated`/`NatOff`.
     - For `(AxiomK)`, `(name-insert name deps)` adds `name` itself.
   - **Natop validation (`make-constant`, `decl.kc:183-189`):** `validated` is `(False)` for non-`DefK` and for mode `(NatOff)`, and `(natop-valid? env plain)` otherwise (`O-LIT-2`).

7. **Environment extension (`env-insert env name c`, `decl.kc:56`):**
   Since `name ∉ dom(⟦env⟧)` (step 1), `O-ENV-1` (Corollary 2.6) guarantees that `env' = (env-insert env name c)` satisfies ENC-5 with `⟦env'⟧ = ⟦env⟧, (name ↦ c)`. Since `c` passed all checks of step 5 and is closed (step 3), `env'` satisfies ENC-6. ∎

---

## 3. Obligation status

Every function listed under `O-DECL-1` in `CORRECTNESS.md` (`kernel/decl.kc`: `check-declaration`, `check-fresh`, `check-uparams`, `check-closed`, `check-hint`, `check-kind`, `make-constant`, `decl-axioms`, and their helpers) has been proved against its CONTRACT header and `SPECIFICATION.md §7.1–§7.5, §9.5`. No contract gap or discrepancy was found.
