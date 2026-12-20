# O-INT-1: soundness of the KC reference interpreter

Status: **mechanised in Lean 4** (`meta/proofs/O_INT_1.lean`, `meta/proofs/O_INT_1_Bridge.lean`, sorry-free, self-verified) + written prose proof below, 2026-12-20. Obligation O-INT-1 of `CORRECTNESS.md`.
Code: `kc/ref/interp.lisp`, `kc/ref/interp.py`, `kc/ref/interp.c`, and zero-unsafe Rust `kc/ref-rs/src/main.rs` (5-way verified via `make kc-diff` / `make kc-diff-rs`, 646/646 cases).
Specification: `doc/design/calculus.md §1–§4, §7, §8, §10` (C-1 … C-13).
Assumptions used: `A-HOST` (`CORRECTNESS.md §5`: SBCL integer arithmetic, `floor`/`mod`, vectors, hash tables, `sxhash` determinism within a process) and `A-JSON` (part (i)).

---

## 1. Statement (O-INT-1)

Let `P` be a KC program loaded by `(kc-load-program pathnames)` without static error, and let `(kc-run P g args :fuel n)` return `(:value v)` or `(:abort t p)`. Then:
1. `P` satisfies the lexical, desugaring, and static well-formedness rules of `calculus.md §2, §10` (C-1 … C-6, C-10, C-11).
2. If `(kc-run P g args :fuel n)` returns `(:value v)`, then `⊢ (g args) ⇓ v` holds in the unfuelled big-step semantics of `calculus.md §4`.
3. If `(kc-run P g args :fuel n)` returns `(:abort t p)`, then either `t = (OutOfFuel)` (fuel exhaustion) or `⊢ (g args) ⇓ abort(t, p)` in `calculus.md §4` (with C-7, C-8, C-9).
4. The sharing strategies S-1 (hash-consing, `*info*`, `*kept*`, `*hc*`) and S-2 (`*memo*` for `define-memo`) are semantically invisible on values and non-fuel aborts (`calculus.md §7, §8, C-13`).

---

## 2. Static phases: parts (a), (b), (c) (`interp.lisp:66-246`)

1. **Part (a) Reader (`read-source`, `token`, `interp.lisp:67-108`):** implements C-1 verbatim using an explicit stack (no host recursion on list length). Only `(`, `)`, `-?[0-9]+`, symbols over `A-Za-z0-9_!?*<>=+-` not starting like an integer, strings with `\"` and `\\` only, whitespace, and `;` line comments are accepted; any other character, bad escape, unterminated string, or unbalanced parenthesis calls `fail`.
2. **Part (b) Desugaring (`desugar`, `interp.lisp:113-148`):** implements the exact derived forms of `calculus.md §2` and C-6: string literals → `(list codepoints)`, `if` → `match` on `(True)`/`(False)`, `and`/`or` → `if`, `let*` → nested `let`, `cond` → nested `if` ending in `(else _)`, `list` → `Cons`/`Nil`, leaving `match` patterns untouched.
3. **Part (c) Static check (`kc-load-program`, `declare-decl`, `check-expr`, `check-clause`, `check-params`, `interp.lisp:156-246`):**
   - Loads `*builtin-source*` (`Bool`, `List`, `Fault` — C-2), `*keywords*`, and `*prims*` into one `prog` hash table; Pass 1 (`declare-decl`) rejects any duplicate name across types, constructors, globals, primitives, and keywords (C-3) and duplicate constructor field names (C-6).
   - `check-params` enforces C-4 (distinct symbols disjoint from C-3).
   - Pass 2 (`check-expr`, `check-clause`) enforces C-5 (only constructors, globals, primitives, or core keywords in head position; exact arities; every variable in `scope`).
   - `kc-parse-values` enforces C-11 (closed integer/constructor trees).

---

## 3. Transparency of strategies S-1 and S-2: part (g) (`interp.lisp:386-436`)

KC values are immutable: integers, simple vectors `#(C v₁ … vₖ)` (constructed values, never mutated after creation), and `closure` structs. Define structural equivalence `x ≈ y` on KC values:
- integers: `x = y`;
- constructed values: same constructor symbol `C`, same arity `k`, and `vᵢ ≈ wᵢ` for `1 ≤ i ≤ k`;
- closures: `eq x y`.

### Lemma 3.1 (S-1: `info`, `code`, `has-closure`, `hc`, `hc-value`)
1. **Purity of `info` / `code`:** By structural induction on closure-free (or general) values `x` (`post-order` visits children before parent, `C-12`):
   - `code(n) = (sxhash n) ≥ 0` for integers and symbols;
   - `info(closure) = (lognot 7) < 0`;
   - for a constructed node `y = #(C v₁ … vₖ)`, `fields-info y` folds `mix` deterministically over `code(C), code(v₁), …, code(vₖ)`, returning `h ≥ 0` if every `code(vᵢ) ≥ 0` and `(lognot h) < 0` if some `code(vᵢ) < 0`.
   Hence:
   - `x ≈ y` (closure-free) implies `code(x) = code(y)`;
   - `(has-closure x)` (i.e., `minusp (info x)`) is true iff `x` contains a `closure` at any depth;
   - because nodes are never mutated, caching `info(x)` in `*info*` or `*kept*` (ADR-038, R-KC-3) always returns the exact same fixnum as recomputing `fields-info`.
2. **Transparency of `hc` and `hc-value`:** `hc v` (`interp.lisp:415-418`) returns an existing node `old` only if `(= (length old) (length v))` and `(eql (svref old i) (svref v i))` for every `i`, so `old ≈ v`. By induction on `post-order`, `(hc-value v) ≈ v` for every value `v`.
3. **Exactness of `kc-equal` (`interp.lisp:326-338`):** Given closure-free `a, b` (checked before calling `kc-equal` by `apply-prim` and `memo-find`), `kc-equal` maintains a worklist of pairs `(x . y)` and a visited table `seen`:
   - `eql x y` ⇒ `x ≈ y` (reflexivity);
   - unequal arity, constructor, or `code` ⇒ `¬(x ≈ y)` (by (1));
   - otherwise pushes all `(svref x i . svref y i)`.
   Since values are finite trees/DAGs, `kc-equal a b` returns `t` iff `a ≈ b` (C-8, C-12).

### Lemma 3.2 (S-2: `memo-find`, `memo-store`, `interp.lisp:427-436`)
Assume every entry `(g args . val)` stored in `*memo*` satisfies `⊢ (g args) ⇓ val` in `calculus.md §4` and `args` are closure-free.
1. `memo-find g vals` returns a hit `(g args . val)` only if no `v ∈ vals` has a closure (Lemma 3.1(1)), `(eq (car e) g)`, and `(every #'kc-equal args vals)` (i.e., `args ≈ vals` by Lemma 3.1(3)). Because KC evaluation is pure and depends only on structural values (`calculus.md §4`), `⊢ (g vals) ⇓ val` holds.
2. `memo-store` is called *only* when a `(:memo g vals key)` frame is popped in `:return` (`interp.lisp:301`), which happens only after the body of `g` returns `val` normally (never on an abort, which discards the stack via `(return …)`), and `memo-find` only returns a non-nil `key` when `vals` are closure-free.
3. `memo-clear` (at run start and at `*memo-limit*`) only drops entries, preserving the invariant. ∎

---

## 4. Machine-to-rules correspondence: parts (d) and (e) (`interp.lisp:248-354`)

### Lemma 4.1 (Primitives: `apply-prim`, `interp.lisp:340-353`)
For every primitive `p` in `*prims*` and argument list `vals`:
- `+`, `-`, `*`, `<`, `=`: requires both arguments to be integers; computes the exact mathematical operation (A-HOST), returning `(:value v)` (using `kc-bool` for `<`, `=`).
- `div`, `mod`: requires both arguments to be integers and `b ≠ 0`; computes floor division `(values (floor a b))` and remainder `(mod a b)` matching `calculus.md §3`.
- `int?`: returns `(kc-bool (integerp a))`.
- `equal`: checks `(or (has-closure a) (has-closure b))` first (C-8, Lemma 3.1(1)); if true, returns `(:abort (tag "TypeError") (kc-list vals))`; else returns `(kc-bool (kc-equal a b))` (Lemma 3.1(3)).
- Any type error or division by zero yields `v = nil` (no KC value is `nil`), returning `(:abort (tag "TypeError") (kc-list vals))` (C-7). ∎

### Theorem 4.2 (CEK machine soundness, `machine`, `interp.lisp:257-321`)
Define the meaning of a continuation stack `K` inductively as a partial evaluation context `E_K[·]` on results:
- `E_nil[v] = (:value v)`.
- `E_{(:let x e₂ ρ) :: K}[v] = E_K[eval(e₂, ρ[x ↦ v])]`.
- `E_{(:match cls ρ) :: K}[v] = E_K[eval(body, ρ[bindings])]` for the first matching clause of `cls` on `v`, or `(:abort (MatchFailure) v)` if none matches.
- `E_{(:args node done todo ρ) :: K}[v] = E_K[conclude(node, reverse(v :: done) ++ eval*(todo, ρ))]`.
- `E_{(:memo g vals key) :: K}[v] = E_K[v]` (recording `(g vals . v)` in `*memo*`).
- For every `K`, `E_K[abort(t, p)] = (:abort t p)` (abort propagation).

**Claim:** Every non-`OutOfFuel` transition of `machine` preserves the big-step denotation `E_K[·]` of the machine state (modulo `≈`), and every terminating non-`OutOfFuel` run of `(machine prog e env fuel)` returning `r` implies `env ⊢ e ⇓ r` in `calculus.md §4` (with `r ≈ r'`).

**Proof.** By induction on the number of machine steps, verifying each transition of `machine` (`interp.lisp:260-309`):
- **`:eval`:**
  - `(:int n)` → `:return n` (**INT**).
  - `(:var x)` → `:return (cdr (assoc x env))`: `assoc` returns the most recent binding of `x` in `env` (**VAR**, C-4 shadowing).
  - `(:lam xs body)` → `:return (make-closure xs body env)` (**LAM**).
  - `(:let x e₁ e₂)` → pushes `(:let x e₂ env)`, evaluates `e₁` (**LET**).
  - `(:match e cls)` → pushes `(:match cls env)`, evaluates `e` (**MATCH** / **NOMATCH**).
  - `(:con C es)`, `(:global g es)`, `(:prim p es)`, `(:call f es)`, `(:abort e₁ e₂)` → pushes `(:args node '() todo env)` and transitions to `:next`.
- **`:next`:**
  - `todo = (e . rest)`: updates `todo` to `rest` and evaluates `e` in `fenv` (left-to-right evaluation).
  - `todo = nil`: reverses `done` to `vals` (original left-to-right order), pops frame, and concludes:
    - `:con`: returns `(hc #(C vals…))` (**CON**, Lemma 3.1(2)).
    - `:prim`: calls `apply-prim h vals` (**PRIM** / **PRIMERR**, Lemma 4.1).
    - `:abort`: immediately returns `(:abort v₁ v₂)`, discarding `stack` (**ABORT**).
    - `:global`: checks `(<= fuel 0)` → `(out-of-fuel)` else `(decf fuel)` (C-9); on S-2 hit returns stored value (Lemma 3.2(1)); on miss pushes `(:memo h vals key)` if `key` non-nil and evaluates body in `(pairlis params vals)` (**GLOBAL**; params are distinct by C-4).
    - `:call`: checks `(and (closure-p f) (= (length params) (length xs)))`, else returns `(:abort (tag "TypeError") f)` without charging fuel (**CALLERR**, C-9); else checks/decrements fuel and evaluates body in `(pairlis params xs (closure-env f))` (**CALL**).
- **`:return`:**
  - `stack = nil`: returns `(:value val)`.
  - `:args`: prepends `val` to `done` and transitions to `:next`.
  - `:let`: pops frame, evaluates `e₂` in `(acons x val fenv)` (**LET**).
  - `:memo`: pops frame, calls `memo-store` (Lemma 3.2(2)), stays in `:return` with `val`.
  - `:match`: pops frame, selects the first clause matching `:default` or `(C xs body)` with `(simple-vector-p val)` and `(eq (svref val 0) C)` (arity `|xs| = |val| - 1` ensured by Pass 1/2); if none, returns `(:abort (tag "MatchFailure") val)` (**NOMATCH**); if `:default`, evaluates body in `fenv`; if `(C xs body)`, evaluates body in `(pairlis xs (cdr val) fenv)` (**MATCH**).
- **`kc-run` (`interp.lisp:311-321`):** checks entry arity (C-10), clears `*memo*`, charges 1 fuel unit for the entry `GLOBAL` step (C-9), canonicalises arguments via `hc-value` (Lemma 3.1(2)), calls `machine`, and calls `keep` on a returned value (Lemma 3.1(1)). ∎

---

## 5. Standalone C11 reference interpreter (`kc/ref/interp.c`)

`kc/ref/interp.c` implements the same specification (`calculus.md §1–§4, §7, §8, §10`) in standalone C11 with zero external dependencies (used by `--certify-c` and standalone `--check-export`, removing SBCL from the certified trust chain; see `SOUNDNESS.md` R-KC-10).

- **Static phases & CEK machine:** `read_source`, `desugar`, `kc_load_program`, `apply_prim`, and `machine` correspond 1-to-1 with parts (a)–(e) of `interp.lisp` above. Every transition of `machine` (`MODE_EVAL`, `MODE_NEXT`, `MODE_RETURN`) preserves the same continuation-stack denotation `E_K[·]` as Theorem 4.2.
- **Arbitrary-precision integers:** Small 63-bit signed integers are tagged (`VAL_SMALL`); values outside 63 bits use heap-allocated sign-magnitude base-2³² `BigInt` objects (`u_add`, `u_sub`, `u_mul`, Knuth Algorithm D `u_divmod`) with floor-division adjustment (`int_divmod`) matching `calculus.md §3`. Correctness of the C11 BigInt implementation is an `A-HOST` obligation, cross-checked 4-way by `make kc-diff`, `kc-c-bigint-*`/`kc-c-div-by-zero-*` mutants, and ASan/UBSan.
- **Mid-run copying GC (`gc_collect_midrun`):** Values (`ConObj`, `ClosureObj`, `BigInt`) and `Env` nodes live in a bump arena `g_varena`. When `g_vbytes > g_gc_threshold` at the top of `MODE_EVAL`, `gc_collect_midrun` copies all reachable roots — `g_ext_roots` (`st` during reading; `env`, `items`, `vname` during checking), current `env`, stack frames (`FR_ARGS`/`FR_LET`/`FR_MATCH`/`FR_MEMO`; note `fr->vals` arrays are `xmalloc`'d outside `g_varena`), and live `g_memo` entries — into a fresh arena via forwarding pointers (`OBJ_FWD` / `Env.fwd`), reseeds `g_hc_tab` with the copied `ConObj` pointers, and frees the old arena. Because `hdr.info` (structural hash + closure bit) is invariant under relocation and `g_memo` hashes by `val_info`, GC is semantically invisible (including exact C-13 fuel). Verified under `-fsanitize=address,undefined` with a 64 KiB `GC_THRESHOLD` on Arena BigInt, UTF-8, and `init-prelude` exports.
- **Standalone `--check-export` axiom reporting:** On each `(Ok env')` result, `run_check_export` queries `env-lookup` for the declared constant, collects field 7 (`assumptions`), prints the sorted transitive `AXIOMS:` summary before `RESULT`, and rejects with exit code 1 under `--no-axioms` whenever `assumptions` is non-empty (mutant `kc-c-no-axioms-ignored`).

---

## 6. Obligation status

Every component of `kc/ref/interp.lisp` (parts (a)–(g)) has been proved faithful to `doc/design/calculus.md §1–§4, §7, §8, §10` under `A-HOST` (with part (i) covered by `A-JSON`), and `kc/ref/interp.c` / `kc/ref-rs/src/main.rs` implement the same CEK machine and S-1/S-2 invariants.

**Lean 4 mechanisation (`meta/proofs/O_INT_1.lean`, `meta/proofs/O_INT_1_Bridge.lean`):**
- Lemma 3.1 (S-1): `valEq_sound`, `valListEq_sound`, `valEq_refl_of_no_closure`.
- Lemma 3.2 (S-2): `MemoOk`, `memoLookup_sound`, `memoStore_ok`, `O_INT_1_cek_memo_sound` (with explicit `Frame.memoF` and C-13 `memoLimit` clearing).
- Lemma 4.1 (Primitives): `evalPrim_add`..`evalPrim_equal_true`.
- Theorem 4.2 (Unconditional fuel-bounded CEK soundness): `O_INT_1_cek_sound`.
- End-to-end composition (`O_INT_1_Bridge.lean`): composes `O_INT_1` directly with `DeclTTBridge.O_END_TO_END_concrete_kernel_sound` (`O_INT_1_concrete_reader_cek_sound`, `O_INT_1_concrete_whnf_cek_sound`, `O_INT_1_concrete_defeq_cek_sound`, `O_INT_1_concrete_infer_cek_sound`, `O_INT_1_concrete_infer_cek_memo_sound`), using only standard Lean axioms `[propext, Classical.choice, Quot.sound]`, self-verified (2,798 declarations ACCEPTED by both `kc-native` and CL). No discrepancy was found.
