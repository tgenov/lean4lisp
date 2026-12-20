# Prelude-Trust Soundness Boundary & "Prove-False" Analysis in Lean 4

**Status:** Complete empirical & source audit — 2026-12-20.  
**Toolchains & Sources Audited:**
- Local binaries: `leanprover/lean4:v4.36.0` (`lean` CLI & `leanchecker --from-export`), `lean4lisp-kc` (`build/kc-interp` + `kernel/*.kc`), `lean4lisp-cl` (`build/lean4lisp`), and `build/kc-variant-no-natop`.
- Upstream `leanprover/lean4` (`master`, including `v4.38.0-rc1` Kernel Renovation PRs `#16595` and `#16917`; issues `#188`, `#16734`, `#16780`).
- Upstream `leanprover/lean-kernel-arena` (`master` at `cfc4077`, all 13 active `3.2.0` checkers), `digama0/lean4lean`, `ammkrn/nanoda_lib`, `GasStationManager/SafeVerify`, and `project-numina/kimina-lean-server`.
- Reproducible scratch artifacts: `build/prove-false-investigation/01_*.lean` .. `06_*.lean`, `build/prove-false-investigation/checkers-bench/pr1-23-tests-matrix.json`, `test/data/no-trusted-prelude/`, and `arena/pr1-bad-prelude/tests/bad-prelude/` (submitted upstream as [`leanprover/lean-kernel-arena#510`](https://github.com/leanprover/lean-kernel-arena/pull/510)).

---

## 1. Executive Classification Matrix

Lean 4's kernel injects built-in typing and conversion rules for raw literals (`natVal`, `strVal`, and—starting in `v4.38.0-rc1`—`byteArrayVal`), `Nat.succ`, 14 binary `Nat.*` operations, `ByteArray.size`, `ByteArray.getAsNat!`, `String.toByteArray` projection, `Bool.true` reflection, and `Quot.lift` computation.

As established by Lean4Lisp's `no-natop` foundational census ([`doc/research/foundational-census.md`](foundational-census.md)), disabling `R-NATOP` across stock `Init` (`58,547` declarations) causes **804 hard `REJECTED [KERNEL-RULE]` type errors** (not fuel timeouts), because `Nat.div`, `Nat.mod`, `Nat.gcd`, and `Nat.bitwise` recurse through `WellFounded` definitions whose accessibility proofs contain `theorem` (`ThmK`) terms that Lean's kernel refuses to $\delta$-unfold. Consequently, **kernel bignum evaluation is not an optimization for definitional unfolding—it is an extra closed conversion axiom**.

| Threat Class | Reproducible Zero-Axiom `False`? | Upstream `lean4` Status | Real-World Exposure Today |
|---|---|---|---|
| **A. Stock `lean` CLI `prelude`-mode surface syntax** (`prelude` at line 1; zero `unsafe`, zero `extern`, zero axioms, zero metaprogramming) | **YES** — 11 forged `Nat.*` ops, 8-line empty `String` literal, and 17-line empty `Nat` literal via `OfNat` all exit `0` with `'contradiction_*' does not depend on any axioms`. | **By-design / Won't-Fix** (`lean4#188`, `lean4#16780`); official policy delegates prelude integrity to `lake check --paranoid` (`lake comparator`). | **Exposed** in raw-REPL / whole-file AI-math RL graders (e.g. `kimina-lean-server`-style `errors == [] && !sorry` checks that do not forbid `prelude` or enforce `import Init`). **Blocked** by `lake check --paranoid` and `SafeVerify` (`checkImportSuperset`). |
| **B. Standalone NDJSON export / external proof checkers** (`lean4export` 3.1.0 / 3.2.0 without pre-loaded `.olean` prelude) | **YES** — `leanchecker --from-export` (`v4.36.0`) accepts 20/24 `bad/` streams (11 forged `Nat.*` zero-axiom `False` proofs + 9 malformed `Nat`/`String` literal shapes). | `official`, `sokonanoda`, and `nano-lean` explicitly opt out (`declines: ["bad-prelude/*"]` in Arena). | **Live bugs in active non-declining Arena checkers:** `gruszka` and `pestka` trust `Nat.*` bodies once signature-checked (vulnerable to all 10 non-`add` `forged-nat-*-false` exports); `AITP` checks `NAT-SHAPE` and `NATOP-VALID` but omits `STR-SHAPE` on `safe` `String` declarations (vulnerable to `str-empty-type-lit` and `str-wrong-ctor-lit`). |
| **C. Standard `import Init` closed-input divergence & `Kernel.Environment.addDecl` metaprogramming** | **NO (`0` divergences found)** — All 14 `Nat.*` ops agree with `Init` propositional equations across `0/0`, `n/0`, `0%0`, `n%0`, `0^0`, `3-10`, `gcd 0 0`, multi-limb `bitwise`, and `2^100` shifts; `addDecl` rejects overwriting `Init` constants. | Sound under `import Init` + `lake check --paranoid` (`1 ^ 2^64` throws a clean `UINT_MAX` refusal rather than a wrong value). | **No upstream `leanprover/lean4` P0 bug exists** under genuine `Init`. Do **not** file duplicate prelude-spoofing issues on `leanprover/lean4`. |
| **D. New `v4.38.0-rc1` `ByteArray` & `String.toByteArray` kernel extensions (`lean4#16917`)** | **YES in `prelude` / `bad-prelude/`** — `*g_byte_array`, `*g_byte_array_size`, and `*g_byte_array_get_as_nat` use the same unchecked name matching in `type_checker.cpp`. | Same benign-prelude assumption in `official`. | New `3.2.0` `bad-prelude/` test surface for external checkers implementing `lean4#16917`. |

---

## 2. Stock `lean` CLI Surface-Syntax Reproducers (`prelude` Mode, `v4.36.0`)

All reproducers below are pure surface-syntax `.lean` files stored in `build/prove-false-investigation/` (zero `unsafe`, zero `partial`, zero `implemented_by`, zero `extern`, zero `axiom`, zero `run_meta`) and verified with `elan run leanprover/lean4:v4.36.0 lean <file>`.

### 2.1 Eight-Line Zero-Axiom `False` via 0-Constructor `String` Literal (`03_empty_string_lit_false.lean`)

```lean
prelude
set_option genCtorIdx false

inductive False : Prop
inductive String : Type

theorem contradiction_empty_string : False :=
  @String.rec (fun _ => False) "hello"

#print axioms contradiction_empty_string
```

**Observed CLI output:**
```text
'contradiction_empty_string' does not depend on any axioms
EXIT=0
```
**Why it works:** The parser elaborates `"hello"` directly to `Expr.lit (.strVal "hello")`. `type_checker::infer_lit` (`src/kernel/type_checker.cpp:310-316`) returns `Const("String", [])` without looking up `"String"` in `env()`. Eliminating that term with `String.rec` (which has 0 minor premises because `String` has 0 constructors) inhabits `False`.

### 2.2 Zero-Axiom `False` via 0-Constructor `Nat` Literal (`02_empty_nat_lit_false.lean`)

In `prelude` mode, the `nat_lit` macro is not yet defined, but Lean's built-in numeral elaborator desugars `0` into `@OfNat.ofNat Nat (Expr.lit (.natVal 0)) inst`. Supplying a 4-line `safe` `OfNat` class lets surface `0` synthesize a raw `Expr.lit (.natVal 0)` of an **uninhabited 0-constructor `Nat`**:

```lean
prelude
set_option genCtorIdx false

inductive False : Prop
inductive Nat : Type
inductive lcAny : Type

class OfNat (α : Type u) (_ : Nat) where
  ofNat : α

@[default_instance]
noncomputable instance instOfNatNat (n : Nat) : OfNat Nat n where
  ofNat := n

noncomputable def witness : Nat := 0

theorem contradiction_empty_nat : False :=
  @Nat.rec (fun _ => False) witness

#print axioms contradiction_empty_nat
```

**Observed CLI output:**
```text
'contradiction_empty_nat' does not depend on any axioms
EXIT=0
```

### 2.3 Eleven Zero-Axiom `False` Proofs via Forged `Nat.*` Operations (`01_forged_nat_ops_false.lean`)

Because `is_nat_lit_ext` (`src/kernel/type_checker.cpp:620`) recognizes `Nat.zero` (and `whnf` of `Nat.succ Nat.zero` via `reduce_nat` lines 708–715 produces `Expr.lit (.natVal 1)`), surface `prelude` files do not even need `OfNat` to trigger C++ GMP/bignum acceleration:

```lean
prelude
set_option genCtorIdx false

inductive False : Prop
inductive True : Prop where | intro : True
inductive Eq {α : Sort u} : α → α → Prop where | refl (a : α) : Eq a a
inductive Nat : Type where | zero : Nat | succ (n : Nat) : Nat

noncomputable abbrev zero : Nat := Nat.zero
noncomputable abbrev one  : Nat := Nat.succ Nat.zero
noncomputable def isZero (n : Nat) : Prop :=
  @Nat.rec (fun _ => Prop) True (fun _ _ => False) n

-- Safe, axiom-free forged division:
noncomputable def Nat.div : Nat → Nat → Nat := fun _ _ => Nat.zero

-- Under binder `x`, `reduce_nat` cannot fire; `Nat.div x one` unfolds to `zero`:
theorem lem_div (x : Nat) : Eq zero (Nat.div x one) := Eq.refl zero

-- Closed instantiation `lem_div one` triggers `reduce_nat(Nat.div 1 1) ~> 1`:
theorem contradiction_div : False :=
  @Eq.rec Nat zero (fun x _ => isZero x) True.intro one (lem_div one)

#print axioms contradiction_div
```

In `build/prove-false-investigation/01_forged_nat_ops_false.lean`, all **11** operations (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.pow`, `Nat.land`, `Nat.xor`, `Nat.shiftLeft`, and `Nat.beq`) exit `0` and print `'contradiction_<op>' does not depend on any axioms`.

### 2.4 Quotient Initialization (`init_quot`) in `prelude` Mode (`05a`–`05c`)

Unlike `Nat` and `String`, `init_quot` in `prelude` mode **rejects** every malformed prerequisite:
- `05a_quot_without_eq.lean` (`init_quot` without `Eq`): `error: (kernel) unknown constant 'Eq'` (`EXIT=1`).
- `05b_quot_predef.lean` (`def Quot ...` before `init_quot`): `error: (kernel) constant has already been declared 'Quot'` (`EXIT=1`).
- `05c_quot_bad_eq.lean` (0-constructor `inductive Eq` before `init_quot`): `error: (kernel) failed to initialize quot module, unexpected number of constructors for 'Eq' type` (`EXIT=1`).

---

## 3. Exact Root-Cause Audit in Upstream Lean 4 C++ Kernel

Inspecting `leanprover/lean4` `master` (`src/kernel/type_checker.cpp` and `src/kernel/quot.cpp`) explains every single acceptance and rejection observed across the 24-case adversarial corpus:

1. **Unchecked literal synthesis (`src/kernel/type_checker.cpp:310-316`):**
   ```cpp
   expr type_checker::infer_lit(expr const & e) {
       if (is_nat_lit(e))
           check_nat_size(env(), nat_size_in_bytes(lit_value(e).get_nat()));
       return lit_type(lit_value(e));
   }
   ```
   `lit_type` returns a bare `Const("Nat", [])`, `Const("String", [])`, or (`v4.38.0-rc1`) `Const("ByteArray", [])` **without calling `env().find(...)`**.
   - **Why `leanchecker` accepted 7 malformed-`Nat` and 2 malformed-`String` cases:** `infer_lit` never checks whether `Nat` or `String` is an `axiom`, a `def`, a `Prop` inductive, or a 0-constructor empty inductive.
   - **Why `leanchecker` rejected `nat-univ-poly-lit`:** In `def k : Nat.{0} := 0`, `infer_lit(0)` returns `Const("Nat", [])` (0 universe arguments), which fails conversion against expected type `Const("Nat", [0])` (1 universe argument).
2. **Name-only `Nat.*` and `ByteArray.*` dispatch (`src/kernel/type_checker.cpp:703-738`):**
   `reduce_nat` compares `f == *g_nat_add`, `f == *g_nat_div`, `f == *g_byte_array_size`, `f == *g_byte_array_get_as_nat`, etc., where each `*g_*` is `Const("<name>", [])` (requiring 0 universe levels on the call site, but never inspecting `env().get(...)`). Because `type_checker::whnf` (`line 765`) and `lazy_delta_reduction` (`lines 1142-1145`) call `reduce_nat` **before** `unfold_definition` (`line 768`), closed calls compute the C++ bignum result while open calls under a $\lambda$-binder fall through to `unfold_definition`, creating the `0 = 1` contradiction.
3. **Why `leanchecker` rejected `forged-bool-swapped-beq-false` (`src/kernel/type_checker.cpp:676-683`):**
   ```cpp
   return f(v1.raw(), v2.raw()) ? some_expr(mk_bool_true()) : some_expr(mk_bool_false());
   ```
   `mk_bool_true()` constructs `Const("Bool.true", [])` **by constant name**, not by constructor index `cidx = 1`. When `Bool` is declared with swapped constructors (`| true | false`), both `Nat.rec` and `reduce_bin_nat_pred` still evaluate `Nat.beq 0 0` to `Const("Bool.true", [])`, so C++ rejects `Eq Bool.false Bool.true`. That test instead targets NbE / tag-indexed external kernels that map host `true` to constructor tag `1` without `BOOL-SHAPE`.
4. **Why `leanchecker` rejected all 3 `quot-*` cases (`src/kernel/quot.cpp:19-95`):**
   `environment::add_quot()` explicitly calls `check_eq_type(*this)` (`lines 19-44`, verifying `Eq` is a 1-universe-param, 1-constructor inductive with exact `Eq` and `Eq.refl` Pi types) and `check_name` on all 4 `Quot.*` names (`lines 52-55`) before atomically inserting `Quot`, `Quot.mk`, `Quot.lift`, and `Quot.ind`. External NDJSON checkers, by contrast, ingest four separate `{"quot": ...}` records in stream order; if a checker validates each record's type in isolation without checking `QuotK` provenance on `Quot` and `Quot.mk`, it falls to `R-QUOT-1` (`forged-quot-def-prereq`, `forged-quot-mk-axiom-prereq`).
5. **Universe-level bug in `Bool.true` reflection fast path (`src/kernel/type_checker.cpp:1182-1186`, reported in `lean4#188` & `lean4#16780`):**
   `is_constant(s, *g_bool_true)` compares only `const_name(s)` without checking `const_levels(s) == []`, allowing a universe-polymorphic `Bool.true.{u}` in `prelude` mode to equate `Bool.true.{0}` and `Bool.true.{1}` (closed as by-design under the benign-prelude assumption).

---

## 4. Genuine-`Init` Closed-Reduction Equivalence & AI-Verifier Trust Boundaries

### 4.1 Closed `R-NATOP` Equivalence Inside Genuine `import Init` (`06_genuine_init_natop_audit.lean`)

When genuine `Init` **is** loaded:
- `Kernel.Environment.addDecl` refuses any attempt to shadow `Nat`, `String`, `Bool.true`, `Quot`, or `Nat.*` (`(kernel) constant has already been declared 'Nat.add'`).
- In `build/prove-false-investigation/06_genuine_init_natop_audit.lean`, we cross-checked C++ kernel `rfl` (`reduce_nat`) against `Init`'s propositional equation theorems (`Nat.div_eq_ite`, `Nat.mod_eq_ite`, `Nat.pow_zero`, `Nat.one_pow`, `Nat.sub_eq_zero_of_le`, `Nat.gcd_zero_left`, `Nat.gcd_zero_right`) across boundary cases (`0 / 0 = 0`, `7 / 0 = 0`, `0 % 0 = 0`, `7 % 0 = 7`, `0 ^ 0 = 1`, `0 ^ 5 = 0`, `1 ^ 1000 = 1`, `3 - 10 = 0`, `gcd 0 0 = 0`, `gcd 0 9 = 9`, `gcd 9 0 = 9`, 130-bit multi-limb `div`/`mod`, 70-bit multi-limb `land`/`lor`/`xor`, `0 <<< 2^100 = 0`, `42 >>> 2^100 = 0`). All agree (`EXIT=0`).
- On `1 ^ (2^64)`, `reduce_pow` (`type_checker.cpp:649`) invokes `get_count_arg` before checking `base <= 1` and throws a clean kernel refusal (`second argument does not fit in a 32-bit unsigned integer`)—a minor completeness asymmetry relative to `0 <<< (2^100)`, never a soundness divergence.

### 4.2 Verifier & AI-Math Benchmark Trust-Boundary Audit

| Tool / Harness | Prelude-Spoofing Defense | Residual Risk / Actionable Guidance |
|---|---|---|
| **`lake check --paranoid` (`lake comparator`, Lean $\ge$ 4.35)** | **Strong:** Replays challenge and solution into a shared kernel environment and pins `primitiveTargets` (`Nat`, `Bool.true`, `ByteArray`, etc.). | Reference defense recommended by Lean FRO (`ValidatingProofs`). |
| **`GasStationManager/SafeVerify` (used by PutnamBench)** | **Patched against `prelude` omission:** `checkImportSuperset` (`Main.lean:222-249`) rejects empty imports (`"possible prelude file"`) and verifies `submissionEnv` transitively contains every module in `targetEnv` including `Init`. | **Deployment hygiene required:** `SafeVerify` calls `initSearchPath (← findSysroot)` (`Main.lean:369`). Callers must never place untrusted submission directories ahead of Lean's sysroot on `LEAN_PATH`, or a forged `Init.olean` could be loaded by both target and submission replays. |
| **`project-numina/kimina-lean-server` (RL / batch LeanREPL verifier)** | **None in `split.py` / `proof_utils.py`:** `server/split.py:13-53` extracts only leading `import ...` lines into `header`; a full-file submission starting with `prelude` gets `header = ""` and runs in `prelude` mode. `proof_utils.py` (`is_valid_no_sorry`) checks only `severity == "error"` and `'sorry'` warnings. | Safe **only** when the caller forcibly prepends `import Mathlib` + the locked problem statement before sending to Kimina. Unsafe if used as a whole-file submission grader without stripping/forbidding `prelude` and checking declaration equality + `#print axioms`. |
| **`leanchecker --from-export` (`v4.36.0` / `v4.38.0-rc1`)** | **Assumes benign prelude by design:** Accepts 20/24 `no-trusted-prelude/bad` exports. | Must **never** be used alone on untrusted standalone `.ndjson` streams unless paired with `lake comparator` or an external no-trusted-prelude checker (`lean4lisp`, `con-leche`, `Diesis`). |

---

## 5. Cross-Kernel Comparison Across the Lean Kernel Arena (4 Paradigms)

Auditing all 13 active checkers on `leanprover/lean-kernel-arena` (`master`, Format `3.2.0`) plus `lean4lean`, `nanoda_lib`, and `lean4lisp` reveals four distinct architectural paradigms:

| Paradigm | Representative Kernels | How `Nat` / `String` / `Nat.*` Are Handled | Trade-offs & Live `bad-prelude/` Exposure |
|---|---|---|---|
| **1. Benign-Prelude Assumption + Explicit Opt-Out** | `official` (`lean4`), `nanoda_lib` (`--nat-extension`), `sokonanoda`, `nano-lean` | Accelerate by constant name (`type_checker.cpp:703`, `nanoda_lib/src/tc.rs:408`); set `declines: ["bad-prelude/*"]` in Arena YAML. | Fast and zero TCB code, but **unsound on untrusted exports** without external `comparator`. |
| **2. Signature-Only Prelude Checks (Incomplete Validation)** | `gruszka` (`src/kernel/env.rs:2050-2104`), `pestka`, `AITP` (`src/kernel/literal.rs:103-130`) | Validate partial signatures without full defining equations or full `STR-SHAPE`, while leaving `declines: ["bad-prelude/*"]` **off**. | **Empirically verified `WRONG ACCEPT`s (`pr1-23-tests-matrix.json`):** At Arena `master` pins, `gruszka` (`ef1dbf3`) accepts **19/23** `bad-prelude/` tests (including 12 closed zero-axiom `theorem contradiction : False` exports; on `gruszka` `0.3.8`, `NAT-SHAPE` is fixed while all 10 `forged-nat-*-false` `False` proofs remain accepted). `AITP` (`de05f38`) rejects 21/23 but **accepts `str-empty-type-lit` (a closed zero-axiom `theorem contradiction : False`!) and `str-wrong-ctor-lit`**. |
| **3. Embedded Version-Pinned AST Whitelists** | `con-leche`, `con-ron`, `con-agua` (`NatOpPinSet.lean`), `kefir` (`native_natural.rs` `PINS_310`/`PINS_320`), `lean-ember` (`nat_primitives.mojo` `NatReference`) | Embed exact AST/hash dumps of each supported Lean toolchain's `Init.Prelude` definitions (`3.1.0`, `3.2.0`) and decline or unfold on mismatch. | **Sound**, and handles `WellFounded.Nat.fix` ops (`gcd`, `bitwise`) without symbolic evaluation, **but version-brittle**: any internal `Init.Prelude` refactoring requires regenerating and recompiling pin tables. |
| **4. In-Kernel Semantic Shape & Defining-Equation Verification** | **`lean4lisp`** (`kernel/literal.kc`, `740` LOC KC, proved in `O_LIT_1_2.lean`), `lean4lean` (`Lean4Lean/Primitive.lean`), `Diesis` (`TypeChecker.Builtins.cs`) | Check `NAT-SHAPE`, `BOOL-SHAPE`, `STR-SHAPE`, `EQ-SHAPE`, `Q-INIT`, and verify defining recursion/step equations (`NATOP-VALID`) by core conversion (`NatOff`) once at declaration time (`O(1)` per file). | **Sound, zero trusted prelude, and toolchain-independent** across `add`, `sub`, `mul`, `pow`, `beq`, `ble`, `shiftLeft`, `shiftRight`, `div`, `mod`. For `gcd`/`land`/`lor`/`xor` (`WellFounded.Nat.fix` in `v4.36.0`), `lean4lisp` cleanly separates strict `NatValidated` mode (zero unproved extensions; falls back to $\delta$) from `NatAssume` mode (explicitly records `ext:Nat.<op>` in the certificate ledger). |

### 5.1 Measured Verdict Matrix Across Pinned Arena `3.2.0` Checkers (`lean-kernel-arena#510`)

Note on `quot-without-eq`: an export containing only `quot Quot` (`Π {α : Sort u} (r : α → α → Prop), Sort (max 1 u)`) without `Quot.lift` (whose type is the only quotient signature mentioning `Eq`) has a valid set-theoretic model in ZFC and is legitimately accepted by `con-ron --verified`. We therefore exclude `quot-without-eq` from `tests/bad-prelude/` (`outcome: reject`), yielding **23** Format `3.2.0` tests ([`leanprover/lean-kernel-arena#510`](https://github.com/leanprover/lean-kernel-arena/pull/510)):

| Test Group (23 total) | `official` (`v4.38.0-rc1` direct; declines in Arena) | `con-ron --verified` (`12d181e`) | `aitp` (`de05f38`) | `gruszka` (`ef1dbf3`) | `kefir` (`d208efe`) | `lean4lisp-kc` (`3.1.0` suite) |
|---|---|---|---|---|---|---|
| `forged-nat-{beq,div,gcd,land,mod,mul,pow,shiftleft,xor}-false` (9, all zero-axiom `False`) | **ACCEPT** | reject | reject | **ACCEPT** | reject | reject |
| `forged-nat-sub-false` (zero-axiom `False`) | **ACCEPT** | reject | reject | **ACCEPT** | decline | reject |
| `str-empty-type-lit` (zero-axiom `False`) | **ACCEPT** | reject | **ACCEPT** | **ACCEPT** | decline | reject |
| `str-wrong-ctor-lit` | **ACCEPT** | decline | **ACCEPT** | **ACCEPT** | decline | reject |
| `nat-zero-ctors-lit` (zero-axiom `False`) & `nat-{as-def,one-ctor,swapped-ctor-order,wrong-ctor-names}-lit` (5) | **ACCEPT** | reject | reject | **ACCEPT** | decline | reject |
| `nat-{as-axiom,in-prop}-lit` (2) | **ACCEPT** | decline | reject | **ACCEPT** | decline | reject |
| `nat-univ-poly-lit` | reject | decline | reject | reject | decline | reject |
| `forged-bool-swapped-beq-false` (zero-axiom `False`) | reject | reject | reject | reject | reject | reject |
| `forged-quot-def-prereq` | reject | reject | reject | reject | reject | reject |
| `forged-quot-mk-axiom-prereq` | reject | decline | reject | reject | reject | reject |

---

## 6. Minimal C++ Remediation Sketch & Verifier Security Checklist

### 6.1 If Upstream Ever Opted to Harden `src/kernel/` Directly (~95 LOC, $O(1)$ Cost)

Even though Lean FRO intentionally keeps prelude validation out of the C++ kernel (`lean4#188`), closing all 21 C++ `prelude`-mode vectors (`20` literal/`Nat.*` vectors + `g_bool_true` universe levels) would require **zero per-reduction overhead**:
1. **`g_bool_true` universe check (`type_checker.cpp:1182`, 1 LOC):** replace `is_constant(s, *g_bool_true)` with `s == *g_bool_true_const` (0 universe levels).
2. **`env.is_nat_initialized()` / `is_string_initialized()` / `is_byte_array_initialized()` flags (`environment.cpp`, ~35 LOC):** set once in `add_inductive` when `Nat`, `Bool`, `String`, or `ByteArray` matches its exact constructor signature (`NAT-SHAPE`, `BOOL-SHAPE`, `STR-SHAPE`); check the boolean flag in `infer_lit` (`O(1)`).
3. **One-time `NATOP-VALID` / `BYTEARRAY-VALID` bitmask at `add_definition` (~60 LOC):** when a `safe` monomorphic definition named `Nat.<op>` (or `ByteArray.size` / `ByteArray.getAsNat!`) is added after `is_nat_initialized()`, test its 2 defining base/step equations once with `reduce_nat` disabled (or match its canonical recursive reducer) and set bit `op` in `env.m_valid_nat_ops` (`uint32_t`); gate `reduce_nat` on `(env().valid_nat_ops() & (1u << op)) != 0` (`O(1)` bit test).

### 6.2 Mandatory Checklist for Contest, Marketplace & AI-RL Lean Verifiers

1. **Never grade untrusted `.lean` files by `lean` exit code + `sorry` scan + `#print axioms` alone:** Always forbid `prelude` (require `mod.imports` to transitively contain `Init` and all challenge modules, or run `lake check --paranoid`).
2. **Lock `LEAN_PATH` to a read-only toolchain sysroot:** Never place candidate build directories ahead of Lean's `Init.olean` sysroot when invoking `Environment.replay` or `SafeVerify`.
3. **Never run `leanchecker --from-export` alone on untrusted `.ndjson` exports:** Pair with `lake comparator` or an independent no-trusted-prelude kernel (`lean4lisp-kc`, `con-leche --verified`, `Diesis`).
4. **Verify target statement hashes (`lean4lisp show --hashes --strict-names`):** Check exact canonical type AST hashes and reject Unicode Trojan-Source bidi overrides (`U+202A..U+202E`, `U+2066..U+2069`) in exported declaration names.
