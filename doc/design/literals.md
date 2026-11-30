# Design: Nat and String literals (M2-LIT)

Status: normative design, 2026-12-01. It depends on M3, because `Nat`, `List`, `Char` and `String` are inductive types.

## 1. Problem

Lean exports contain `natVal n` and `strVal s` literals. The reference kernel:

- (a) types them as `Nat` and `String`;
- (b) converts a literal into constructor form when needed;
- (c) computes `Nat.add`, `Nat.mul` and other operations on literals with big-number arithmetic.

It trusts (c) **by name**. It does not check that the environment's `Nat.add` computes addition (Lean4Lean, fn. 13). That is a hidden assumption.

## 2. Principle: an extension is an assumption until it is validated

Each extension has an ID. A declaration whose check *uses* an extension records the extension ID next to its axioms. The verdict output reports it, and the axiom policy can forbid it.

So ACCEPTED always means "valid relative to the reported axioms **and the reported extensions**". Nothing is assumed silently.

An extension can be **validated** when its constant is declared: the kernel checks the defining equations by the core rules, without the extension. A validated extension is not reported. Its use then follows from the core rules by induction on the literal.

## 3. Literal typing and constructor conversion (rule tags T-NATLIT, T-STRLIT, C-NATLIT, C-STRLIT)

**Shape check `NAT-SHAPE`.** When the environment has an inductive `Nat` with:

- zero params and zero indices;
- type `Sort 1`;
- exactly the constructors `Nat.zero : Nat` and `Nat.succ : Nat → Nat`, in that order;

the kernel records `nat-ready`. The check is structural, after the inductive itself has been checked.

Rules that use `nat-ready`:

- **T-NATLIT.** `natVal n : Nat` requires `nat-ready`. Without it: REJECT ("literal without Nat").
- **C-NATLIT.** `natVal 0 ≡ Nat.zero` and `natVal (n+1) ≡ Nat.succ (natVal n)`.
  - In iota (§7 of the inductive design), a literal major is converted one step into constructor form.
  - In whnf, `Nat.succ (natVal n) ~> natVal (n+1)`.
  - [MATH] These hold by the meaning of numerals. They need no validation beyond NAT-SHAPE, because a literal *denotes* the unary numeral.
- **STR-SHAPE.** This is the analogue for `String`. Check the representation in the target Lean version first (doc/research: String may no longer be `String.mk (List Char)` in v4.36). Do not assume it.
- **C-STRLIT** expands `strVal s` into the constructor form over the code points of s. The exporter emits the constants it needs (`Char.ofNat`, `String.ofList`).
  - [OPEN] Find the exact v4.36 shape from the arena `tutorial` string tests and from the export of Init.Prelude. Record it here before implementing.

## 4. Accelerated Nat operations (rule tag R-NATOP)

**Candidates** [SRC-K]:

- `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`;
- `Nat.beq`, `Nat.ble` (results `Bool.true` / `Bool.false`, which needs a Bool shape check);
- `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`;
- `Nat.pow`, `Nat.log2`.

Confirm the exact list against the arena tests (`nat-*` tests in `bugs/` and `tutorial/`) before implementing.

**Reduction.** `op a b ~> natVal (f(⟦a⟧, ⟦b⟧))` applies when all of these hold:

1. `whnf(a)` and `whnf(b)` are literals (or `Nat.zero`);
2. the extension `ext:Nat.op` is enabled;
3. the result-size guard holds. The guards are KC obligations (calculus.md §3):
   - `pow`: exponent ≤ 2^24;
   - `shiftLeft`: shift ≤ 2^24;
   - otherwise `Unsupported`.

**Validation `NATOP-VALID`.** Run it when `Nat.op` is declared as a definition. The validation for each operation is its defining equations, checked by `defeq` *without* any Nat extension. Here x and y are fresh variables of type Nat:

| Operation | Equations checked |
|---|---|
| add | `add x zero ≡ x`; `add x (succ y) ≡ succ (add x y)` |
| sub | `sub x zero ≡ x`; `sub x (succ y) ≡ pred (sub x y)` (pred validated likewise) |
| mul | `mul x zero ≡ zero`; `mul x (succ y) ≡ add (mul x y) x` |
| pow | `pow x zero ≡ succ zero`; `pow x (succ y) ≡ mul (pow x y) x` |
| beq, ble | the four constructor cases each |

If the equations hold, the operation is **validated**. An induction on the second argument shows that the big-number function agrees with the definition on all literals [MATH].

Lean defines `div`, `mod`, `gcd` and `log2` by well-founded recursion. Their unfolding equations are not decidable by cheap defeq. They stay **assumed** (reported) unless a later milestone validates them on another route.

**Trust options**, as a CLI flag `--nat-extension`:

| Value | Behaviour |
|---|---|
| `validated` (default) | Only validated operations accelerate. The others unfold normally. This can be slow, but it is never assumed. |
| `assume` | Every listed operation accelerates. Each unvalidated use is reported as `ext:Nat.div` and so on in the verdict's assumption list. |
| `off` | No acceleration. |

The arena promises that Init.Prelude declarations are official (doc/research/export-and-arena.md). This makes `assume` match the reference kernel, while the report keeps it explicit.

## 5. Tests

- **Literal typing:** without Nat → REJECT; with Nat → accept.
- **Conversion:** `natVal 3 ≡ succ (succ (succ zero))`; `natVal 2 ≢ natVal 3`.
- **Validation:** a fake `Nat.add` that computes multiplication must not validate. Its use then must not reduce by big-number addition. Regression test for the trust-by-name hazard.
- **Guards:** `Nat.pow 2 (2^30)` gives UNKNOWN, never a hang.
- **Arena:** `nat-lit-add-bad`, `nat-shift-huge`, `nat-log2-not-native(-bad)`, `str-lit-utf8-bad`, and the tutorial literal tests.
- **Mutants:** skip the validation; skip the guard; trust by name.
