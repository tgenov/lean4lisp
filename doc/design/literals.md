# Design: Nat and String literals (M2-LIT)

Status: normative design, 2026-12-01. It depends on M3, because `Nat`, `List`, `Char` and `String` are inductive types. Implemented 2026-12-01 (`kernel/literal.kc` in the KC kernel, with the trust mode in the environment, kernel/encoding.md §5 and ARCHITECTURE.md ADR-023; `src/kernel/literal.lisp` in the CL prototype; SPECIFICATION.md §4.8, §5.3, §6.1, §7.3, §9.5). The [OPEN] items are resolved below, with the evidence in doc/research/literals-v4.36.md.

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
- **STR-SHAPE.** This is the analogue for `String`. RESOLVED (doc/research/literals-v4.36.md §1). In v4.36.0 `String` is a structure with the one constructor `String.ofByteArray (b : ByteArray) (h : b.IsValidUTF8)`; there is no `String.mk (List Char)`. STR-SHAPE checks NAT-SHAPE and, syntactically, the types `Char : Sort 1`, `Char.ofNat : Nat → Char`, `String.ofList : List.{0} Char → String`, `List.nil.{u} : Π (α : Sort (u+1)), List.{u} α` and `List.cons.{u} : Π (α : Sort (u+1)), α → List.{u} α → List.{u} α`. Then the expansion has the type `String`.
- **C-STRLIT** expands `strVal s` over the code points of s (Unicode scalar values, not UTF-8 bytes). RESOLVED: the v4.36.0 expansion is `String.ofList (List.cons.{0} Char (Char.ofNat (natVal c₁)) (… (List.nil.{0} Char)))`. `String.ofList` is a definition, not a constructor, so iota and projections on a string literal use the whnf of the expansion.
  - [MATH] As for Nat, a string literal is an abbreviation of its expansion. The bodies of `String.ofList` and `Char.ofNat` need no validation and add no extension ID. The constants of the expansion count for axiom tracking and dependencies (otherwise an axiom `String.ofList` into an empty `String` would make `"x"` an unreported inhabitant).

## 4. Accelerated Nat operations (rule tag R-NATOP)

**The operations.** RESOLVED by probes of the official checker (doc/research/literals-v4.36.md §2): v4.36.0 computes `Nat.succ` and exactly these 14 binary operations by name:

- `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`;
- `Nat.beq`, `Nat.ble` (results `Bool.true` / `Bool.false`, which needs a Bool shape check, BOOL-SHAPE);
- `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`;
- `Nat.pow`.

`Nat.log2` is NOT computed (it was a candidate here). A kernel that computes it accepts the arena test `bad/bugs/nat-log2-not-native-bad`. `Nat.pred` and `Nat.sqrt` are not computed either.

**Reduction.** `op a b ~> natVal (f(⟦a⟧, ⟦b⟧))` applies when all of these hold:

1. `whnf(a)` and `whnf(b)` are literals (or `Nat.zero`);
2. the extension `ext:Nat.op` is enabled;
3. the result-size guard holds. The guards are KC obligations (calculus.md §3). As implemented (SPECIFICATION.md §5.3), with B = 2^22 bits:
   - every operand has at most B bits, and the estimated result too: `mul` len(a) + len(b) ≤ B; `pow` a ≤ 1 or b = 0 or len(a) · b ≤ B; `shiftLeft` a = 0 or len(a) + b ≤ B; `shiftRight` gives 0 for b ≥ len(a);
   - otherwise `Unsupported`.
   - B is 2^22, not 2^24, because SBCL bignum multiplication is quadratic (doc/research/literals-v4.36.md §2).
4. the type of `Nat.op` is exactly `Nat → Nat → Nat` (`→ Bool` for `beq`, `ble`), in every mode, so the reduct has the type of the redex.

**Validation `NATOP-VALID`.** Run it when `Nat.op` is declared as a definition. The validation for each operation is its defining equations, checked by `defeq` *without* any Nat extension. Here x and y are fresh variables of type Nat:

| Operation | Equations checked |
|---|---|
| add | `add x zero ≡ x`; `add x (succ y) ≡ succ (add x y)` |
| sub | `sub x zero ≡ x`; `sub x (succ y) ≡ pred (sub x y)` (pred validated likewise) |
| mul | `mul x zero ≡ zero`; `mul x (succ y) ≡ add (mul x y) x` |
| pow | `pow x zero ≡ succ zero`; `pow x (succ y) ≡ mul (pow x y) x` |
| shiftLeft | `shiftLeft x zero ≡ x`; `shiftLeft x (succ y) ≡ shiftLeft (mul 2 x) y` (needs mul validated) |
| beq, ble | the four constructor cases each |

An equation that uses another operation needs that operation validated first: mul needs add, pow and shiftLeft need mul. The check runs on a staged copy of the new constant, in a new checking context, with every acceleration off.

If the equations hold, the operation is **validated**. An induction on the second argument shows that the big-number function agrees with the definition on all literals [MATH].

In v4.36.0 `div` and `mod` recurse on a fuel argument, `gcd`, `land`, `lor` and `xor` use well-founded recursion (`WellFounded.Nat.fix`, itself `Nat.rec` on a fuel), and `shiftRight` steps through `div` (doc/research/literals-v4.36.md §3). Since ADR-025 the CL kernel validates `div`, `mod` and `shiftRight` by their step equations and a decision bridge (SPECIFICATION.md §7.3 NATOP-DIV, NATOP-MOD, NATOP-SHR). `gcd`, `land`, `lor` and `xor` stay **assumed** (reported) unless a later milestone validates them.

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
