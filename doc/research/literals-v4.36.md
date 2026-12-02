# Research notes: literals in Lean v4.36.0

Status: research record, 2026-12-01. This note gives the evidence for the [OPEN] items of doc/design/literals.md: the representation of `String` and of string literals, and the exact list of Nat operations that the kernel computes on literals. The oracle is the official checker, `elan run leanprover/lean4:v4.36.0 leanchecker --from-export FILE`.

## 1. String and string literals

### Findings

| Item | v4.36.0 |
|---|---|
| `String` | A structure. Its one constructor is `String.ofByteArray (toByteArray : ByteArray) (isValidUTF8 : ByteArray.IsValidUTF8 toByteArray) : String`. There is no `String.mk` and no `String.data` field. |
| `String.ofList` | A definition, `List Char → String := fun data => String.ofByteArray (List.utf8Encode data) (String.ofList._proof_1 data)`. |
| `Char` | A structure with constructor `Char.mk (val : UInt32) (valid : val.isValidChar)`. |
| `Char.ofNat` | A definition, `Nat → Char`. It is `Char.ofNatAux n h` when `n` is a valid code point, else the character 0. |
| Expansion of `strVal s` | `String.ofList (List.cons.{0} Char (Char.ofNat (natVal c₁)) (… (List.nil.{0} Char)))`, where c₁ … cₖ are the Unicode scalar values (code points) of s, not the UTF-8 bytes. The argument of `Char.ofNat` is a raw `natVal`, not `OfNat.ofNat`. |

### Evidence

- `leanexport Init -- …` of the installed toolchain, and the declarations in `corpus/arena/good/init-prelude.ndjson`: `INDUCTIVE String : Type, ctors [String.ofByteArray]`; `String.ofList` and `Char.ofNat` as above.
- Arena `good/bugs/str-lit-utf8` (accepted by the official checker): `strLitUtf8 : "é€😀" = String.ofList [Char.ofNat 233, Char.ofNat 8364, Char.ofNat 128512] := rfl`. The right side is written with `OfNat.ofNat` numerals; conversion relates them to the raw literals. The arena description states the expansion: "a string literal reduces to `String.ofList` of `Char.ofNat` applied to each Unicode scalar value, not each raw UTF-8 byte".
- Arena `bad/bugs/str-lit-utf8-bad` (rejected): `"é" = String.ofList [Char.ofNat 0xC3, Char.ofNat 0xA9]` by `Eq.refl "é"`.
- All 12 arena tests that contain `strVal` are v4.36.0 exports, and each declares `String.ofList` before its first `strVal` (`init-prelude`, `bugs/str-lit-utf8(-bad)`, `perf/grind-ring-5`, `perf/ite-taken-branch(-bad)`, `perf/loop-unfolded-once(-bad)`, `perf/short-circuit-and(-bad)`, `perf/magma-list-deep-n21`, `perf/magma-list-deep-n36`).
- The JSON reader (`src/shell/json.lisp`) joins a UTF-16 surrogate pair into one code point and rejects a lone surrogate. So the characters of a `str-lit` are code points.

### Consequence for the design

The literal is an abbreviation of its expansion. The kernel needs only the types of the constants of the expansion (STR-SHAPE, SPECIFICATION.md §4.8), not their bodies. `String.ofList` is a definition, so `String.rec` and projections on a literal use the whnf of the expansion, which unfolds `String.ofList` to `String.ofByteArray …`.

## 2. Nat operations computed on literals

### Method

`scripts/probe-natops.py` takes the small prelude of the arena test `bugs/nat-log2-not-native` (`Eq`, `Nat`, `Bool`, `Nat.ble`, …). For each candidate operation it writes one export that adds a FAKE `Nat.op` of the right type, with the body `fun a b => a` (or `Bool.false` for `beq`), and the theorem `t_op : Nat.op 6 3 = r := Eq.refl _ r`, where r is the true result. The official checker accepts the export if and only if it computes `Nat.op` natively by name; if it unfolds the fake body, it gets 6 ≠ r and rejects.

### Results (leanchecker v4.36.0)

| Operation | Probe | Official checker | Computed by name |
|---|---|---|---|
| `Nat.add` | `6 + 3 = 9` | accepts | yes |
| `Nat.sub` | `6 - 3 = 3` | accepts | yes |
| `Nat.mul` | `6 * 3 = 18` | accepts | yes |
| `Nat.div` | `6 / 3 = 2` | accepts | yes |
| `Nat.mod` | `6 % 3 = 0` | accepts | yes |
| `Nat.gcd` | `gcd 6 3 = 3` | accepts | yes |
| `Nat.beq` | `beq 6 6 = true` | accepts | yes |
| `Nat.ble` | `ble 3 6 = true` | accepts | yes |
| `Nat.land` | `6 &&& 3 = 2` | accepts | yes |
| `Nat.lor` | `6 ||| 3 = 7` | accepts | yes |
| `Nat.xor` | `6 ^^^ 3 = 5` | accepts | yes |
| `Nat.shiftLeft` | `6 <<< 3 = 48` | accepts | yes |
| `Nat.shiftRight` | `6 >>> 3 = 0` | accepts | yes |
| `Nat.pow` | `6 ^ 3 = 216` | accepts | yes |
| `Nat.log2` | `log2 8 = 3` | rejects | no |
| `Nat.pred` | `pred 8 = 7` | rejects | no |
| `Nat.sqrt` | `sqrt 16 = 4` | rejects | no |

So the v4.36.0 kernel computes `Nat.succ` and exactly these 14 binary operations, by name, whatever their definition is. This agrees with the arena description of `bugs/nat-log2-not-native-bad` ("the Lean kernel computes natively only `Nat.succ` and the fourteen binary operations"). `Nat.log2` is NOT in the list, although doc/design/literals.md §4 listed it as a candidate. If a kernel computed it, `bad/bugs/nat-log2-not-native-bad` would be a wrong accept.

### Guards of the official checker

Probes with the fake body, so that "accepts" means "not computed natively" (`probe-natops.py … guard`):

| Probe | Official checker |
|---|---|
| `Nat.pow 6 (2^24 + 1) = 6` | error: "the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; increase the LEAN_NAT_MAX_SIZE environment" |
| `Nat.pow 6 2^24 = 6` | rejects: it computed 6^(2^24) natively |
| `Nat.shiftLeft 6 (2^24 + 1) = 6` | rejects: computed natively |
| `Nat.shiftLeft 6 2^24 = 6` | rejects: computed natively |
| `Nat.shiftLeft 6 2^64 = 6` | error: "the kernel refused to evaluate `Nat.shiftLeft` because its second argument does not fit in a 32-bit unsigned integer" |

The arena test `good/bugs/nat-shift-huge` needs `Nat.shiftLeft 0 2^64 = 0` and `Nat.shiftRight 42 2^64 = 0` (also under a `Nat.rec` with a variable).

The official kernel refuses with an error, which `leanchecker` reports as a rejection. Our kernel uses its own size guard (SPECIFICATION.md §5.3) and gives UNKNOWN. That can only turn an official REJECTED into UNKNOWN (a decline), never an ACCEPTED.

### Lisp cost of big numbers (SBCL 2.6, this machine)

| Operand bits | `*` | `floor` | `gcd` |
|---:|---:|---:|---:|
| 2^20 | 0.22 s | 0.10 s | 0.16 s |
| 2^22 | 3.4 s | 1.4 s | — |
| 2^24 | 52 s | 20 s | — |

SBCL's bignum multiplication is quadratic. This is why the guard bound is 2^22 bits, not 2^24.

## 3. Definitions of the operations in v4.36.0

From `leanexport Init -- Nat.add …`. This decides which operations NATOP-VALID can validate (SPECIFICATION.md §7.3).

| Operation | Definition | Validation |
|---|---|---|
| add, sub, mul, pow, beq, ble | structural recursion: `Nat.brecOn` on the second argument (beq, ble: on the first), matchers `Nat.*.match_1`. `mul x (succ y) = add (mul x y) x`; `pow x (succ y) = mul (pow x y) x`; `sub x (succ y) = pred (sub x y)`. | by the defining equations |
| shiftLeft | structural: `shiftLeft x (succ y) = shiftLeft (2 * x) y` (`HMul.hMul … (OfNat.ofNat 2) x`) | by the equations, with the lemma for mul |
| shiftRight | structural: `shiftRight x (succ y) = shiftRight x y / 2` | by the equations, with the lemma for div (ADR-025) |
| div, mod | `Nat.div.go` and `Nat.modCore.go`: structural recursion on a fuel argument, behind `dite (0 < y)` | by the step equations and a decision bridge (ADR-025) |
| gcd, land, lor, xor | well-founded recursion (`Nat.gcd._unary`, `Nat.bitwise._unary`) compiled by `WellFounded.Nat.fix`, which recurses by `Nat.rec` on a fuel (`WellFounded.Nat.fix.go`), not by `WellFounded.fix` (decoded 2026-12-02 from arena `perf/loop-unfolded-once`) | not validated |
| log2 | `Nat.rec` with `Nat.div` inside | not accelerated |

## 4. Our checker on the probes

| Mode | The 14 probes | log2, pred, sqrt |
|---|---|---|
| `validated` | REJECTED: the fake bodies are not validated, so they unfold | REJECTED |
| `assume` | ACCEPTED, with `extensions: ext:Nat.<op>` | REJECTED |

This is the intended behaviour: `assume` matches the reference kernel and reports the assumption; `validated` never trusts a name.
