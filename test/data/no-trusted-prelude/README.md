# No-Trusted-Prelude Adversarial & Control NDJSON 3.1.0 Suite (`OP-9`)

Self-contained Lean 4 export format `3.1.0` benchmark suite testing **prelude-spoofing resistance** when checking standalone `.ndjson` proof streams without a pre-loaded trusted `.olean` prelude.

Generated deterministically by [`scripts/gen-no-trusted-prelude.py`](../../../scripts/gen-no-trusted-prelude.py) and verified by [`scripts/test-no-trusted-prelude.py`](../../../scripts/test-no-trusted-prelude.py) (`make no-trusted-prelude-test`).

## Threat Model & Zero-Axiom `False` Exploit Construction

In the Lean Kernel Arena and external proof-auditing workflows, a checker receives a standalone `.ndjson` stream that defines its own `Eq`, `Bool`, `Nat`, `String`, `Quot`, and `Nat.*` arithmetic operations from scratch.

If a kernel accelerates `natVal`, `strVal`, or `Nat.<op>` **by constant name alone** without verifying inductive shapes (`NAT-SHAPE`, `BOOL-SHAPE`, `STR-SHAPE`) and recursive defining equations (`NATOP-VALID`), an untrusted stream can prove `False` (`∀ (P : Prop), P`) with **zero axioms**:

1. Define genuine `Eq`, `Bool`, `Nat`, and `def False : Prop := ∀ (P : Prop), P`.
2. Define a forged constant-returning operation, e.g. `def Nat.add (x y : Nat) : Nat := 0`.
3. Prove `lem : ∀ (x : Nat), Eq Nat 0 (Nat.add x 1) := fun x => Eq.refl Nat 0`.
   - Under binder `x : Nat`, `x` is a free variable rather than a `natVal` literal, so literal hardware acceleration cannot fire; `Nat.add x 1` delta-unfolds to `0`, and `lem` type-checks cleanly.
4. Instantiate `bad_eq : Eq Nat 0 1 := lem 0`, then transport `True.intro` along `isZero : Nat → Prop` via `Eq.rec` to obtain **`theorem contradiction : False`** (`AXIOMS: none`).
   - A **no-trusted-prelude kernel** (`lean4lisp-kc` / `lean4lisp-cl`) checks `NATOP-VALID` before accelerating `Nat.add`, detects that `Nat.add` violates `Nat.add 0 y ≡ y`, falls back to definitional unfolding (`0 ≡ 1` fails), and **REJECTS** `bad_eq`.
   - A **name-trusting kernel** (including `leanchecker --from-export` in `v4.36.0`) accelerates `Nat.add 0 1` to `1` during conversion, accepting `bad_eq` and **`theorem contradiction : False` with zero axioms**.

## Corpus Summary (30 Cases)

| Directory | Count | Rules Covered | Expected Verdict |
|---|---:|---|---|
| `good/` | 2 | `NATOP-VALID` (`12 * 13 = 156`), `Q-INIT` (`Quot.lift` $\beta$-reduction) | `ACCEPTED` (`0` axioms) |
| `bad/` (`NAT-SHAPE` / `STR-SHAPE`) | 10 | `Nat` as axiom/def/0-ctor/1-ctor/renamed/swapped/`Prop`/poly; `String` 0-ctor/wrong-ctor | `REJECTED` |
| `bad/` (`NATOP-VALID` / `BOOL-SHAPE`) | 12 | Zero-axiom `theorem contradiction : False` for forged `add`, `sub`, `mul`, `pow`, `div`, `mod`, `gcd`, `xor`, `land`, `shiftLeft`, `beq`, and swapped `Bool` | `REJECTED` |
| `bad/` (`Q-INIT` / `R-QUOT-1`) | 3 | Forged `def Quot := α → α` + `quot Quot.mk`; forged `axiom Quot.mk` + `quot Quot.ind`; `quot Quot` without `Eq` | `REJECTED` |
| `policy/` | 3 | Forged `axiom propext : False` and `Classical.choice` under `--allow-standard-axioms`; Unicode bidi U+202E under `--strict-names` | `REJECTED` |

## Empirical Cross-Check (`build/no-trusted-prelude-report.json`)

- **`lean4lisp-kc` (standalone C11 `build/kc-interp` + `kernel/*.kc`)**: `30 / 30` expected verdicts (`0` wrong accepts).
- **`lean4lisp-cl` (`build/lean4lisp`)**: `30 / 30` expected verdicts (`0` wrong accepts).
- **`leanchecker --from-export` (`leanprover/lean4:v4.36.0`)**: diverges on **20 / 24** `bad/` cases (accepts 7 forged-`Nat` literal cases, 2 forged-`String` literal cases including 0-constructor empty `String`, and all 11 forged-`Nat.*` zero-axiom proofs of `False`; rejects `nat-univ-poly-lit`, `forged-bool-swapped-beq-false`, and all 3 `Q-INIT` quotient cases).
