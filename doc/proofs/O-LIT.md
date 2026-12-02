# O-LIT: soundness of the literal rules

Status: sketched (written argument, not mechanised), 2026-12-01; `div`, `mod` and `shiftRight` added 2026-12-02 (ADR-025). Obligations O-LIT-1 and O-LIT-2 of CORRECTNESS.md. Rules: SPECIFICATION.md §4.8 (T-NATLIT, T-STRLIT, NAT-SHAPE, BOOL-SHAPE, STR-SHAPE), §5.3 (R-NATOP), §6.1 (C-NATLIT, C-STRLIT), §7.3 (NATOP-VALID), §9.5 (extensions). Code: `kernel/literal.kc` (KC kernel) and `src/kernel/literal.lisp` (CL prototype). In the KC kernel the validation flag is the `validated` field of the constant, the Lisp functions of F6 are the KC functions `natop-compute`, `nat-pow`, `nat-gcd` and `bitwise` (from the primitives of calculus.md §3), and the recording of an assumed use is the `allowed` list of the mode (NatAssume allowed), which every constant checked in that mode records (kernel/encoding.md §5).

## 1. Setting

Let ⊢ be the judgments of the core theory: SPECIFICATION.md §4 to §7 without the literal rules. Let ⊢ₗ be the judgments with the literal rules. We must show: a judgment that the kernel derives in ⊢ₗ, with no extension ID reported, also holds in ⊢. With extension IDs, it holds relative to them (assumption A-EXT).

**Expansion.** For a term t, ⟦t⟧ replaces each literal by its expansion:

- ⟦natLit n⟧ = Nat.succⁿ Nat.zero;
- ⟦strLit s⟧ = String.ofList (List.cons.{0} Char (Char.ofNat ⟦natLit c₁⟧) (… (List.nil.{0} Char))), with c₁ … cₖ the code points of s;
- ⟦·⟧ commutes with every other term former.

⟦·⟧ commutes with substitution and with universe instantiation, because literals contain no variables and no universe parameters.

## 2. O-LIT-1: literals are abbreviations

**Claim.** If NAT-SHAPE holds in E, then E; Γ ⊢ₗ J implies ⟦E⟧; ⟦Γ⟧ ⊢ ⟦J⟧ for the judgments J that use only T-NATLIT, T-STRLIT, C-NATLIT, C-STRLIT and the core rules (STR-SHAPE for the string rules).

**Proof sketch**, by induction on the derivation. Every core rule maps to itself, because ⟦·⟧ commutes with the term formers and with substitution. The literal rules:

1. **T-NATLIT.** ⟦natLit n⟧ = Nat.succⁿ Nat.zero. NAT-SHAPE gives `Nat.zero : Nat` and `Nat.succ : Nat → Nat` as checked constants of E, with exactly these types and no universe parameters. By T-CONST and n uses of T-APP, ⊢ Nat.succⁿ Nat.zero : Nat.
2. **T-STRLIT.** STR-SHAPE gives the exact types of `Char`, `Char.ofNat`, `List.nil`, `List.cons` and `String.ofList`. By T-CONST and T-APP, and step 1 for the code points: `Char.ofNat ⟦natLit c⟧ : Char`; `List.nil.{0} Char : List.{0} Char` (because `Char : Sort 1 = Sort (0+1)`); each `List.cons.{0} Char x l : List.{0} Char`; and so the expansion has the type `String`.
3. **C-NATLIT.** `natLit 0 ≡ Nat.zero` and `natLit (n+1) ≡ Nat.succ (natLit n)` map to syntactic identities: ⟦natLit (n+1)⟧ = Nat.succ ⟦natLit n⟧. The reduction `Nat.succ a ~> natLit (n+1)` when whnf(a) = natLit n: ⟦Nat.succ a⟧ = Nat.succ ⟦a⟧, and ⟦a⟧ ≡ Nat.succⁿ Nat.zero by the induction hypothesis for the whnf steps; then congruence. The case whnf(a) = Nat.zero is the same with n = 0.
4. **C-STRLIT.** `strLit s ≡ expansion` maps to a syntactic identity.
5. **Conversion of two literals.** The kernel returns T only for equal values (equal strings). Then the expansions are identical. A NIL result is no claim (SPECIFICATION.md §6.1, semi-decision).
6. **natLit against a whnf** (`%nat-lit-vs-p`). T only for `natLit 0` against `Nat.zero` (an identity under ⟦·⟧), or for `natLit (n+1)` against `Nat.succ x` when `natLit n ≡ x` (induction hypothesis, then congruence).
7. **Iota and projection on a literal major premise.** The kernel replaces the literal by `Nat.zero` / `Nat.succ (natLit (n-1))` (an identity under ⟦·⟧), or a string literal by the whnf of its expansion (the identity, then reduction). Then the core rule applies.

**Why the shape checks are necessary.** Without NAT-SHAPE, step 1 fails. Example: an inductive `Nat` with no constructors would get `natLit 0 : Nat`, an inhabitant of an empty type, and `False` follows from `Nat.rec`. The test `r-lit-2-literal-typing-needs-shape` covers this case.

**Axioms.** A derivation in ⊢ of ⟦J⟧ uses the constants of the expansions. The kernel counts them for axiom tracking (`expr-dependencies`). So the reported axiom set of a constant is the axiom set of its expanded form. Test: `r-lit-3-expansion-axioms-are-tracked`.

## 3. O-LIT-2: validated operations

**Claim.** Let `Nat.op` be a constant of E with the flag `:natop-validated`, and let `f` be its Lisp function (`*natops*`). For all m, n:

    E ⊢ Nat.op ⟦natLit m⟧ ⟦natLit n⟧ ≡ ⟦natLit f(m,n)⟧

(for `beq` and `ble`, the right side is `Bool.true` or `Bool.false`). So R-NATOP on a validated operation is admissible in ⊢: it adds no new equation.

**Facts used.**

- (F1) Substitution. If Γ, x : A ⊢ a ≡ b and Γ ⊢ t : A, then Γ ⊢ a[t/x] ≡ b[t/x]. This is a property of the type theory [L4L].
- (F2) Congruence of ≡ (C-APP) and transitivity.
- (F3) The flag is set only by `natop-validate` (`decl.lisp`). It derived each defining equation of SPECIFICATION.md §7.3 by `defeq-p`, for fresh variables x, y : Nat, in an extension of E that holds the new constant. The context was new: a new conversion cache, and the mode `off`. So no R-NATOP step took part, validated or assumed. By O-CONV-1 (the core conversion is sound) and O-LIT-1 (C-NATLIT), each equation holds in ⊢.
- (F4) E is monotone and a name is declared once (ENV-2, D-FRESH). So the constant that R-NATOP finds by name later is the constant that was validated, with the same value. The flag is kernel data (the `extra` slot), never input.
- (F5) NAT-SHAPE and the exact type `Nat → Nat → Nat` (or `→ Bool` with BOOL-SHAPE) were checked at validation time and are checked again at each use.
- (F6) The Lisp function `f` computes the mathematical function of the equations: `+`; `max 0 (a-b)`; `*`; `expt`; `ash a b` (0 for a = 0); `=`; `<=`; `floor a b` (0 for b = 0); `mod a b` (a for b = 0); `ash a (-b)` (0 for b ≥ len(a)). This is a trusted fact about SBCL integers (SOUNDNESS.md §2.3, assumption A-HOST).
- (F7) For `div`, `mod` and `shiftRight` the terms of the equations are built by NATOP-TERM (SPECIFICATION.md §7.3): each premise of T-CONST, T-APP, T-LAM, T-VAR, T-NATLIT and T-PROJ was checked, the T-APP premises by conversion. So each equation of F3 is a judgment between two well-typed terms of convertible types, in the context of its fresh variables; F1 applies to it.

**Proof for `add`.** Write N(k) for ⟦natLit k⟧ = Nat.succᵏ Nat.zero. Induction on n.

- n = 0. Equation 1 with x := N(m) (F1): `add N(m) Nat.zero ≡ N(m)`. And N(0) = Nat.zero.
- n + 1. Equation 2 with x := N(m), y := N(n) (F1): `add N(m) (Nat.succ N(n)) ≡ Nat.succ (add N(m) N(n))`. By the induction hypothesis and congruence (F2), this is `≡ Nat.succ N(m+n) = N(m+n+1)`. And N(n+1) = Nat.succ N(n).

**`sub`.** First `pred N(0) ≡ N(0)` and `pred N(k+1) ≡ N(k)` by the two `pred` equations (F1). Then induction on n: `sub N(m) N(n+1) ≡ pred (sub N(m) N(n)) ≡ pred N(m ∸ n) ≡ N(m ∸ (n+1))`.

**`mul`.** Needs `add` validated (`natop-equations` lists it; `natop-validate` checks the flag in the same environment). Induction on n: `mul N(m) N(n+1) ≡ add (mul N(m) N(n)) N(m) ≡ add N(mn) N(m) ≡ N(mn+m)`, by the lemma for `add`.

**`pow`.** Needs `mul` validated. Induction on n: `pow N(m) N(n+1) ≡ mul (pow N(m) N(n)) N(m) ≡ N(mⁿ · m)`.

**`shiftLeft`.** Needs `mul` validated. Claim for all m, by induction on n: `shiftLeft N(m) N(n) ≡ N(m · 2ⁿ)`. Step: `shiftLeft N(m) N(n+1) ≡ shiftLeft (mul N(2) N(m)) N(n) ≡ shiftLeft N(2m) N(n) ≡ N(2m · 2ⁿ)`; the induction hypothesis is used at 2m, so the claim must hold for all m. The Lisp function gives `ash m n` = m · 2ⁿ, and 0 for m = 0.

**`beq`, `ble`.** Claim for all n, by induction on m, with a case split on n. `beq`: (0,0) gives `true`; (0, n+1) and (m+1, 0) give `false`; (m+1, n+1) gives `beq N(m) N(n)`, which is the induction hypothesis. `ble`: (0, n) gives `true` in both sub-cases; (m+1, 0) gives `false`; (m+1, n+1) gives `ble N(m) N(n)`.

**`div` and `mod`** (equations NATOP-DIV, NATOP-MOD of SPECIFICATION.md §7.3; they need `ble` and `sub` validated, so the lemmas for `ble` and `sub` hold). Notation of §7.3: Z, `intro` (the constructor of the structure `Decidable`), c₀, c₁, c₂, L. All the equations hold for their fresh variables (F3, F7), so for all closed well-typed instances (F1). "Proof term" below means any closed term of the stated type; nothing depends on which one, because the claims quantify over all of them.

*Lemma D (decisions).* Let s be a closed term of type `Decidable c` with `proj Decidable 0 s ≡ true`. Then for all t : c → Nat and e : ¬c → Nat, `dite Nat c s t e ≡ t q` for some proof term q : c, and `ite Nat c s a b ≡ a`. The same with `false`, `e q′` (q′ : ¬c) and b.
Proof. `Decidable` is a structure-like inductive type and `Decidable c : Sort 1` is not a proposition, so C-ETA-STRUCT gives `s ≡ intro c (proj 0 s) (proj 1 s)`. With `proj 0 s ≡ true` and congruence, `s ≡ intro c true r` with r = `proj 1 s`; r has the type `Bool.Reflects (proj 0 s) c ≡ Bool.Reflects true c`. D-T with p := r gives `dite Nat c (intro c true r) t e ≡ t r`. The term `t r` is well typed: NATOP-TERM checked `c ≡ Bool.Reflects true c` when it built `t p` (F7), so r : c, and q := r. I-T gives the `ite` case directly. The `false` case uses D-F, I-F and `¬c ≡ Bool.Reflects false c`. ∎

*Decisions on numerals.* For s = `Nat.decLe N(a) N(b)`: B-LE gives `proj 0 s ≡ ble N(a) N(b)`, which is `true` if a ≤ b and `false` otherwise (lemma for `ble`). For s = `Nat.decLt Z N(b)`: B-LT gives `proj 0 s ≡ ble (succ zero) N(b) = ble N(1) N(b)`, which is `true` iff b ≥ 1.

*Lemma G (fuel).* For all d ≥ 1, all k, all m < k and all proof terms hy, h of the types that `go` expects: `Nat.div.go N(d) hy N(k) N(m) h ≡ N(⌊m / d⌋)` and `Nat.modCore.go N(d) hy N(k) N(m) h ≡ N(m mod d)`.
Proof by induction on k. k = 0: there is no m < 0. Step k = k′ + 1, so `N(k) ≡ succ N(k′)` (C-NATLIT); h has the type `N(m) < succ N(k′)` up to conversion, so G-DIV applies with y, hy, f, x, h := N(d), hy, N(k′), N(m), h:
`go … ≡ dite Nat c₁ (Nat.decLe N(d) N(m)) (λ h′. succ (go N(d) hy N(k′) (Nat.sub N(m) N(d)) L)) (λ _. zero)`.
- If d ≤ m: Lemma D gives the then branch at some proof term q, so `≡ succ (go N(d) hy N(k′) (Nat.sub N(m) N(d)) L[q/h′])`. By the lemma for `sub`, `Nat.sub N(m) N(d) ≡ N(m − d)`, and L[q/h′] is a proof term of `N(m − d) < N(k′)` up to conversion. The fuel invariant holds: m < k′ + 1 and d ≥ 1 give m − d < k′. The induction hypothesis, for this proof term, gives `N(⌊(m − d)/d⌋)`, and `succ N(⌊(m − d)/d⌋) = N(⌊m/d⌋)` because d ≤ m.
- If d > m: Lemma D gives the else branch, `zero = N(0) = N(⌊m/d⌋)`.
For `modCore.go` the same with G-MOD: the then branch gives `(m − d) mod d = m mod d`, the else branch gives `N(m) = N(m mod d)`. ∎

*Claim for `div`.* `div N(m) N(n) ≡ N(f(m, n))` with f(m, 0) = 0 and f(m, n) = ⌊m/n⌋. W-DIV gives `dite Nat c₀ (Nat.decLt Z N(n)) (λ hy. go N(n) hy (succ N(m)) N(m) (Nat.lt_succ_self N(m))) (λ _. zero)`. If n = 0, Lemma D (`ble N(1) N(0) ≡ false`) gives `zero`. If n ≥ 1, it gives `go N(n) q N(m+1) N(m) (Nat.lt_succ_self N(m))` for a proof term q, and Lemma G with d = n, k = m + 1 > m gives `N(⌊m/n⌋)`.

*Claim for `mod`.* f(m, 0) = m and f(m, n) = m mod n. First `modCore N(m) N(n) ≡ N(f(m, n))` exactly as for `div` with W-MOD (the else branch gives `N(m) = N(m mod 0)` in Lean's convention). Then `mod N(0) N(n) ≡ zero` by M-0 (N(0) = `Nat.zero`), and 0 mod n = 0 for every n, also n = 0. And `mod N(m+1) N(n) ≡ ite Nat c₂ (Nat.decLe N(n) N(m+1)) (modCore N(m+1) N(n)) N(m+1)` by M-1. If n ≤ m + 1, Lemma D gives `modCore N(m+1) N(n) ≡ N(f(m+1, n))`. If n > m + 1, it gives `N(m+1) = N((m+1) mod n)`.

**`shiftRight`** (S-0, S-1; needs `div` validated). Claim for all m, by induction on n: `shiftRight N(m) N(n) ≡ N(⌊m / 2ⁿ⌋)`. n = 0: S-0. Step: S-1 gives `div (shiftRight N(m) N(n)) N(2) ≡ div N(⌊m/2ⁿ⌋) N(2) ≡ N(⌊m/2ⁿ⁺¹⌋)` by the induction hypothesis and the claim for `div`. The Lisp function gives 0 for n ≥ len(m), and `ash m (−n)` = ⌊m/2ⁿ⌋ otherwise.

**Declaration order.** The constants of the equations are in the dependency cone of the operation, so they are declared before it (SPECIFICATION.md §7.3). The argument uses E at the time of the check only; E grows monotonically (F4), so every equation still holds later.

**Not validated.** `gcd`, `land`, `lor` and `xor` use well-founded recursion compiled by `WellFounded.Nat.fix` (through `Nat.gcd._unary` and `Nat.bitwise._unary`), which recurses by `Nat.rec` on a fuel (`WellFounded.Nat.fix.go`). Their equations would need facts about `PSigma` and the fuel bound. These operations accelerate only in mode `assume`, and each use is reported (A-EXT).

## 4. Size guard and resource limits

The guard (SPECIFICATION.md §5.3) only decides whether to compute. A failed guard signals UNSUPPORTED, so the verdict is UNKNOWN. It never makes a conversion return T. Fuel and depth exhaustion inside NATOP-VALID make the declaration UNKNOWN; they never set the flag.

## 5. What remains trusted

- (F6): 14 one-line Lisp forms and SBCL's integer arithmetic.
- (F7): the checked-term builder of NATOP-TERM (`%t-*` in `literal.lisp`) applies the typing rules faithfully.
- The list of 14 operation names. It affects only which operations can accelerate. It cannot cause a false ACCEPTED in mode `validated`, because acceleration there needs the validation flag. In mode `assume` it decides which uses are reported; a name that is not in the list (for example `Nat.log2`) never accelerates.
- O-CONV-1, the soundness of the core conversion, which F3 uses.
