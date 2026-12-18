# O-QUOT-1: soundness of quotient declarations and reduction

Status: mechanised sorry-free in Lean 4 v4.36.0 (`meta/proofs/O_QUOT_1.lean`, composed in `meta/proofs/O_END_TO_END.lean`, self-verified across CL, KC-Lisp, and `kc/ref/interp.c`); written proof 2026-12-13. Obligation O-QUOT-1 of `CORRECTNESS.md`.
Code: `kernel/quot.kc` (`check-quot`, `quot-name`, `nm2`, `quot-uparams-ok?`, `quot-has-kind?`, `quot-prereqs-ok?`, `eq-shape-ok?`, `eq-type`, `eq-refl-type`, `rel-type`, `quot-app`, `quot-type`) and `kernel/reduce.kc` (`quot-step`, lines 338–356).
Specification: `SPECIFICATION.md §7.6` (Q-INIT) and `§5.1` (R-QUOT).
Dependencies: `O-ENV-1` (`doc/proofs/O-ENV.md`), `O-CORE` (`O-INF-1`, `O-RED-1`), `O-DECL-1` (`doc/proofs/O-DECL.md`).

---

## 1. Statement (O-QUOT-1)

Let `env` satisfy ENC-5 and ENC-6. If `(check-quot env name us type q) ⇓ (Ok env')`, then:
1. `name ∉ dom(⟦env⟧)` (D-FRESH);
2. `name`, `us`, `type`, `q` match one of the four fixed quotient constants of `SPECIFICATION.md §7.6` (`Q-INIT`), with `Eq` and `Eq.refl` present in `env` with their exact shapes;
3. `⟦env⟧; us; · ⊢ type : Sort s` (`O-INF-1`), and `type` is closed (ENC-6);
4. `env'` satisfies ENC-5 and ENC-6, with `⟦env'⟧ = ⟦env⟧, (name ↦ (QuotK q, us, type))` and transitive assumption set (ENC-7).
5. `R-QUOT` (`quot-step` in `kernel/reduce.kc`) fires only on `(QuotK (QLift))` and `(QuotK (QInd))` constants with a `(QuotK (QCtor))` major premise, implementing `SPECIFICATION.md §5.1 R-QUOT`.

---

## 2. Verification of the fixed de Bruijn types (`kernel/quot.kc:124-206`)

Under the de Bruijn convention of `kernel/encoding.md §3` (`(BVar i)` = `i`-th enclosing binder from the inside):

1. **`eq-type w` (`quot.kc:129-130`):** `(Pi (Sort w) (Pi (BVar 0) (Pi (BVar 1) (Sort (Zero)))))` decodes to `Π (α : Sort w) (a : α) (b : α), Prop` (`LC(_, 0)`, no `FVar`).
2. **`eq-refl-type w` (`quot.kc:137-140`):** under `α : Sort w`, `a : α`, `α = (BVar 1)` and `a = (BVar 0)`; body is `Eq.{w} α a a`. Decodes to `Π (α : Sort w) (a : α), Eq.{w} α a a`.
3. **`rel-type k` (`quot.kc:147-148`):** `(Pi (BVar k) (Pi (BVar (+ k 1)) (Sort (Zero))))` decodes to `α → α → Prop` when `α` is `(BVar k)`.
4. **`quot-type q us` (`quot.kc:174-206`):**
   - `(QType)` with `us = [u]`: `Π (α : Sort u) (r : α → α → Prop), Sort u`.
   - `(QCtor)` with `us = [u]`: under `α, r`, `a : α` (`BVar 1`); under `α, r, a`, `Quot.{u} α r` (`BVar 2`, `BVar 1`).
   - `(QLift)` with `us = [u, v]`:
     - under `α, r, β`: `f : α → β` is `(Pi (BVar 2) (BVar 1))` (under `_ : α`, `β` is `BVar 1`);
     - under `α, r, β, f`: `a : α` (`BVar 3`), `b : α` (`BVar 4`), `_ : r a b` (`(BVar 4) (BVar 1) (BVar 0)`), and under that binder `β = BVar 4, f = BVar 3, a = BVar 2, b = BVar 1`, giving `Eq.{v} β (f a) (f b)`;
     - under `α, r, β, f, h`: `q : Quot.{u} α r` (`BVar 4`, `BVar 3`); result `β` (`BVar 3`).
   - `(QInd)` with `us = [u]`:
     - under `α, r`: `β : Quot.{u} α r → Prop` (`BVar 1`, `BVar 0`);
     - under `α, r, β`: `a : α` (`BVar 2`); under `a`, `β = BVar 1, α = BVar 3, r = BVar 2, a = BVar 0`, giving `β (Quot.mk.{u} α r a)`;
     - under `α, r, β, mk`: `q : Quot.{u} α r` (`BVar 3`, `BVar 2`); under `q`, `β q` (`(BVar 2) (BVar 0)`).

Every `quot-type` is closed (`LC(_, 0)` and `fvar-bound = 0`), and `equal` compares syntactic identity up to binder names/info (`kernel/encoding.md §3`).

---

## 3. Soundness of `check-quot` and `quot-step`

1. **`check-quot` (`quot.kc:34-51`):**
   - `check-fresh env name` verifies `name ∉ dom(⟦env⟧)` (`O-ENV-1`, D-FRESH).
   - `equal name (quot-name q)` enforces `Quot`, `Quot.mk`, `Quot.lift`, or `Quot.ind` according to `q`.
   - `quot-uparams-ok? us q` (`quot.kc:78-81`) verifies `name-list? us`, `distinct? us`, and `|us| = 2` for `QLift` and `1` otherwise (D-UPARAMS, Q-INIT).
   - `eq-shape-ok? env` (`quot.kc:92-118`) verifies `Eq ∈ env` is `InductiveK` with `p = 2, nidx = 1, ctors = [Eq.refl], |us| = 1`, `type = eq-type(Param w)`, and `Eq.refl ∈ env` is `CtorK` with `|us| = 1`, `type = eq-refl-type(Param w2)`.
   - `quot-prereqs-ok? env q` verifies genuine `(QuotK _)` provenance in `env` for prerequisite quotient constants: `Quot` with `(QuotK (QType))` for `QCtor`/`QLift`/`QInd`, and `Quot.mk` with `(QuotK (QCtor))` for `QInd` (`R-QUOT-1`: prevents substituting an ordinary `def Quot := α → α` and deriving `False` via `Quot.lift`).
   - `equal type (quot-type q us)` enforces exact syntactic equality with the fixed type of §2 (hence `type` is closed).
   - `ensure-sort s (infer s type)` derives `⟦env⟧; us; · ⊢ type : Sort s` (`O-INF-1`).
   - `env-insert` installs `(Constant name (QuotK q) us type (None) 0 (NoHint) axioms (False))`, preserving ENC-5 and ENC-6 (`O-ENV-1`, `O-DECL-1`).
2. **`R-QUOT` (`quot-step`, `reduce.kc:338-356`):**
   Only `check-quot` constructs `(QuotK _)`, so a constant of kind `(QuotK (QLift))` is `Quot.lift`, `(QuotK (QInd))` is `Quot.ind`, and `(QuotK (QCtor))` is `Quot.mk`.
   - `const-step` calls `quot-step s args pos` with `pos = 5` for `QLift` (`α, r, β, f, h, q`) and `pos = 4` for `QInd` (`α, r, β, mk, q`).
   - `quot-step` requires `pos < |args|` and `whnf s (nth args pos) = (Quot.mk α r a)` (a `QCtor` constant with `|margs| = 3`), and returns `(apply-args (App (nth args 3) (nth margs 2)) (drop (+ pos 1) args))` = `(f a) rest` (for `QLift`) or `(mk a) rest` (for `QInd`), matching `SPECIFICATION.md §5.1 R-QUOT`. ∎

---

## 4. Obligation status

Every function listed under `O-QUOT-1` in `CORRECTNESS.md` (`kernel/quot.kc`: `check-quot`, `quot-type`, `eq-shape-ok?`, `quot-uparams-ok?`, plus `quot-step` in `kernel/reduce.kc`) has been proved against its CONTRACT header and `SPECIFICATION.md §7.6, §5.1`. No contract gap or discrepancy was found.
