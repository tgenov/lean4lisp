-- Source of lean-m3.ndjson (Lean v4.36.0):
--   lean -o M3Fix.olean M3Fix.lean
--   LEAN_PATH=.:<toolchain>/lib/lean leanexport M3Fix -- Ev Vec W Tm Two Pt accVal_refl zero_refl
-- Then one theorem was appended by hand (the elaborator does not unfold theorems):
--   theorem accVal_eq : accVal = Nat.zero := @Eq.refl Nat Nat.zero
-- `leanchecker --from-export` accepts the result.  accVal_eq needs iota on Acc.rec with
-- the theorem acc0 as major premise, so it needs theorem unfolding (SPECIFICATION.md Q-3).
mutual
inductive Ev : Nat → Prop
  | zero : Ev Nat.zero
  | succ : (n : Nat) → Od n → Ev (Nat.succ n)
inductive Od : Nat → Prop
  | succ : (n : Nat) → Ev n → Od (Nat.succ n)
end

inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α Nat.zero
  | cons : {n : Nat} → α → Vec α n → Vec α (Nat.succ n)

inductive W (α : Type) (β : α → Type) : Type
  | sup : (a : α) → (β a → W α β) → W α β

mutual
inductive Tm : Type
  | var : Nat → Tm
  | app : Tm → Args → Tm
inductive Args : Type
  | nil : Args
  | cons : Tm → Args → Args
end

inductive Two : Prop
  | a | b

structure Pt where
  x : Nat
  y : Nat

-- Q-3 probe: iota whose major premise is a theorem (a proof of Acc).
theorem acc0 : Acc (fun (_ _ : Nat) => False) Nat.zero := Acc.intro Nat.zero (fun _ h => h.elim)

def accVal : Nat := @Acc.rec Nat (fun _ _ => False) (fun _ _ => Nat) (fun _ _ _ => Nat.zero) Nat.zero acc0

theorem accVal_refl : accVal = accVal := rfl
theorem zero_refl : Nat.zero = Nat.zero := rfl
