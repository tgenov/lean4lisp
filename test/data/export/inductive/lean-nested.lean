-- Source of lean-nested.ndjson (Lean v4.36.0):
--   lean -o NestFix.olean NestFix.lean
--   LEAN_PATH=.:<toolchain>/lib/lean leanexport NestFix -- Tree ATree LL MT PT RT MJ Tree.size_ex ATree.count_ex
-- `leanchecker --from-export` accepts the result.  The recursors show the order of the
-- auxiliary types and the names I.rec_1, I.rec_2, ... (doc/design/inductive.md §9):
--   ATree: Array (ATree α) is aux 1 (rec_1), then List (ATree α) from Array.mk is aux 2.
--   LL: List (List LL) is aux 1, List LL is aux 2.
--   MT/MU: List MU (from MT.mk) is aux 1, Option MT (from MU.mk) is aux 2; MT.rec_1, MT.rec_2.
--   MJ: OdL MJ gives an aux for every member of OdL's block, in block order: EvL MJ, OdL MJ.
-- Tree.size_ex and ATree.count_ex need iota on the auxiliary recursors (List.cons,
-- Array.mk majors).
-- Lean rejects this declaration ("nested inductive datatypes parameters cannot contain
-- local variables"), so it is not in the fixture; test-nested.lisp builds it:
--   inductive OT : Nat → Type where
--     | leaf : OT 0
--     | node : (n : Nat) → List (OT n) → OT (n+1)
inductive Tree where
  | node : List Tree → Tree

inductive ATree (α : Type u) where
  | leaf : α → ATree α
  | node : Array (ATree α) → ATree α

inductive LL where
  | mk : List (List LL) → LL

mutual
inductive MT where
  | mk : List MU → MT
inductive MU where
  | mk : Option MT → MU
end

inductive PT where
  | mk : Nat → List (Prod PT PT) → PT

inductive RT where
  | mk : (Nat → List RT) → RT

mutual
inductive EvL (α : Type) where
  | nil : EvL α
  | cons : α → OdL α → EvL α
inductive OdL (α : Type) where
  | cons : α → EvL α → OdL α
end

inductive MJ where
  | mk : OdL MJ → MJ

noncomputable def Tree.size (t : Tree) : Nat :=
  @Tree.rec (fun _ => Nat) (fun _ => Nat) (fun _ ih => ih + 1) 0 (fun _ _ ih1 ih2 => ih1 + ih2) t

theorem Tree.size_ex : Tree.size (Tree.node [Tree.node [], Tree.node []]) = 3 := rfl

noncomputable def ATree.count (t : ATree Nat) : Nat :=
  @ATree.rec Nat (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun n => n) (fun _ ih => ih)
    (fun _ ih => ih) 0 (fun _ _ ih1 ih2 => ih1 + ih2) t

theorem ATree.count_ex : ATree.count (ATree.node #[ATree.leaf 2, ATree.leaf 5]) = 7 := rfl
