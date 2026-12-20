/-
  O_INT_1_Bridge.lean -- End-to-End Composition of O-INT-1 with DeclTTBridge.

  Composes the mechanised CEK+S2-memo interpreter soundness theorem (`O_INT_1`)
  with the unparameterised concrete kernel soundness theorem (`DeclTTBridge`):
  whenever the executable CEK machine (`runCEKPlain` or `RunCEKMemo`) accepts a
  reader call, a core judgment (`whnf`, `defeq`, `infer`), or a declaration
  (`check-declaration`) on the exported `KCModel` program, the corresponding
  declarative Lean 4 type-theory (`DeclTT`) and `DenotesExport` judgment holds.
-/
import O_INT_1
import DeclTTBridge

namespace Lean4Lisp.Proofs.O_INT_1_Bridge

open KC
open Lean4Lisp.Kernel
open Lean4Lisp.Proofs.DeclTT
open Lean4Lisp.Proofs.O_CORE (mkScope)
open Lean4Lisp.Proofs.O_INT_1
open Lean4Lisp.Proofs.DeclTTBridge

/-- Executable CEK reader soundness on `KCModel` (composing O-INT-1 + O-READ-1). -/
theorem O_INT_1_concrete_reader_cek_sound
    {n : Nat} {lines : List Val} {res : Val}
    (hrun : runCEKPlain prog n
      (CEKState.eval fn_read_export.body [("lines", O_READ_1.encodeList lines)] [] [])
      = some (Result.val res)) :
    ∃ first rest items,
      lines = first :: rest ∧
      first ≠ Val.con "JBad" [] ∧ O_READ_1.JsonKeysOk first ∧
      O_READ_1.ValidHeader prog first ∧
      (∀ v ∈ rest, v ≠ Val.con "JBad" [] ∧ O_READ_1.JsonKeysOk v) ∧
      res = Val.con "Items" [O_READ_1.encodeList items] ∧
      (∀ it ∈ items, O_READ_1.WFInputItem it) ∧
      O_READ_1.DenotesExport lines items :=
  O_END_TO_END_concrete_kernel_sound.1.1 lines res (O_INT_1_cek_sound hrun)

/-- Executable CEK `whnf` soundness directly in `DeclTT` (composing O-INT-1 + O-RED-1). -/
theorem O_INT_1_concrete_whnf_cek_sound
    {n : Nat} {E Δ : Val} {Γ : CtxData} {e e' : Val}
    (hS : NonNegVal (mkScope E Δ Γ)) (he : NonNegVal e)
    (hrun : runCEKPlain prog n
      (CEKState.eval fn_whnf.body [("s", mkScope E Δ Γ), ("e", e)] [] [])
      = some (Result.val e')) :
    DeclDefEq E Δ Γ e e' :=
  O_END_TO_END_concrete_kernel_sound.2.1.1 hS he (O_INT_1_cek_sound hrun)

/-- Executable CEK `defeq` soundness directly in `DeclTT` (composing O-INT-1 + O-CONV-1). -/
theorem O_INT_1_concrete_defeq_cek_sound
    {n : Nat} {E Δ : Val} {Γ : CtxData} {a b : Val}
    (hS : NonNegVal (mkScope E Δ Γ)) (ha : NonNegVal a) (hb : NonNegVal b)
    (hrun : runCEKPlain prog n
      (CEKState.eval fn_defeq.body [("s", mkScope E Δ Γ), ("a", a), ("b", b)] [] [])
      = some (Result.val (Val.con "True" []))) :
    DeclDefEq E Δ Γ a b :=
  O_END_TO_END_concrete_kernel_sound.2.1.2.1 hS ha hb (O_INT_1_cek_sound hrun)

/-- Executable CEK `infer` soundness directly in `DeclTT` (composing O-INT-1 + O-INF-1). -/
theorem O_INT_1_concrete_infer_cek_sound
    {n : Nat} {E Δ : Val} {Γ : CtxData} {e T : Val}
    (hS : NonNegVal (mkScope E Δ Γ)) (he : NonNegVal e)
    (hrun : runCEKPlain prog n
      (CEKState.eval fn_infer.body [("s", mkScope E Δ Γ), ("e", e)] [] [])
      = some (Result.val T)) :
    DeclHasType E Δ Γ e T :=
  O_END_TO_END_concrete_kernel_sound.2.1.2.2 hS he (O_INT_1_cek_sound hrun)

/-- Executable CEK+S2-memo `infer` soundness directly in `DeclTT`. -/
theorem O_INT_1_concrete_infer_cek_memo_sound
    {memoLimit : Nat} {E Δ : Val} {Γ : CtxData} {e T : Val}
    (hS : NonNegVal (mkScope E Δ Γ)) (he : NonNegVal e)
    (hrun : RunCEKMemo prog memoLimit
      (CEKState.eval fn_infer.body [("s", mkScope E Δ Γ), ("e", e)] [] [])
      (Result.val T)) :
    DeclHasType E Δ Γ e T :=
  O_END_TO_END_concrete_kernel_sound.2.1.2.2 hS he (O_INT_1_cek_memo_sound hrun)

end Lean4Lisp.Proofs.O_INT_1_Bridge
