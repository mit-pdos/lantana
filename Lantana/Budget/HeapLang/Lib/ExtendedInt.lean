/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.ExtendedInt
public import Lantana.Budget.HeapLang.Tactics

/-! # Integers extended with `±∞`, paid by units

The specification `lt_spec` of `Lantana.HeapLang.ExtendedInt` with a unit of a depth in place of
fuel of a measure: the comparison `lt` calls nothing and has the depth `ltDepth`, and a call is
paid by one unit of it for each obligation of the bill of the thread, in fuel of any layer `L`.
The extended integers, their representation, the order and the program are those of
`Lantana.HeapLang.ExtendedInt`.

## Main statements
`ltDepth`, `lt_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.ExtendedInt.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.ExtendedInt.ExtInt
open scoped Lantana.HeapLang.Sig

/-- The depth of `lt`, which calls nothing. -/
abbrev ltDepth : Depth := Depth.above []

section Spec
variable {S : Sig}

/-- `lt` returns whether `LtRel` holds; the call is paid by a unit of `ltDepth` for each
obligation of the bill `D` of the thread. -/
theorem lt_spec (L : Layer) (i : ThreadId) (D : OblIds) (x y : ExtInt) :
    l{{ thCarriers i D ∗ Budget.unit D L ltDepth }}
      hl(v(&lt) v(&(intoVal x)) v(&(intoVal y))) @ i
    l{{ RET hl_val(#(decide (LtRel x y))); thCarriers i D }} := by
  lwp_start
  iintro ⟨HD, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  rw [decide_ltRel]
  unfold lt
  rcases x with _ | a | _ <;> rcases y with _ | b | _ <;> simp only [intoVal, ltb] <;>
    gas_pures <;> lwp_value <;> imodintro <;> iapply HΦ <;> iframe HT HD

end Spec

end Lantana.HeapLang.ExtendedInt.Budgeted

end
