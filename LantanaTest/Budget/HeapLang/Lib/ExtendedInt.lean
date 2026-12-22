/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Lib.ExtendedInt

/-! # Tests of the extended integers paid by units

A client of `ExtendedInt.Budgeted.lt_spec` at a variable signature, with a depth of its own above
`ltDepth`: its arguments are pairs built by the program, each a value after a pure step, and the
call is paid by `gas_unit` and applied by `lwp_apply`. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Lib.ExtendedInt
open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.ExtendedInt Lantana.HeapLang.ExtendedInt.ExtInt
open Lantana.HeapLang.ExtendedInt.Budgeted (ltDepth)
open scoped Lantana.HeapLang.Sig Lantana.HeapLang.ExtendedInt

/-- A client that compares the finite `n` with `+∞`, both built as pairs. -/
def ltClient : Val := hl_val(λ n, v(&ExtendedInt.lt) (#1, n) (#2, #()))

/-- The depth of `ltClient`, above that of `lt`. -/
abbrev ltClientDepth : Depth := Depth.above [ltDepth]

section Client
variable {S : Sig}

/-- The client from `ExtendedInt.Budgeted.lt_spec`: every integer is below `+∞`. -/
theorem ltClient_spec (L : Layer) (i : ThreadId) (D : OblIds) (n : Int) :
    l{{ thCarriers i D ∗ Budget.unit D L ltClientDepth }}
      hl(v(&ltClient) #n) @ i
    l{{ RET hl_val(#true); thCarriers i D }} := by
  lwp_start
  iintro ⟨HD, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold ltClient
  gas_pures
  gas_unit HB : ltDepth
  lwp_apply ExtendedInt.Budgeted.lt_spec L i D (fin n) +∞ $$ [$HD $HB] with ⟨HT, HD⟩
  simp only [decide_ltRel, ltb]
  iapply HΦ
  iframe HT HD

end Client

end LantanaTest.Budget.HeapLang.Lib.ExtendedInt

end
