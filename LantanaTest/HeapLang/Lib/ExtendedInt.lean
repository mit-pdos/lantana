/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.ExtendedInt

/-! # Tests of the extended integers

The representations, the order and its decision, the program `lt`, and a client of `lt_spec` at
a variable signature, applied by `lwp_apply`: its arguments are pairs built by the program, each
a value after a pure step. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Lib.ExtendedInt
open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.ExtendedInt Lantana.HeapLang.ExtendedInt.ExtInt
open scoped Lantana.HeapLang.Sig Lantana.HeapLang.ExtendedInt

/-! ## The extended integers -/

/-- The representations, the order, and its decision by cases. -/
example : intoVal ((3 : Int) : ExtInt) = hl_val((#1, #(3 : Int))) := rfl
example : intoVal -∞ = hl_val((#0, #())) ∧ intoVal +∞ = hl_val((#2, #())) := ⟨rfl, rfl⟩
example : LtRel -∞ ((-7 : Int) : ExtInt) ∧ ¬ LtRel +∞ +∞ := by decide
example : decide (LtRel ((2 : Int) : ExtInt) ((5 : Int) : ExtInt)) = true := rfl

/-- `lt` compares the tags, then the integers. -/
example : ExtendedInt.lt = hl_val(λ a b,
    let ta := fst(a);
    let tb := fst(b);
    if ta < tb then #true
    else if tb < ta then #false
    else if ta = #1 then snd(a) < snd(b)
    else #false) := rfl

/-! ## A client of `lt_spec` -/

/-- A client that compares the finite `n` with `+∞`, both built as pairs. -/
def ltClient : Val := hl_val(λ n, v(&ExtendedInt.lt) (#1, n) (#2, #()))

section Client
variable {S : Sig}

/-- The client from `lt_spec`: every integer is below `+∞`. Its own steps, the call and the two
pairs, are paid by `3` more units of fuel for each obligation of the bill. -/
theorem ltClient_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (n : Int),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) }}
      hl(v(&ltClient) #n) @ i
    l{{ RET hl_val(#true); thCarriers i D }} := by
  obtain ⟨μ, hlt⟩ := lt_spec (S := S)
  refine ⟨3 + μ, fun i D n => ?_⟩
  lwp_start
  iintro ⟨HD, HF⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hflt⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold ltClient
  lwp_pures
  lwp_apply hlt i D (fin n) +∞ $$ [$HD $Hflt] with ⟨HT, HD⟩
  simp only [decide_ltRel, ltb]
  iapply HΦ
  iframe HT HD

end Client

end LantanaTest.HeapLang.Lib.ExtendedInt

end
