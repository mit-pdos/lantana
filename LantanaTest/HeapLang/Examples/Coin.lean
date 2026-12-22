/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Coin

/-! # Tests of the thread that waits for a fair coin

The program `waitZero`, a client of `waitZero_spec` at a variable signature, applied by
`lwp_apply` with the hypotheses on the fair choice passed on, and the closed theorem of
`Lantana.HeapLang.Examples.Coin`, which depends on the standard axioms only. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Examples.Coin
open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Examples.Coin
open scoped Lantana.Sig

/-- `waitZero` flips until `0`. -/
example : waitZero = hl_val(rec wait _ := if chooseNat() = #0 then #() else wait #()) := rfl

/-- A client that waits for `0` twice. -/
def waitTwice : Val := hl_val(λ _, v(&waitZero) #(); v(&waitZero) #())

section Client
variable {S : Sig}

/-- The client from `waitZero_spec`, by the thread `i` whose only fair choice `f` is granted at
`0`: the count of `f` goes up by two. -/
theorem waitTwice_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (f : S.Idx) (e : Nat),
    (FairChoices.choice f).thread = i →
    (∀ f', (FairChoices.choice f').thread = i → f' = f) →
    (∀ n, (FairChoices.choice f).granted n ↔ n = 0) →
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Fair.count f e }}
      hl(v(&waitTwice) #()) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Fair.count f (e + 2) }} := by
  obtain ⟨μ, hw⟩ := waitZero_spec (S := S)
  refine ⟨3 + μ + μ, fun i D f e hi hf hg => ?_⟩
  lwp_start
  iintro ⟨HD, HF, Hc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hw₂⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hw₁⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold waitTwice
  lwp_pures
  lwp_apply hw i D f e hi hf hg $$ [$HD $Hw₁ $Hc] with ⟨HT, HD, Hc⟩
  lwp_pures
  lwp_apply hw i D f (e + 1) hi hf hg $$ [$HD $Hw₂ $Hc] with ⟨HT, HD, Hc⟩
  iapply HΦ
  iframe HT HD Hc

end Client

/--
info: 'Lantana.HeapLang.Examples.Coin.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

end LantanaTest.HeapLang.Examples.Coin

end
