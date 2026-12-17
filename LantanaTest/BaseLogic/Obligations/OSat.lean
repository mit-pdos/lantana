/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Trace.Cameras

/-! # Tests of the ghost state of obligations

At the closed world of `LantanaTest.Trace.Cameras`: the allocation of `osat`, the life of one
obligation, and fuel in the proof mode.
See `Lantana/BaseLogic/Obligations/OSat.lean`. -/

namespace LantanaTest.BaseLogic.Obligations.OSat

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model

/-- The closed world. -/
noncomputable abbrev TestGF : WorldSig := Trace.Cameras.modelSig Empty Empty Empty Empty

/-! ## Allocation -/

example : ⊢@{IProp TestGF} |==> ∃ _ : OSatGS TestGF, osat ∅ :=
  osat_alloc

example : ⊢@{IProp TestGF} |==> ∃ _ : OSatGS TestGF,
    osat (insert ∅ 0 (.assigned (1 : Ordinal.{1}) 0)) ∗ OSat.assigned 0 1 ∗
      OSat.fuel 0 (1 : Ordinal.{1}) := by
  imod osat_alloc with ⟨%G, Hs⟩
  imod @osat_alloc_obl_assigned _ _ _ G ∅ 0 (get?_empty 0) (1 : Ordinal.{1}) 0 $$ Hs
    with ⟨Hs, -, -, Ha, Hf, -⟩
  imodintro
  iexists G
  iframe

section
variable [OSatGS TestGF]

/-- The life of an obligation at a fresh id: allocation with fuel `1`, one step of progress
with the unit of fuel, and discharge. -/
example (Ω : Obligations) :
    osat Ω ⊢@{IProp TestGF} |==> ∃ Ω', osat Ω' ∗ OSat.discharged Ω.fresh := by
  iintro Hs
  imod osat_alloc_obl_assigned (NatMap.get?_fresh Ω) (1 : Ordinal.{1}) 0 $$ Hs
    with ⟨Hs, -, -, Ha, Hf, -⟩
  imod osat_progress_one (get?_insert_eq rfl) Ordinal.zero_lt_one $$ [$Hs $Hf]
    with ⟨%a', Hs, -⟩
  imod osat_discharge _ _ $$ [$Hs $Ha] with ⟨Hs, Hd, -⟩
  imodintro
  iexists _
  iframe

/-- The proof mode splits fuel along `+ₕ`. -/
example (k : OblId) (a b : Fuel) :
    OSat.fuel k (a +ₕ b) ⊢@{IProp TestGF} OSat.fuel k b ∗ OSat.fuel k a := by
  iintro ⟨Ha, Hb⟩
  iframe

/-- The cash of an obligation is at most its model fuel. -/
example (Ω : Obligations) (k : OblId) (a f : Fuel) (t : ThreadId)
    (hk : get? Ω k = some (.assigned f t)) :
    osat Ω ∗ OSat.fuel k a ⊢@{IProp TestGF} ⌜a ≤ f⌝ := by
  iintro H
  icases osat_fuel_le Ω k a $$ H with %h
  ipureintro
  exact h f t hk

end

end LantanaTest.BaseLogic.Obligations.OSat
