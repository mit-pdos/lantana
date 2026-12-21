/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Model.World

/-! # Tests of the ghost state of obligations

At the base of `LantanaTest/Model/World.lean`: `osat` from the initial authorities, the life of
one obligation, and fuel in the proof mode. See `Lantana/Model/Ghost/OSat.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Model.Ghost.OSat

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal Lantana Lantana.Model
open LantanaTest.Model.World (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-! ## The initial state -/

example : OSat.stateAuth ∅ ∗ OSat.namesAuth ∅ ⊢@{iProp Base GF} osat ∅ :=
  osat_init

example : OSat.stateAuth ∅ ∗ OSat.namesAuth ∅ ⊢@{iProp Base GF}
    |==> (osat (insert ∅ 0 (.assigned (1 : Ordinal.{1}) 0)) ∗ OSat.assigned 0 1 ∗
      OSat.fuel 0 (1 : Ordinal.{1})) := by
  iintro H
  ihave Hs := osat_init $$ H
  imod osat_alloc_obl_assigned (get?_empty 0) (1 : Ordinal.{1}) 0 $$ Hs
    with ⟨Hs, -, -, Ha, Hf, -⟩
  imodintro
  iframe

/-! ## One obligation -/

/-- The life of an obligation at a fresh id: allocation with fuel `1`, one step of progress
with the unit of fuel, and discharge. -/
example (Ω : Obligations) :
    osat Ω ⊢@{iProp Base GF} |==> ∃ Ω', osat Ω' ∗ OSat.discharged Ω.fresh := by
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
    OSat.fuel k (a +ₕ b) ⊢@{iProp Base GF} OSat.fuel k b ∗ OSat.fuel k a := by
  iintro ⟨Ha, Hb⟩
  iframe

/-- The cash of an obligation is at most its model fuel. -/
example (Ω : Obligations) (k : OblId) (a f : Fuel) (t : ThreadId)
    (hk : get? Ω k = some (.assigned f t)) :
    osat Ω ∗ OSat.fuel k a ⊢@{iProp Base GF} ⌜a ≤ f⌝ := by
  iintro H
  icases osat_fuel_le Ω k a $$ H with %h
  ipureintro
  exact h f t hk

/-- The invariant of the obligations has the least rank: an invariant of any rank stores it. -/
example (Ω : Obligations) : HasRank (osat Ω : iProp Base GF) Rank.zero := inferInstance

end LantanaTest.Model.Ghost.OSat
