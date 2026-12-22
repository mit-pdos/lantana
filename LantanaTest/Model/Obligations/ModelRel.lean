/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Obligations.ModelRel

/-! # Tests of the round relations

A fresh obligation discharges nothing; a round that keeps or steps each obligation is in the
order; and witnesses that keep the invariants exist after any round. See
`Lantana/Model/Obligations/ModelRel.lean`. -/

@[expose] public section

namespace LantanaTest.Model.Obligations.ModelRel

open Iris.Std LawfulPartialMap
open Lantana Lantana.Model

example (Ω : Obligations) (k : OblId) (hk : get? Ω k = none) :
    Ω.NoDischarge (insert Ω k (.assigned 1 0)) :=
  Obligations.noDischarge_insert_fresh _ hk

example (Ω₁ Ω₂ : Obligations) (h : Ω₁.StayOrStep Ω₂) : Ω₁.le Ω₂ := h.le

/-- Here with the scheduler bound `γ i a := a` and `η := fairMeasureUb`. -/
example (Ω₁ Ω₂ : Obligations) (W₁ : Witnesses) (h : Ω₁.StayOrStep Ω₂) (hI : OWitInvFair Ω₁ W₁)
    (hLb : OWitInvLb (fun _ a => a) Ω₁ W₁) :
    ∃ W₂, W₁.StayOrStep W₂ ∧ OWitInvFair Ω₂ W₂ ∧ OWitInvLb (fun _ a => a) Ω₂ W₂ :=
  owitInv_exists_witnesses ⟨fun _ _ _ _ h => h, fun _ a => le_fairMeasureUb a⟩ h hI hLb

end LantanaTest.Model.Obligations.ModelRel

end
