/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Model.World
public import Lantana.ProgramLogic.Obligations.Predicates

/-! # Tests of the predicates of obligations and witnesses

At the base of `LantanaTest/Model/World.lean`: a fuel and a credit lowered, each with a unit split
off. See `Lantana/ProgramLogic/Obligations/Predicates.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Obligations.Predicates

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana
open Ordinals (Ordinal)
open LantanaTest.Model.World (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- A fuel of `μ₂` above `μ₁` lowers to `μ₁`, and its unit is spent. -/
example (k : OblId) (ℓ : Layer) (μ₁ μ₂ : Measure) (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    Obl.fuel k ℓ μ₂ ⊢@{iProp Base GF} |==> Obl.fuel k ℓ μ₁ := by
  iintro F
  imod Obl.fuel_lt k ℓ h $$ F with ⟨F, -⟩
  imodintro
  iexact F

/-- A credit of `1` gives a credit of `0` and a unit. -/
example (k : OblId) : Wit.cred k 1 ⊢@{iProp Base GF} |==> (Wit.cred k 0 ∗ Wit.cred k 1) := by
  iintro C
  iapply Wit.cred_lt k Ordinals.Ordinal.zero_lt_one $$ C

end LantanaTest.ProgramLogic.Obligations.Predicates
