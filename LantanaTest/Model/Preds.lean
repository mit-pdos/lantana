/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Model.World
public import Lantana.Model.Preds

/-! # Tests of the predicates of obligations and witnesses

At the base of `LantanaTest/Model/World.lean`: the whole assignment of an obligation as the user's
half and the two shares, fuel split and lowered, one round of the induction package of a witness
and of a fairness witness, and the ranks. See `Lantana/Model/Preds.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Model.Preds

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal Lantana Lantana.Model
open scoped Lantana.Measure
open LantanaTest.Model.World (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The whole assignment of a new obligation is the user's half and the two children shares; a
share is never beside the discharged state. -/
example (k : OblId) :
    OSat.elem k ∗ OSat.assigned k 1 ∗ OPreds.oblDischarged k ⊢@{iProp Base GF} False := by
  iintro ⟨He, Ha, Hd⟩
  icases (OPreds.oblAssigned_shares k).1 $$ [$He $Ha] with ⟨-, Hs, -⟩
  iapply OPreds.oblShare_discharged_false k $$ [$Hs $Hd]

/-- Fuel splits, and a unit of fuel at a higher layer becomes any fuel at a lower one. -/
example (k : OblId) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ < ℓ₂) (μ : Measure) :
    OPreds.oblFuel k ℓ₂ (1 + 1) ⊢@{iProp Base GF}
      |==> (OPreds.oblFuel k ℓ₂ 1 ∗ OPreds.oblFuel k ℓ₁ μ) := by
  iintro H
  icases (OPreds.oblFuel_add k ℓ₂ 1 1).1 $$ H with ⟨H₁, H₂⟩
  imod OPreds.oblFuel_extend k h μ $$ H₂ with H₂
  imodintro
  iframe H₁ H₂

/-- One round of the induction package of a witness: deposit a fuel at a higher layer, spend a
credit, get the fuel back. -/
example (k g : OblId) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ < ℓ₂) (μ : Measure) :
    OPreds.witLayer k ℓ₁ ∗ OPreds.oblFuel g ℓ₂ (μ * ▽) ∗ OPreds.witCred k 1 ⊢@{iProp Base GF}
      |==> ∃ α, OPreds.witFuels k ℓ₁ α (insert ∅ g (ℓ₂, μ)) ∗ OPreds.oblFuel g ℓ₂ μ := by
  iintro ⟨Hw, Hf, Hc⟩
  icases OPreds.witFuels_init k ℓ₁ $$ Hw with ⟨%α, HF⟩
  imod OPreds.witFuels_add k α ∅ g μ h $$ HF Hf with HF
  imod OPreds.witFuels_decr k ℓ₁ α _ $$ HF Hc with ⟨%α₀, -, HF, HC⟩
  icases (BigSepM.bigSepM_insert (get?_empty g)).1 $$ HC with ⟨HC, -⟩
  imodintro
  iexists α₀
  iframe HF
  iexact HC

/-- One round of the induction package of a fairness witness: deposit a fuel at any layer, spend
a credit, get the fuel back. -/
example (k : FairWitId) (f : Nat) (e : Nat) (g : OblId) (ℓ : Layer) (μ : Measure) :
    OFair.wit k f e ∗ OPreds.oblFuel g ℓ (μ * ▽) ∗ OFair.cred k 1 ⊢@{iProp Base GF}
      |==> ∃ α, OFair.fuels k α (insert ∅ g (ℓ, μ)) ∗ OPreds.oblFuel g ℓ μ := by
  iintro ⟨Hw, Hf, Hc⟩
  icases OFair.fuels_init k f e $$ Hw with ⟨%α, HF⟩
  imod OFair.fuels_add k α ∅ g ℓ μ $$ HF Hf with HF
  imod OFair.fuels_decr k α _ $$ HF Hc with ⟨%α₀, -, HF, HC⟩
  icases (BigSepM.bigSepM_insert (get?_empty g)).1 $$ HC with ⟨HC, -⟩
  imodintro
  iexists α₀
  iframe HF
  iexact HC

/-- The predicates have the least rank. -/
example (k : OblId) (q : Qp) (ℓ : Layer) (μ : Measure) (α : Fuel) (p : Parent)
    (F : OblMap (Layer × Measure)) :
    HasRank (iprop(OPreds.oblAssigned k q ∗ OPreds.oblFuel k ℓ μ ∗ OPreds.oblShare k ∗
      OPreds.witLayer k ℓ ∗ OPreds.witFuels k ℓ α F ∗ OPreds.parLe p ℓ ∗ OPreds.parBelow p ℓ ∗
      OFair.fuels k α F) : iProp Base GF) Rank.zero :=
  inferInstance

/-- The content of an invariant over an obligation has the larger rank of its bodies. -/
example (k : OblId) (P R : iProp Base GF) [HasRank P Rank.zero] [HasRank R 2] :
    HasRank (OPreds.oblVariant k P R) 2 :=
  inferInstance

end LantanaTest.Model.Preds
