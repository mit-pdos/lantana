/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Model.World
public import Lantana.ProgramLogic.Obligations.Defs

/-! # Tests of the predicates of the interface of obligations

At the base of `LantanaTest/Model/World.lean`: the ranks found for the predicates, the derived
predicates and the invariant, with the notations; the halves of an assignment; persistent
predicates kept by the proof mode; and the unfolding for the rule files.
See `Lantana/ProgramLogic/Obligations/Defs.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Obligations.Defs

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana
open Ordinals (Ordinal)
open Fairness.FairnessAssumption (CounterMove)
open LantanaTest.Model.World (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-! ## Ranks -/

/-- The predicates of the forest and of the fairness witnesses have the least rank, found by
instance search, through the notations. -/
example (i : ThreadId) (k : OblId) (K D : OblIds) (ℓ : Layer) (μ : Measure) (q : Qp)
    (f : Nat) (e : Nat) (w : FairWitId) (a : Fuel) (mv : Nat → CounterMove) (Rf : FairWitIds) :
    HasRank (iprop(thKids i K ∗ oblKids k K ∗ thActive i ∗ thCarriers i D ∗ Th.done i ∗
      Obl.assigned k q ∗ Obl.discharged k ∗ Obl.fuel k ℓ μ ∗ Obl.fuels K μ ∗ Wit.layer k ℓ ∗
      Wit.layers K ∗ Wit.creds K ∗ Par.bill (.thread i) D ∗ Par.below (.obl k) ℓ ∗
      Par.le (.obl k) ℓ ∗ Fair.count f e ∗ Fair.granted f e ∗ Fair.wit w f e ∗ Fair.cred w a ∗
      Fair.witnesses Rf ∗ Fair.outcomes mv Rf ∗ Th.nodes 3 (fun _ => True)) :
      iProp Base GF) Rank.zero :=
  inferInstance

section Inv

variable {U : Type 3 → Type 3} [InvIn GF U] [NativeLabel U]

/-- Over bodies of the least rank, the invariant has the next rank. -/
example (N : NSet Name) (k : OblId) (P R : iProp Base GF) [HasRank P Rank.zero]
    [HasRank R Rank.zero] : HasRank (Obl.inv N k P R) (Rank.succ Rank.zero) :=
  inferInstance

/-- The variant of an invariant has the larger rank of its bodies, here an invariant. -/
example (N : NSet Name) (k k' : OblId) (P R : iProp Base GF) [HasRank P Rank.zero]
    [HasRank R Rank.zero] :
    HasRank (Obl.variant k (Obl.inv N k' P R) emp) (Rank.succ Rank.zero) :=
  inferInstance

/-- The invariant is persistent: the proof mode keeps it. -/
example (N : NSet Name) (k : OblId) (P R : iProp Base GF) [HasRank P Rank.zero]
    [HasRank R Rank.zero] :
    Obl.inv N k P R ⊢ Obl.inv N k P R ∗ Obl.inv N k P R := by
  iintro #H
  iframe H

/-- The invariant unfolds to the model's, for the rule files. -/
example (N : NSet Name) (k : OblId) (P R : iProp Base GF) [HasRank P Rank.zero]
    [HasRank R Rank.zero] :
    Obl.inv N k P R ⊢ Model.OPreds.oblInv N k P R := by
  rw [Obl.inv_unfold]

end Inv

/-! ## Fractions and persistence -/

/-- An assignment splits into halves. -/
example (k : OblId) :
    Obl.assigned k 1 ⊣⊢@{iProp Base GF}
      Obl.assigned k (Qp.half 1) ∗ Obl.assigned k (Qp.half 1) := by
  have e := (Obl.assigned_fractional (B := Base) (GF := GF) k).fractional (Qp.half 1) (Qp.half 1)
  rwa [Qp.half_add_half] at e

/-- The discharge, the layers and the witnesses are persistent. -/
example (k : OblId) (ℓ : Layer) (Rf : FairWitIds) :
    Obl.discharged k ∗ Wit.layer k ℓ ∗ Fair.witnesses Rf ⊢@{iProp Base GF}
      (Obl.discharged k ∗ Wit.layer k ℓ ∗ Fair.witnesses Rf) ∗ Obl.discharged k ∗
        Wit.layer k ℓ := by
  iintro ⟨#Hd, #Hl, #Hw⟩
  iframe Hd Hl Hw

/-! ## Unfolding -/

/-- A predicate unfolds to the model's, for the rule files. -/
example (p : Parent) (K : OblIds) :
    Par.kids p K ⊢@{iProp Base GF} Model.OPreds.parKids p K := by
  rw [Par.kids_unfold]

/-- The derived predicates unfold to the model's, for the rule files. -/
example (k : OblId) (ℓ : Layer) :
    Par.le (.obl k) ℓ ⊢@{iProp Base GF} Model.OPreds.parLe (.obl k) ℓ := by
  rw [Par.le_unfold]

/-- The variant is its two branches. -/
example (k : OblId) (P R : iProp Base GF) :
    Obl.variant k P R ⊢ (Obl.assigned k (Qp.half 1) ∗ P) ∨ (Obl.discharged k ∗ R) :=
  (Obl.variant_unfold k P R).1

end LantanaTest.ProgramLogic.Obligations.Defs
