/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Model.World
public import Lantana.Model.Update

/-! # Tests of the model interpretation and of the model update

At the base of `LantanaTest/Model/World.lean`, under any bound and decoder: the model from the
initial resources of a run, its rank, the proof mode on the model update, and a model update run
against the model. See `Lantana/Model/Update.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Model.Update

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex Lantana Lantana.Model
open Ordinals (Ordinal)
open LantanaTest.Model.World (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  {crashed : ThreadId → Prop}

/-! ## The initial model -/

/-- The initial resources of a run give the model of no obligation and no thread at the history
`[(n, ∅)]`, and the user's half of the counts at zero. -/
example (n : Nat) : ∃ b : Base, ✓ b ∧ ((ownBase b : iProp Base GF) ⊢
    modelInterp [(n, ∅)] 0 ∅ ∅ ∅ n 0 crashed ∗ OFair.counts fun _ => some 0) :=
  ⟨ModelIn.toComponent.inj (modelInit Nat n), Component.valid_inj_iff.2 (modelInit_valid Nat n),
    modelInterp_init n crashed⟩

/-- The model interpretation has the least rank. -/
example (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Nat × FairWitness)) (n tc : Nat) :
    HasRank (modelInterp h m Ω W FW n tc crashed : iProp Base GF) Rank.zero :=
  inferInstance

/-! ## The proof mode -/

/-- `imod` on a masked update at the empty mask and on a model update, and `imodintro`, in a
model-update goal. -/
example (n : Nat) (P Q : iProp Base GF) :
    fupd β d ∅ ∅ P ∗ mupdBase β d n Q ⊢ mupdBase β d n iprop(Q ∗ P) := by
  iintro ⟨HP, HQ⟩
  imod HP with HP
  imod HQ with HQ
  imodintro
  iframe HQ HP

/-! ## Running the model update -/

/-- A model update that only reads the model, run against the model: the model comes back with a
longer history and no other change, and so does every lower bound of the witnesses. -/
example (n : Nat) (P : iProp Base GF) (h : List MEvent) (m : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Nat × FairWitness)) (tc : Nat)
    (hLb : OWitInvLb (fun _ a => a) Ω W) (hFLb : FairInvLb (fun _ => 0) FW) :
    P ∗ modelInterp h m Ω W FW n tc crashed ⊢@{iProp Base GF} fupd β d ∅ ∅ iprop(P ∗
      ∃ h' m' Ω' W' FW', ⌜Obligations.le Ω Ω'⌝ ∗
        modelInterp (h ++ h') (m + m') Ω' W' FW' n tc crashed) := by
  have hγ : OWitInvLbMonoFair (fun _ a => a) :=
    ⟨fun _ _ _ _ h => h, fun _ a => le_fairMeasureUb a⟩
  iintro ⟨HP, HM⟩
  ihave H := mupdBase_read (β := β) (d := d) n P $$ [HP]
  · iintro %h %m %Ω %W %FW %tc %crashed HM
    iframe HM HP
  imod mupdBase_run n (fun _ a => a) hγ (fun _ => 0) P $$ H %h %m %Ω %W %FW %tc %crashed
    %⟨hLb, hFLb⟩ HM with ⟨HP, %h', %m', %Ω', %W', %FW', %⟨hle, -, -⟩, HM⟩
  imodintro
  iframe HP
  iexists h', m', Ω', W', FW'
  iframe HM
  ipureintro
  exact hle

end LantanaTest.Model.Update
