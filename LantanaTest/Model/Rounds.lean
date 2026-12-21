/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Model.World
public import Lantana.Model.Rounds
public import Lantana.Model.Fits

/-! # Tests of the rounds of the forest

At the base of `LantanaTest/Model/World.lean`, under any bound and decoder: a fork of thread `0`
from the initial model, run against the model; a new obligation below thread `0`, alone, then
discharged and erased from the bill, and run against the model; a step of a crashed thread.
Then fitting at the closed base: a model update fits under a bound at a decoder that fits below
it. See `Lantana/Model/Rounds.lean` and `Lantana/Model/Fits.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Model.Rounds

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex Lantana Lantana.Model
open Lantana.Model.OPreds
open Ordinals (Ordinal)
open LantanaTest.Model.World (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}

/-! ## A fork -/

/-- From the initial model with no crashed thread, fork thread `0` and run the round against the
model with the lower bound `γ i a := a` of the witnesses: thread `0` runs with no children and an
empty bill. -/
example (crashed : ThreadId → Prop) (hcr : ∀ j, ¬crashed j) :
    modelInterp [(0, ∅)] 0 ∅ ∅ ∅ 0 0 crashed ⊢@{iProp Base GF} fupd β d ∅ ∅ iprop(
      (thActive 0 ∗ parKids (.thread 0) ∅ ∗ OForest.bill 0 ∅) ∗
      ∃ h' m' Ω' W' FW', ⌜Obligations.le ∅ Ω' ∧ OWitInvLb (fun _ a => a) Ω' W' ∧
        FairInvLb (fun _ => 0) FW'⌝ ∗
        modelInterp ([(0, ∅)] ++ h') (0 + m') Ω' W' FW' 0 1 crashed) := by
  have hγ : OWitInvLbMonoFair (fun _ a => a) :=
    ⟨fun _ _ _ _ h => h, fun _ a => le_fairMeasureUb a⟩
  have hLb : OWitInvLb (fun _ a => a) (∅ : Obligations) (∅ : Witnesses) := MapForall2.empty
  have hfork : ⊢@{iProp Base GF} mphys β d 0 0 0 1 crashed crashed
      iprop(thActive 0 ∗ parKids (.thread 0) ∅ ∗ OForest.bill 0 ∅) := by
    refine (?_ : ⊢ _).trans
      (mphys_step_fork 0 0 0 1 crashed _ (Nat.le_refl 0) (Nat.zero_le 1) fun j _ => hcr j)
    rw [show List.range' 0 (1 - 0) = [0] from rfl]
    iintro Hl
    imodintro
    iapply mupdBase_intro
    icases BigSepL.bigSepL_cons.mp $$ Hl with ⟨Hk, -⟩
    iexact Hk
  iintro HM
  ihave Hrun := hfork.trans (mphys_run 0 0 0 1 crashed crashed (fun _ a => a) hγ (fun _ => 0)
    iprop(thActive 0 ∗ parKids (.thread 0) ∅ ∗ OForest.bill 0 ∅)) $$ []
  · iempintro
  iapply Hrun $$ %([(0, ∅)] : List MEvent) %0 %(∅ : Obligations) %(∅ : Witnesses)
    %(∅ : FairWitMap (Nat × FairWitness)) %⟨hLb, fairInvLb_empty _⟩ HM

/-! ## Obligations -/

/-- A new obligation below thread `0`, in its bill. -/
example (n : Nat) (ℓ : Layer) :
    parKids (.thread 0) ∅ ∗ OForest.bill 0 ∅ ⊢@{iProp Base GF} mupdBase β d n iprop(
      ∃ k : OblId, parKids (.thread 0) ((∅ : OblIds).insert k) ∗
        OForest.bill 0 ((∅ : OblIds).insert k) ∗ parKids (.obl k) ∅ ∗ oblAssigned k 1 ∗
        oblFuel k ℓ 1 ∗ witLayer k ℓ) := by
  iintro ⟨Hk, HB⟩
  ihave H := obl_new_mupdBase (β := β) (d := d) n (.thread 0) ∅ ∅ ℓ 1 $$ [] Hk HB
  · ipureintro; trivial
  iapply mupdBase_mono _ $$ H
  iintro ⟨%k, -, Hk, HB, Hkk, Ha, Hf, Hw⟩
  iexists k
  iframe Hk HB Hkk Ha Hf Hw

/-- A new obligation below thread `0`, discharged at once and erased from its bill. -/
example (n : Nat) (ℓ : Layer) :
    parKids (.thread 0) ∅ ∗ OForest.bill 0 ∅ ⊢@{iProp Base GF} mupdBase β d n iprop(
      ∃ k : OblId, parKids (.thread 0) (((∅ : OblIds).insert k).erase k) ∗
        OForest.bill 0 (((∅ : OblIds).insert k).erase k) ∗ oblDischarged k ∗ witLayer k ℓ) := by
  iintro ⟨Hk, HB⟩
  ihave H := obl_new_mupdBase (β := β) (d := d) n (.thread 0) ∅ ∅ ℓ 1 $$ [] Hk HB
  · ipureintro; trivial
  imod H with ⟨%k, -, Hk, HB, Hkk, Ha, -, #Hw⟩
  imod obl_discharge_mupdBase n (.thread 0) _ k Std.ExtTreeSet.mem_insert_self $$ Hk Hkk Ha
    with ⟨Hk, #Hd⟩
  imod bill_erase_discharged_mupdBase n 0 _ k $$ HB Hd with HB
  imodintro
  iexists k
  iframe Hk HB
  isplitl []
  · iexact Hd
  · iexact Hw

/-- A new obligation below thread `0`, run against the model at any view with the lower bound
`γ i a := a` of the witnesses. -/
example (n : Nat) (ℓ : Layer) (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Nat × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop)
    (hLb : OWitInvLb (fun _ a => a) Ω W) (hFLb : FairInvLb (fun _ => 0) FW) :
    parKids (.thread 0) ∅ ∗ OForest.bill 0 ∅ ∗ modelInterp h m Ω W FW n tc crashed
      ⊢@{iProp Base GF} fupd β d ∅ ∅ iprop(∃ k : OblId, oblAssigned k 1) := by
  iintro ⟨Hk, HB, HM⟩
  ihave H := obl_new_mupdBase (β := β) (d := d) n (.thread 0) ∅ ∅ ℓ 1 $$ [] Hk HB
  · ipureintro; trivial
  imod mupdBase_run n (fun _ a => a) ⟨fun _ _ _ _ h => h, fun _ a => le_fairMeasureUb a⟩
    (fun _ => 0) _ $$ H %h %m %Ω %W %FW %tc %crashed %⟨hLb, hFLb⟩ HM
    with ⟨⟨%k, -, -, -, -, Ha, -⟩, -⟩
  imodintro
  iexists k
  iexact Ha

/-! ## A crashed thread -/

/-- A crashed thread steps without fuel, and its bill comes back empty. -/
example (n tc : Nat) (crashed : ThreadId → Prop) {i : ThreadId} (hcr : crashed i) (D : OblIds) :
    OForest.bill i D ⊢@{iProp Base GF}
      mprog β d n tc crashed (fun (_ : Nat) => .stay) i (OForest.bill i ∅) := by
  iintro HB
  ihave Hc := OFair.counts_none (B := Base) (GF := GF) (Idx := Nat)
  iapply mprog_step_crashed n tc crashed (fun _ => .stay) hcr D ∅ ∅ (fun _ => none) _
    (fun _ h => nomatch h) $$ HB [] Hc []
  · iapply BigSepS.bigSepS_empty.2
    iempintro
  · iapply BigSepS.bigSepS_empty.2
    iempintro
  · iintro HB - - -
    imodintro
    iexact HB

/-! ## Fitting at the closed base -/

/-- At a decoder that fits below `b`, the model update under `.rank b` of a body that fits at `b`
fits at `b`, for `b` above zero. -/
example {b : Ordinal.{2}} [DecBelow d b] (hb : Rank.zero < b) (n : Nat) (P : iProp Base GF)
    (hP : Fits b P) : Fits b (mupdBase (.rank b) d n P) :=
  fits_mupdBase hb hP

/-- At a stratified decoder, the model update under `.rank 1` of the obligation state fits at
`1`, with no hypothesis left. -/
example {D : (r : Ordinal.{2}) → LabelAt Base GF U r → iProp Base GF} [Stratified D] (n : Nat)
    (Ω : Obligations) :
    Fits (Rank.succ Rank.zero)
      (mupdBase (.rank (Rank.succ Rank.zero)) (dec D) n (osat Ω : iProp Base GF)) :=
  fits_mupdBase (Rank.lt_succ _) (HasRank.fits_of_le (Rank.zero_le _))

/-- The model update of a body of rank zero, under `.rank 1`, has the rank `1`. -/
example [DecBelow d (Rank.succ Rank.zero)] (n : Nat) (Ω : Obligations) :
    HasRank (mupdBase (.rank (Rank.succ Rank.zero)) d n (osat Ω : iProp Base GF))
      (Rank.succ Rank.zero) :=
  inferInstance

end LantanaTest.Model.Rounds
