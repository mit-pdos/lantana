/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the model behind the sealed obligation-forest interface: a closed world `TestGF`
with all the ghost state of the model — world satisfaction and transfinite later credits (slots
0 to 3, as in `LantanaTest.FUpd`), obligations (slots 4 to 7, as in `LantanaTest.OSat`), the
forest (slots 8, 9 and 13, as in `LantanaTest.OForest`), witnesses (slots 10 and 11, as in
`LantanaTest.OWit`), the model history (slot 12, a `MonoList` of events in `Type 2`), the records
of the fairness witnesses (slot 14) and the counts of their assumptions (slot 15), indexed by
`Empty` — with its `ModelGpreS` instance (the universe check); the allocation of the model; a
fork of thread `0` through the interface (`step_fork`, run against the model with
`mphys_modelInterp_run`); and `Obl.new` through the interface, alone, followed by
`Obl.discharge_leaf` and `Th.carriers_erase_discharged`, and run against the model
(`mupd_modelInterp_steps`); a step of a crashed thread through `mprog_step_crashed`. -/

namespace LantanaTest.OPreds

open Iris Iris.BI Iris.ProofMode Iris.Std Iris.MonoList LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model

noncomputable def TestGF : BundledGFunctors.{0} := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨ULiftOF (constOF CoPsetDisjL)⟩
  | 2 => ⟨ULiftOF (constOF (DisjointLeibnizSet PosSet))⟩
  | 3 => ⟨ULiftOF.{4} (CreditF Ordinal.{1})⟩
  | 4 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO Bool)) OblMap))⟩
  | 5 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO OblNames)) OblMap))⟩
  | 6 => ⟨ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel)))⟩
  | 7 => ⟨ULiftOF.{4} (constOFP (Bank Fuel))⟩
  | 8 => ⟨ULiftOF (constOF (HeapView Parent (Agree (DiscreteO OblIds)) ParentMap))⟩
  | 9 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO ThreadStatus)) ThreadMap))⟩
  | 10 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO GName)) OblMap))⟩
  | 11 => ⟨ULiftOF.{4} (constOFP (BCred Fuel))⟩
  | 12 => ⟨ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent)))⟩
  | 13 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO OblIds)) ThreadMap))⟩
  | 14 => ⟨ULiftOF (constOF (HeapView FairWitId (Agree (DiscreteO (Empty × Nat)))
      FairWitMap))⟩
  | 15 => ⟨ULiftOF (constOF (Empty → MonoNat))⟩
  | _ => ⟨constOFU Unit⟩

noncomputable instance : WsatGpreS TestGF where
  inv := ElemG.ofEq 0 (by unfold TestGF; rfl)
  enabled := ElemG.ofEqLift 1 (by unfold TestGF; rfl)
  disabled := ElemG.ofEqLift 2 (by unfold TestGF; rfl)

noncomputable instance : TlcGpreS TestGF where
  elem := (ElemG.ofEq 3 (by unfold TestGF; rfl)).ofLift

noncomputable instance : InvGpreS TestGF where
  toWsatGpreS := inferInstance
  toTlcGpreS := inferInstance

noncomputable instance : OSatGpreS TestGF where
  stateG := ⟨ElemG.ofEqLift 4 (by unfold TestGF; rfl)⟩
  namesG := ⟨ElemG.ofEqLift 5 (by unfold TestGF; rfl)⟩
  boundG := (ElemG.ofEq 6 (by unfold TestGF; rfl) :
    ElemG TestGF (ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel))))).ofLift
  bankG := (ElemG.ofEq 7 (by unfold TestGF; rfl) :
    ElemG TestGF (ULiftOF.{4} (constOFP (Bank Fuel)))).ofLift

noncomputable instance : OForestGpreS TestGF where
  kidsG := ⟨ElemG.ofEqLift 8 (by unfold TestGF; rfl)⟩
  statusG := ⟨ElemG.ofEqLift 9 (by unfold TestGF; rfl)⟩
  billG := ⟨ElemG.ofEqLift 13 (by unfold TestGF; rfl)⟩

noncomputable instance : OWitGpreS TestGF where
  namesG := ⟨ElemG.ofEqLift 10 (by unfold TestGF; rfl)⟩
  credG := (ElemG.ofEq 11 (by unfold TestGF; rfl) :
    ElemG TestGF (ULiftOF.{4} (constOFP (BCred Fuel)))).ofLift

noncomputable instance : MHistGpreS TestGF where
  elem := (ElemG.ofEq 12 (by unfold TestGF; rfl) :
    ElemG TestGF (ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent))))).ofLift

noncomputable instance : OFairGpreS Empty TestGF where
  witG := inferInstance
  recordG := ⟨ElemG.ofEqLift 14 (by unfold TestGF; rfl)⟩
  countsG := ElemG.ofEqLift 15 (by unfold TestGF; rfl)

noncomputable instance : ModelGpreS Empty TestGF := {}

/-! Allocation of the model. -/

example (crashed : ThreadId → Prop) : ⊢@{IProp TestGF} |==> ∃ _ : ModelGS Empty TestGF,
    (∃ x : Ordinal.{1}, ●£ₒ x) ∗ wsat ∗ ownE ⊤ ∗ modelInterp [(0, ∅)] 0 ∅ ∅ ∅ 0 0 crashed ∗
      OFair.counts fun _ => some 0 :=
  modelInterp_alloc 0 crashed

/-- Allocate the model with no crashed thread and fork thread `0` (a physical round of the
interface, run against the model with the lower bound `γ i a := a` of the witnesses): under the
step's later credits, thread `0` runs, without children and with an empty bill, and the model is
at one thread. -/
example (crashed : ThreadId → Prop) (hcr : ∀ j, ¬crashed j) :
    ⊢@{IProp TestGF} |==> ∃ _ : ModelGS Empty TestGF,
    |={∅}=> alc iprop(|={∅}=> (thActive 0 ∗ thKids 0 ∅ ∗ thCarriers 0 ∅) ∗
      ∃ h' a' Ω' W' FW', ⌜Obligations.le ∅ Ω' ∧ OWitInvLb (fun _ a => a) Ω' W' ∧
        FairInvLb (fun _ => 0) FW'⌝ ∗
        modelInterp ([(0, ∅)] ++ h') (0 + a') Ω' W' FW' 0 1 crashed) := by
  have hγ : OWitInvLbMonoFair (fun _ a => a) :=
    ⟨fun _ _ _ _ h => h, fun _ a => le_fairMeasureUb a⟩
  have hLb : OWitInvLb (fun _ a => a) (∅ : Obligations) (∅ : Witnesses) := mapForall2_empty
  imod modelInterp_alloc (GF := TestGF) 0 crashed with ⟨%G, -, -, -, HM, -⟩
  imodintro
  iexists G
  have hfork : ⊢@{IProp TestGF}
      Lantana.mphys 0 0 0 1 crashed crashed iprop(thActive 0 ∗ thKids 0 ∅ ∗ thCarriers 0 ∅) := by
    refine (?_ : ⊢ _).trans
      (step_fork 0 0 0 1 crashed _ (Nat.le_refl 0) (Nat.zero_le 1) fun j _ => hcr j)
    rw [show List.range' 0 (1 - 0) = [0] from rfl]
    iintro Hl
    imodintro
    iapply alc_intro
    iapply mupdBase_intro
    icases BigSepL.bigSepL_cons.mp $$ Hl with ⟨Hk, -⟩
    iexact Hk
  ihave Hrun := hfork.trans (mphys_modelInterp_run 0 0 0 1 crashed crashed (fun _ a => a) hγ
    (fun _ => 0) iprop(thActive 0 ∗ thKids 0 ∅ ∗ thCarriers 0 ∅))
  imod Hrun $$ [] %([(0, ∅)] : List MEvent) %0 %(∅ : Obligations) %(∅ : Witnesses)
    %(∅ : FairWitMap (Empty × FairWitness)) %⟨hLb, fairInvLb_empty _⟩ HM with H
  · iempintro
  imodintro
  iexact H

section Interface

variable {Expr State Event : Type} {Idx : Type} [ModelGS Idx TestGF]
  [TemporalGS Expr State Event TestGF] [StateInterp Expr State Event TestGF]
  [TemporalInterp Expr State Event TestGF]

/-- `Obl.new` through the interface: a new obligation below thread `0`, in its bill. -/
example (E : CoPset) (ℓ : Layer) :
    thKids 0 ∅ ∗ thCarriers 0 ∅ ⊢@{IProp TestGF} |={E}=>m ∃ k : OblId,
      thKids 0 ((∅ : OblIds).insert k) ∗ thCarriers 0 ((∅ : OblIds).insert k) ∗
      oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ 1 ∗ Wit.layer k ℓ := by
  iintro ⟨Hk, HB⟩
  ihave #Hb := Par.le_thread (GF := TestGF) 0 ℓ
  imod Obl.new (Expr := Expr) (State := State) E (.thread 0) ∅ ∅ ℓ 1 $$ Hb Hk HB
    with ⟨%k, -, Hk, HB, Hkk, Ha, Hf, #Hw⟩
  imodintro
  iexists k
  iframe Hk HB Hkk Ha Hf
  iexact Hw

/-- A new obligation below thread `0`, discharged at once and erased from its bill (`Obl.new`,
`Obl.discharge_leaf`, `Th.carriers_erase_discharged`). -/
example (E : CoPset) (ℓ : Layer) :
    thKids 0 ∅ ∗ thCarriers 0 ∅ ⊢@{IProp TestGF} |={E}=>m ∃ k : OblId,
      thKids 0 (((∅ : OblIds).insert k).erase k) ∗ thCarriers 0 (((∅ : OblIds).insert k).erase k) ∗
      Obl.discharged k ∗ Wit.layer k ℓ := by
  iintro ⟨Hk, HB⟩
  ihave #Hb := Par.le_thread (GF := TestGF) 0 ℓ
  imod Obl.new (Expr := Expr) (State := State) E (.thread 0) ∅ ∅ ℓ 1 $$ Hb Hk HB
    with ⟨%k, -, Hk, HB, Hkk, Ha, -, #Hw⟩
  imod Obl.discharge_leaf (Expr := Expr) (State := State) E (.thread 0) _ k
    Std.ExtTreeSet.mem_insert_self $$ Hk Hkk Ha with ⟨Hk, #Hd⟩
  imod Th.carriers_erase_discharged (Expr := Expr) (State := State) E 0 _ k $$ HB Hd with HB
  imodintro
  iexists k
  iframe Hk HB
  isplitl []
  · iexact Hd
  · iexact Hw

/-- Running `Obl.new` against the model at any view, with the lower bound
`γ i a := a` of the witnesses. -/
example (E : CoPset) (ℓ : Layer) (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop)
    (hLb : OWitInvLb (fun _ a => a) Ω W) :
    thKids 0 ∅ ∗ thCarriers 0 ∅ ∗ historyTInterp h n σ tp ∗ modelInterp g v Ω W FW n tc crashed
      ⊢@{IProp TestGF} |={E}=> ∃ k : OblId, Obl.assigned k 1 ∗ historyTInterp h n σ tp := by
  iintro ⟨Hk, HB, HT, HM⟩
  ihave #Hb := Par.le_thread (GF := TestGF) 0 ℓ
  ihave H := Obl.new (Expr := Expr) (State := State) E (.thread 0) ∅ ∅ ℓ 1 $$ Hb Hk HB
  imod mupd_modelInterp_steps (fun _ a => a) ⟨fun _ _ _ _ h => h, fun _ a => le_fairMeasureUb a⟩
    (fun _ => 0) E E h n σ tp g v Ω W FW tc crashed _ hLb (fun _ _ _ _ => Nat.zero_le _)
    $$ H HT HM
    with ⟨⟨%k, -, -, -, -, Ha, -⟩, HT, -⟩
  imodintro
  iexists k
  iframe Ha HT

/-- A step of a crashed thread `i` through the interface (`mprog_step_crashed`): it pays no fuel
and its bill comes back empty. -/
example (n tc : Nat) (crashed : ThreadId → Prop) {i : ThreadId} (hcr : crashed i) (B : OblIds) :
    thCarriers i B ⊢@{IProp TestGF}
      Lantana.mprog n tc crashed (fun (_ : Idx) => .stay) i (thCarriers i ∅) := by
  iintro HB
  iapply mprog_step_crashed n tc crashed (fun _ => .stay) hcr _ fun _ h => nomatch h
  imodintro
  iexists B
  iframe HB
  iexists ∅
  isplitr
  · iapply Wit.layers_empty
  iintro ⟨HB, -⟩
  imodintro
  iexact HB

end Interface

end LantanaTest.OPreds
