/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Cameras

/-! Tests for the model behind the sealed obligation-forest interface, at the closed world of
`LantanaTest.Cameras` with assumptions indexed by `Empty`: the allocation of the model; a fork of
thread `0` through the interface (`step_fork`, run against the model with
`mphys_modelInterp_run`); and `Obl.new` through the interface, alone, followed by
`Obl.discharge_leaf` and `Th.carriers_erase_discharged`, and run against the model
(`mupd_modelInterp_run`); a step of a crashed thread through `mprog_step_crashed`. -/

namespace LantanaTest.OPreds

open Iris Iris.BI Iris.ProofMode Iris.Std Iris.MonoList LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model

/-- The closed world. -/
noncomputable abbrev TestGF : WorldSig := Cameras.modelSig Empty Empty Empty Empty

/-! Allocation of the model, at ghost names: its invariant state is the world's. -/

example (crashed : ThreadId → Prop) : ⊢@{IProp TestGF} |==> ∃ γ : ModelNames,
    letI := ModelGS.ofNames (GF := TestGF) (Idx := Empty) γ
    iprop(modelInterp [(0, ∅)] 0 ∅ ∅ ∅ 0 0 crashed ∗ OFair.counts fun _ => some 0) :=
  modelInterp_alloc_names 0 crashed

example (γ : ModelNames) :
    (ModelGS.ofNames (GF := TestGF) (Idx := Empty) γ).toInvGS = WorldSig.closed.invGS :=
  ModelGS.ofNames_toInvGS γ

/-- Allocate the model with no crashed thread and fork thread `0` (a physical round of the
interface, run against the model with the lower bound `γ i a := a` of the witnesses): thread `0`
runs, without children and with an empty bill, and the model is at one thread. -/
example (crashed : ThreadId → Prop) (hcr : ∀ j, ¬crashed j) :
    ⊢@{IProp TestGF} |==> ∃ γ : ModelNames,
    letI := ModelGS.ofNames (GF := TestGF) (Idx := Empty) γ
    iprop(|={∅}=> |={∅}=> (thActive 0 ∗ thKids 0 ∅ ∗ thCarriers 0 ∅) ∗
      ∃ h' a' Ω' W' FW', ⌜Obligations.le ∅ Ω' ∧ OWitInvLb (fun _ a => a) Ω' W' ∧
        FairInvLb (fun _ => 0) FW'⌝ ∗
        modelInterp ([(0, ∅)] ++ h') (0 + a') Ω' W' FW' 0 1 crashed) := by
  have hγ : OWitInvLbMonoFair (fun _ a => a) :=
    ⟨fun _ _ _ _ h => h, fun _ a => le_fairMeasureUb a⟩
  have hLb : OWitInvLb (fun _ a => a) (∅ : Obligations) (∅ : Witnesses) := MapForall2.empty
  imod modelInterp_alloc_names (GF := TestGF) (Idx := Empty) 0 crashed with ⟨%γ, HM, -⟩
  imodintro
  iexists γ
  letI := ModelGS.ofNames (GF := TestGF) (Idx := Empty) γ
  have hfork : ⊢@{IProp TestGF}
      Lantana.mphys 0 0 0 1 crashed crashed iprop(thActive 0 ∗ thKids 0 ∅ ∗ thCarriers 0 ∅) := by
    refine (?_ : ⊢ _).trans
      (step_fork 0 0 0 1 crashed _ (Nat.le_refl 0) (Nat.zero_le 1) fun j _ => hcr j)
    rw [show List.range' 0 (1 - 0) = [0] from rfl]
    iintro Hl
    imodintro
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
  imod mupd_modelInterp_run (fun _ a => a) ⟨fun _ _ _ _ h => h, fun _ a => le_fairMeasureUb a⟩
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
