/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.BI.Lib.Fixpoint
public import Lantana.BaseLogic.FUpd
public import Lantana.BaseLogic.Model.ModelHistory
public import Lantana.BaseLogic.Model.OSat
public import Lantana.BaseLogic.Model.OWit
public import Lantana.BaseLogic.Model.OForest
public import Lantana.BaseLogic.Model.OFair

/-! # The model interpretation and the model update

The ghost state `ModelGS Idx` of the model, with fairness assumptions indexed by `Idx`, its
interpretation `modelInterp h i Ω W FW n tc crashed`, the model update `mupd n P`, a least fixpoint
of rounds that may add fairness witnesses, with its elimination `modelInterp_mupd_steps`, and the
two rounds of a physical step: `mprog`, which moves the fairness witnesses, with its run
`mprog_run`, and `mphys` with its last stage `mcrash` and its run `mphys_run`.
See `docs/model.md`, §5. Rocq: `mupd.v` and `model_physical_updates.v` in `lantana/base_logic/`.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Lantana.Model
open Fairness.FairnessAssumption (CounterMove)

/-- The ghost state of the model that a world provides, with fairness assumptions indexed by
`Idx`. -/
@[lantana_alias mupdGpreS]
class ModelGpreS (Idx : outParam Type) (GF : BundledGFunctors) where
  [invG : InvGpreS GF]
  [osatG : OSatGpreS GF]
  [owitG : OWitGpreS GF]
  [oforestG : OForestGpreS GF]
  [mhistG : MHistGpreS GF]
  [ofairG : OFairGpreS Idx GF]

attribute [reducible, instance] ModelGpreS.invG ModelGpreS.osatG ModelGpreS.owitG
  ModelGpreS.oforestG ModelGpreS.mhistG ModelGpreS.ofairG

/-- The ghost state of the model: invariants and credits, obligations, witnesses, the forest,
the model history and the fairness witnesses of assumptions indexed by `Idx`. -/
@[lantana_alias mupdGS]
class ModelGS (Idx : outParam Type) (GF : BundledGFunctors) where
  [toInvGS : InvGS GF]
  [toOSatGS : OSatGS GF]
  [toOWitGS : OWitGS GF]
  [toOForestGS : OForestGS GF]
  [toMHistGS : MHistGS GF]
  [toOFairGS : OFairGS Idx GF]

attribute [reducible, instance] ModelGS.toInvGS ModelGS.toOSatGS ModelGS.toOWitGS
  ModelGS.toOForestGS ModelGS.toMHistGS ModelGS.toOFairGS

namespace Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap

section ModelInterp

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

/-- The model interpretation: the history of `i + 1` events ending at `(n, Ω)`, the obligations
`Ω`, the forest at the view `tc`, `crashed`, the witnesses `W` with their invariant, and the
fairness witnesses `FW`. -/
@[lantana_alias model_interp]
def modelInterp (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitnessMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) : IProp GF :=
  iprop(modelHistoryInterp h i n Ω ∗ osat Ω ∗ oforest Ω tc crashed ∗ owit W ∗ ofair FW ∗
    ⌜OWitInvFair Ω W⌝)

instance modelInterp_timeless (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitnessMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    Timeless (modelInterp (GF := GF) h i Ω W FW n tc crashed) := by
  unfold modelInterp; infer_instance

@[lantana_alias model_interp_owit_inv]
theorem modelInterp_owitInv (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitnessMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp (GF := GF) h i Ω W FW n tc crashed ⊢ ⌜OWitInvFair Ω W⌝ := by
  unfold modelInterp
  iintro ⟨-, -, -, -, -, %h⟩
  ipureintro
  exact h

theorem modelInterp_owitInv' (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitnessMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp (GF := GF) h i Ω W FW n tc crashed ⊢
      modelInterp h i Ω W FW n tc crashed ∗ ⌜OWitInvFair Ω W⌝ := by
  unfold modelInterp
  iintro ⟨HH, Hs, Hf, Hw, HFW, %hI⟩
  iframe HH Hs Hf Hw HFW
  ipureintro
  exact ⟨hI, hI⟩

/-- A trivial round: the obligations do not change, the environment may lower the witnesses. -/
theorem modelInterp_trivial_round (h : List MEvent) (i : Nat) (Ω : Obligations) (W₁ W₂ : Witnesses)
    (FW : FairWitnessMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop)
    (hW : W₁.StayOrStep W₂) (hI₂ : OWitInvFair Ω W₂) :
    modelInterp (GF := GF) h i Ω W₁ FW n tc crashed ⊢
      |==> modelInterp (h ++ [(n, Ω)]) (i + 1) Ω W₂ FW n tc crashed := by
  unfold modelInterp
  iintro ⟨HH, Hs, Hf, Hw, HFW, %hI₁⟩
  imod modelHistoryInterp_step h i (Nat.le_refl n) (Obligations.le_refl Ω) $$ HH with HH
  imodintro
  iframe HH Hs Hf HFW
  isplitl [Hw]
  · iapply owit_mono (Witnesses.stayOrStep_same_mono hI₁ hW hI₂) $$ Hw
  · ipureintro
    exact hI₂

/-! ### The model update as a least fixpoint -/

/-- The body of the model update: `P` now, or one round and then the update again; a round may
add the fairness witnesses `new`, at fresh ids. -/
@[lantana_alias mupd_pre]
def mupdPre (n : Nat) (mupd : IProp GF → IProp GF) (P : IProp GF) : IProp GF :=
  iprop((|={∅}=> P) ∨
    ∀ (h : List MEvent) (i : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
      (FW₁ : FairWitnessMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      modelInterp h i Ω₁ W₁ FW₁ n tc crashed ={∅}=∗
        ∃ (Ω₂ : Obligations) (new : FairWitnessMap Idx),
        ⌜Obligations.StayOrStep Ω₁ Ω₂ ∧ ∀ k, (get? new k).isSome → get? FW₁ k = none⌝ ∗
        ∀ (W₂ : Witnesses) (FW₂ : FairWitnessMap (Idx × FairWitness)),
          ⌜W₁.StayOrStep W₂ ∧ OWitInvFair Ω₂ W₂ ∧ FairWitnesses.Extends new FW₁ FW₂⌝ ={∅}=∗
          modelInterp (h ++ [(n, Ω₂)]) (i + 1) Ω₂ W₂ FW₂ n tc crashed ∗ mupd P)

@[lantana_alias mupd_pre_mono]
theorem mupdPre_mono (n : Nat) {Φ Ψ : IProp GF → IProp GF} :
    □ (∀ P, Φ P -∗ Ψ P) ⊢ ∀ P, mupdPre n Φ P -∗ mupdPre n Ψ P := by
  iintro #H %P Hpre
  unfold mupdPre
  icases Hpre with (HP | Hround)
  · ileft
    iexact HP
  · iright
    iintro %h %i %Ω₁ %W₁ %FW₁ %tc %crashed HM
    imod Hround $$ HM with ⟨%Ω₂, %new, %hΩ, Hk⟩
    imodintro
    iexists Ω₂, new
    isplitr
    · ipureintro
      exact hΩ
    iintro %W₂ %FW₂ %hW
    imod Hk $$ %W₂ %FW₂ %hW with ⟨HM, HΦ⟩
    imodintro
    iframe HM
    iapply H $$ HΦ

@[lantana_alias mupd_pre_mono']
instance mupdPre_monoPred (n : Nat) : BIMonoPred (mupdPre (GF := GF) n) where
  mono_pred := by
    intro Φ Ψ _ _
    iintro #H %P Hpre
    iapply mupdPre_mono n $$ [] Hpre
    iexact H
  mono_pred_ne {Φ} _ := ⟨fun {m} P Q hPQ => by
    unfold mupdPre
    refine or_ne.ne (OFE.NonExpansive.ne hPQ) ?_
    refine forall_ne fun h => forall_ne fun i => forall_ne fun Ω₁ => forall_ne fun W₁ =>
      forall_ne fun FW => forall_ne fun tc => forall_ne fun crashed => ?_
    refine wand_ne.ne .rfl (OFE.NonExpansive.ne ?_)
    refine exists_ne fun Ω₂ => exists_ne fun new =>
      sep_ne.ne .rfl (forall_ne fun W₂ => forall_ne fun FW₂ => ?_)
    refine wand_ne.ne .rfl (OFE.NonExpansive.ne ?_)
    exact sep_ne.ne .rfl (OFE.NonExpansive.ne hPQ)⟩

/-- The base model update `|=[n]=>m P` at position `n`. -/
def mupd (n : Nat) (P : IProp GF) : IProp GF := bi_least_fixpoint (mupdPre n) P

@[lantana_alias mupd_unfold]
theorem mupd_unfold (n : Nat) (P : IProp GF) :
    mupd n P ⊣⊢ mupdPre n (mupd n) P :=
  (least_fixpoint_unfold ..).to_bi

instance mupd_ne (n : Nat) : OFE.NonExpansive (mupd (GF := GF) n) :=
  inferInstanceAs (OFE.NonExpansive (bi_least_fixpoint (mupdPre n)))

@[lantana_alias mupd_ind_strong]
theorem mupd_ind_strong (n : Nat) (Ψ : IProp GF → IProp GF) [OFE.NonExpansive Ψ] :
    □ (∀ P, mupdPre n (fun P => iprop(Ψ P ∧ mupd n P)) P -∗ Ψ P) ⊢
      ∀ P, mupd n P -∗ Ψ P :=
  wand_entails (least_fixpoint_ind (mupdPre n) Ψ)

@[lantana_alias mupd_ind]
theorem mupd_ind (n : Nat) (Ψ : IProp GF → IProp GF) [OFE.NonExpansive Ψ] :
    □ (∀ P, mupdPre n Ψ P -∗ Ψ P) ⊢ ∀ P, mupd n P -∗ Ψ P :=
  wand_entails (least_fixpoint_iter (mupdPre n) (Φ := Ψ))

theorem fupd_mupd (n : Nat) (P : IProp GF) : (|={∅}=> P) ⊢ mupd n P := by
  iintro H
  iapply (mupd_unfold n P).2
  unfold mupdPre
  ileft
  iexact H

theorem mupd_intro (n : Nat) (P : IProp GF) : P ⊢ mupd n P :=
  fupd_intro.trans (fupd_mupd n P)

/-- A fancy update at the empty mask before the model update is absorbed by a trivial round. -/
theorem fupd_mupd_elim (n : Nat) (P : IProp GF) :
    (|={∅}=> mupd n P) ⊢ mupd n P := by
  iintro H
  iapply (mupd_unfold n P).2
  unfold mupdPre
  iright
  iintro %h %i %Ω₁ %W₁ %FW %tc %crashed HM
  imod H with H
  imodintro
  iexists Ω₁, ∅
  isplitr
  · ipureintro
    exact ⟨Obligations.stayOrStep_refl Ω₁, fun k hk => by simp [get?_empty] at hk⟩
  iintro %W₂ %FW₂ %⟨hW, hI₂, hext⟩
  obtain rfl := FairWitnesses.extends_empty_iff.mp hext
  imod modelInterp_trivial_round h i Ω₁ W₁ W₂ _ n tc crashed hW hI₂ $$ HM with HM
  imodintro
  iframe

/-- A model update that only reads the model, which it returns unchanged. -/
theorem mupd_read (n : Nat) (P : IProp GF) :
    (∀ (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitnessMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      modelInterp h i Ω W FW n tc crashed -∗ modelInterp h i Ω W FW n tc crashed ∗ P) ⊢
      mupd n P := by
  iintro H
  iapply (mupd_unfold n P).2
  unfold mupdPre
  iright
  iintro %h %i %Ω₁ %W₁ %FW %tc %crashed HM
  icases H $$ %h %i %Ω₁ %W₁ %FW %tc %crashed HM with ⟨HM, HP⟩
  imodintro
  iexists Ω₁, ∅
  isplitr
  · ipureintro
    exact ⟨Obligations.stayOrStep_refl Ω₁, fun k hk => by simp [get?_empty] at hk⟩
  iintro %W₂ %FW₂ %⟨hW, hI₂, hext⟩
  obtain rfl := FairWitnesses.extends_empty_iff.mp hext
  imod modelInterp_trivial_round h i Ω₁ W₁ W₂ _ n tc crashed hW hI₂ $$ HM with HM
  imodintro
  iframe HM
  iapply mupd_intro n P $$ HP

/-- A snapshot of the current obligation `k`. -/
@[lantana_alias model_interp_event_obl]
theorem modelInterp_eventObl {h : List MEvent} {i : Nat} {Ω : Obligations} {W : Witnesses}
    {FW : FairWitnessMap (Idx × FairWitness)} {n tc : Nat} {crashed : ThreadId → Prop} {k : Oid}
    {o : Obligation} (hk : get? Ω k = some o) :
    modelInterp h i Ω W FW n tc crashed ⊢ eventObl (GF := GF) i (n, Ω) k o := by
  unfold modelInterp
  iintro ⟨HH, -, -, -, -, -⟩
  iapply modelHistoryInterp_eventObl_now h i n Ω hk $$ HH

/-- What a snapshot says about the current model (`eventObl_modelHistoryInterp_lookup`). -/
theorem modelInterp_eventObl_lookup (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitnessMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) (j : Nat)
    (e : MEvent) (k : Oid) (o : Obligation) :
    modelInterp h i Ω W FW n tc crashed ∗ eventObl (GF := GF) j e k o ⊢
      ⌜h[j]? = some e ∧ get? e.2 k = some o ∧ j ≤ i ∧ e.1 ≤ n ∧ Obligations.le e.2 Ω⌝ := by
  unfold modelInterp
  iintro ⟨⟨HH, -, -, -, -, -⟩, He⟩
  iapply eventObl_modelHistoryInterp_lookup h i n Ω j e k o
  iframe HH He

theorem mupd_bind (n : Nat) (P Q : IProp GF) :
    (P -∗ mupd n Q) ⊢ mupd n P -∗ mupd n Q := by
  letI Ψ : IProp GF → IProp GF := fun P => iprop((P -∗ mupd n Q) -∗ mupd n Q)
  letI : OFE.NonExpansive Ψ := ⟨fun _ _ _ h => wand_ne.ne (wand_ne.ne h .rfl) .rfl⟩
  iintro HPQ HP
  iapply mupd_ind_strong n Ψ $$ [] HP HPQ
  iintro !> %P' Hpre HPQ'
  unfold mupdPre
  icases Hpre with (HP' | Hround)
  · iapply fupd_mupd_elim
    imod HP' with HP'
    imodintro
    iapply HPQ' $$ HP'
  · iapply (mupd_unfold n Q).2
    unfold mupdPre
    iright
    iintro %h %i %Ω₁ %W₁ %FW₁ %tc %crashed HM
    imod Hround $$ HM with ⟨%Ω₂, %new, %hΩ, Hk⟩
    imodintro
    iexists Ω₂, new
    isplitr
    · ipureintro
      exact hΩ
    iintro %W₂ %FW₂ %hW
    imod Hk $$ %W₂ %FW₂ %hW with ⟨HM, ⟨HΨ, -⟩⟩
    imodintro
    iframe HM
    iapply HΨ $$ HPQ'


/-- A non-discharging round: the environment's witnesses then satisfy `Witnesses.NoDischarge`. -/
@[lantana_alias mupd_nd_step]
theorem mupd_noDischarge_step (n : Nat) (P : IProp GF) :
    (∀ (h : List MEvent) (i : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
      (FW : FairWitnessMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      modelInterp h i Ω₁ W₁ FW n tc crashed ={∅}=∗ ∃ Ω₂, ⌜Obligations.NoDischarge Ω₁ Ω₂⌝ ∗
        ∀ W₂, ⌜W₁.NoDischarge W₂ ∧ OWitInvFair Ω₂ W₂⌝ ={∅}=∗
          modelInterp (h ++ [(n, Ω₂)]) (i + 1) Ω₂ W₂ FW n tc crashed ∗ mupd n P)
      ⊢@{IProp GF} mupd n P := by
  iintro H
  iapply (mupd_unfold n P).2
  unfold mupdPre
  iright
  iintro %h %i %Ω₁ %W₁ %FW %tc %crashed HM
  icases modelInterp_owitInv' h i Ω₁ W₁ FW n tc crashed $$ HM with ⟨HM, %hI₁⟩
  imod H $$ HM with ⟨%Ω₂, %hΩ, Hk⟩
  imodintro
  iexists Ω₂, ∅
  isplitr
  · ipureintro
    exact ⟨hΩ.stayOrStep, fun k hk => by simp [get?_empty] at hk⟩
  iintro %W₂ %FW₂ %⟨hW, hI₂, hext⟩
  obtain rfl := FairWitnesses.extends_empty_iff.mp hext
  iapply Hk $$ %W₂ %(⟨Witnesses.noDischarge_of_stayOrStep hI₁ hΩ hW hI₂, hI₂⟩)

/-- Running a model update against the model: the rounds compose into `Obligations.le`, and
witnesses keeping the lower bound `γ`, and fairness witnesses keeping the lower bound `δ`, can
always be chosen. -/
@[lantana_alias model_interp_mupd_steps]
theorem modelInterp_mupd_steps (n : Nat) (γ : ThreadId → Fuel → Fuel)
    (hγ : OWitInvLbMonoFair γ) (δ : Idx → Nat) (P : IProp GF) :
    mupd n P ⊢@{IProp GF} ∀ (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitnessMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      ⌜OWitInvLb γ Ω W ∧ FairInvLb δ FW⌝ → modelInterp h i Ω W FW n tc crashed ={∅}=∗
        P ∗ ∃ h' i' Ω' W' FW', ⌜Obligations.le Ω Ω' ∧ OWitInvLb γ Ω' W' ∧ FairInvLb δ FW'⌝ ∗
          modelInterp (h ++ h') (i + i') Ω' W' FW' n tc crashed := by
  letI Ψ : IProp GF → IProp GF := fun P => iprop(∀ (h : List MEvent) (i : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitnessMap (Idx × FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop),
      ⌜OWitInvLb γ Ω W ∧ FairInvLb δ FW⌝ → modelInterp h i Ω W FW n tc crashed ={∅}=∗
      P ∗ ∃ h' i' Ω' W' FW', ⌜Obligations.le Ω Ω' ∧ OWitInvLb γ Ω' W' ∧ FairInvLb δ FW'⌝ ∗
        modelInterp (h ++ h') (i + i') Ω' W' FW' n tc crashed)
  letI : OFE.NonExpansive Ψ := ⟨fun _ _ _ h => forall_ne fun _ => forall_ne fun _ =>
    forall_ne fun _ => forall_ne fun _ => forall_ne fun _ => forall_ne fun _ => forall_ne fun _ =>
      imp_ne.ne .rfl (wand_ne.ne .rfl (OFE.NonExpansive.ne (sep_ne.ne h .rfl)))⟩
  iintro HM
  iapply mupd_ind n Ψ $$ [] HM
  iintro !> %P' Hpre %h %i %Ω %W %FW %tc %crashed %⟨hLb, hFLb⟩ HM
  unfold mupdPre
  icases Hpre with (HP | Hround)
  · imod HP with HP
    imodintro
    iframe HP
    iexists [], 0, Ω, W, FW
    isplitr
    · ipureintro
      exact ⟨Obligations.le_refl Ω, hLb, hFLb⟩
    · rw [List.append_nil, Nat.add_zero]
      iexact HM
  · icases modelInterp_owitInv' h i Ω W FW n tc crashed $$ HM with ⟨HM, %hI⟩
    imod Hround $$ HM with ⟨%Ω₂, %new, %⟨hΩ, hnew⟩, Hk⟩
    obtain ⟨W₂, hW, hI₂, hLb₂⟩ := owitInv_exists_witnesses hγ hΩ hI hLb
    obtain ⟨FW₂, hext, hFLb₂⟩ := hFLb.exists_extends hnew
    imod Hk $$ %W₂ %FW₂ %(⟨hW, hI₂, hext⟩) with ⟨HM, HΨ⟩
    imod HΨ $$ %(h ++ [(n, Ω₂)]) %(i + 1) %Ω₂ %W₂ %FW₂ %tc %crashed %⟨hLb₂, hFLb₂⟩ HM
      with ⟨HP, %h', %i', %Ω', %W', %FW', %⟨hle, hLb', hFLb'⟩, HM⟩
    imodintro
    iframe HP
    iexists [(n, Ω₂)] ++ h', 1 + i', Ω', W', FW'
    isplitr
    · ipureintro
      exact ⟨Obligations.le_trans hΩ.le hle, hLb', hFLb'⟩
    · rw [← List.append_assoc, ← Nat.add_assoc]
      iexact HM

end ModelInterp

/-- The ghost names of the model, small enough for the existential property of satisfiability. -/
structure _root_.Lantana.ModelNames where
  /-- World satisfaction and the credits. -/
  inv : InvNames
  /-- The obligations. -/
  osat : OSatNames
  /-- The name map of the witnesses. -/
  owit : GName
  /-- The forest. -/
  oforest : OForestNames
  /-- The model history. -/
  mhist : GName
  /-- The fairness witnesses. -/
  ofair : OFairNames

/-- The ghost state of the model at the names `γ`, over the world's cameras. -/
@[reducible] def _root_.Lantana.ModelGS.ofNames {GF : BundledGFunctors} {Idx : Type}
    [ModelGpreS Idx GF] (γ : ModelNames) : ModelGS Idx GF where
  toInvGS := InvGS.ofNames γ.inv
  toOSatGS := OSatGS.ofNames γ.osat
  toOWitGS := OWitGS.ofName γ.owit
  toOForestGS := OForestGS.ofNames γ.oforest
  toMHistGS := MHistGS.ofName γ.mhist
  toOFairGS := OFairGS.ofNames γ.ofair

/-- `modelInterp_alloc` at ghost names `γ`. -/
theorem modelInterp_alloc_names {GF : BundledGFunctors} {Idx : Type} [ModelGpreS Idx GF]
    (n : Nat) (crashed : ThreadId → Prop) :
    ⊢@{IProp GF} |==> ∃ γ : ModelNames, letI := ModelGS.ofNames (GF := GF) γ
      iprop((∃ x : Ordinals.Ordinal.{1}, ●£ₒ x) ∗ wsat ∗ ownE ⊤ ∗
        modelInterp [(n, ∅)] 0 ∅ ∅ ∅ n 0 crashed ∗ OFair.counts fun _ => some 0) := by
  imod invGS_alloc_names (GF := GF) with ⟨%γi, ⟨%x, Hc⟩, Hw, HE⟩
  imod modelHistoryInterp_init_names (GF := GF) n ∅ with ⟨%γh, HH⟩
  imod osat_alloc_names (GF := GF) with ⟨%γs, Hs⟩
  imod @owit_alloc_names GF (OSatGS.ofNames γs) _ with ⟨%γw, Hwit⟩
  imod @oforest_alloc_names GF (OSatGS.ofNames γs) _ crashed with ⟨%γf, Hf⟩
  imod ofair_alloc_names (Idx := Idx) (GF := GF) with ⟨%γa, Hfw, Hcounts⟩
  imodintro
  iexists ⟨γi, γs, γw, γf, γh, γa⟩
  isplitl [Hc]
  · iexists x
    iexact Hc
  iframe Hw HE Hcounts
  unfold modelInterp
  iframe HH Hs Hf Hwit Hfw
  ipureintro
  exact owitInv_empty

/-- Allocation of the model, with the credit supply, world satisfaction, the full mask of the
invariants and the counts of all fairness assumptions at `0`, at any crash map. -/
@[lantana_alias model_interp_alloc]
theorem modelInterp_alloc {GF : BundledGFunctors} {Idx : Type} [ModelGpreS Idx GF] (n : Nat)
    (crashed : ThreadId → Prop) :
    ⊢@{IProp GF} |==> ∃ _ : ModelGS Idx GF,
      (∃ x : Ordinals.Ordinal.{1}, ●£ₒ x) ∗ wsat ∗ ownE ⊤ ∗
      modelInterp [(n, ∅)] 0 ∅ ∅ ∅ n 0 crashed ∗ OFair.counts fun _ => some 0 := by
  imod modelInterp_alloc_names (GF := GF) n crashed with ⟨%γ, H⟩
  imodintro
  iexists ModelGS.ofNames γ
  iexact H

/-! ### The rounds of a physical step -/

section Physical

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

/-- The progress round of the scheduled thread `i`, at the moves `mv` of the assumptions: every
obligation of `i` and every assigned witness progress strictly, and every fairness witness
moves by `mv`, the witnesses being the environment's choice. -/
def mprog (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove) (i : ThreadId)
    (P : IProp GF) : IProp GF :=
  iprop(∀ (h : List MEvent) (a : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
    (FW₁ : FairWitnessMap (Idx × FairWitness)),
    modelInterp h a Ω₁ W₁ FW₁ n tc crashed ={∅}=∗
      ∃ Ω₂, ⌜Obligations.CondProgress (Obligation.CondOwner i) Ω₁ Ω₂⌝ ∗
      ∀ W₂ FW₂, ⌜Witnesses.CondProgress Witness.CondAssigned W₁ W₂ ∧
        OWitInvFair Ω₂ W₂ ∧ FairWitnesses.Move mv FW₁ FW₂⌝ ={∅}=∗
        modelInterp (h ++ [(n, Ω₂)]) (a + 1) Ω₂ W₂ FW₂ n tc crashed ∗ P)

/-- The last stage of the physical round: the crash map changes from `crashed₁` to `crashed₂`,
the rest of the model does not. -/
def mcrash (n tc : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : IProp GF) : IProp GF :=
  iprop(∀ (h : List MEvent) (a : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitnessMap (Idx × FairWitness)),
    modelInterp h a Ω W FW n tc crashed₁ ={∅}=∗ modelInterp h a Ω W FW n tc crashed₂ ∗ P)

/-- The physical round, in three stages: the position and the thread count change; under the
step's later credits, a model update at `n₂`; the crash map changes (`mcrash`). -/
def mphys (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : IProp GF) : IProp GF :=
  iprop(∀ (h : List MEvent) (a : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitnessMap (Idx × FairWitness)),
    modelInterp h a Ω W FW n₁ tc₁ crashed₁ ={∅}=∗
      modelInterp (h ++ [(n₂, Ω)]) (a + 1) Ω W FW n₂ tc₂ crashed₁ ∗
      alc (mupd n₂ (mcrash n₂ tc₂ crashed₁ crashed₂ P)))

instance mprog_ne (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) : OFE.NonExpansive (mprog (GF := GF) n tc crashed mv i) :=
  ⟨fun _ _ _ h => by
    unfold mprog
    refine forall_ne fun _ => forall_ne fun _ => forall_ne fun _ => forall_ne fun _ =>
      forall_ne fun _ => ?_
    refine wand_ne.ne .rfl (OFE.NonExpansive.ne ?_)
    refine exists_ne fun _ => sep_ne.ne .rfl (forall_ne fun _ => forall_ne fun _ => ?_)
    exact wand_ne.ne .rfl (OFE.NonExpansive.ne (sep_ne.ne .rfl h))⟩

instance mcrash_ne (n tc : Nat) (crashed₁ crashed₂ : ThreadId → Prop) :
    OFE.NonExpansive (mcrash (GF := GF) n tc crashed₁ crashed₂) :=
  ⟨fun _ _ _ h => by
    unfold mcrash
    refine forall_ne fun _ => forall_ne fun _ => forall_ne fun _ => forall_ne fun _ =>
      forall_ne fun _ => ?_
    exact wand_ne.ne .rfl (OFE.NonExpansive.ne (sep_ne.ne .rfl h))⟩

instance mphys_ne (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) :
    OFE.NonExpansive (mphys (GF := GF) n₁ n₂ tc₁ tc₂ crashed₁ crashed₂) :=
  ⟨fun _ _ _ h => by
    unfold mphys
    refine forall_ne fun _ => forall_ne fun _ => forall_ne fun _ => forall_ne fun _ =>
      forall_ne fun _ => ?_
    refine wand_ne.ne .rfl (OFE.NonExpansive.ne (sep_ne.ne .rfl ?_))
    exact alc_ne.ne ((mupd_ne n₂).ne ((mcrash_ne n₂ tc₂ crashed₁ crashed₂).ne h))⟩

theorem mprog_wand (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P Q : IProp GF) :
    (P -∗ Q) ⊢ mprog n tc crashed mv i P -∗ mprog n tc crashed mv i Q := by
  unfold mprog
  iintro HPQ H %h %a %Ω₁ %W₁ %FW₁ HM
  imod H $$ HM with ⟨%Ω₂, %hΩ, Hk⟩
  imodintro
  iexists Ω₂
  isplitr
  · ipureintro
    exact hΩ
  iintro %W₂ %FW₂ %hW
  imod Hk $$ %W₂ %FW₂ %hW with ⟨HM, HP⟩
  imodintro
  iframe HM
  iapply HPQ $$ HP

@[lantana_alias mprog_mono]
theorem mprog_mono (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) {P Q : IProp GF} (h : P ⊢ Q) :
    mprog n tc crashed mv i P ⊢ mprog n tc crashed mv i Q := by
  iintro H
  iapply mprog_wand n tc crashed mv i P Q $$ [] H
  iintro HP
  iapply h $$ HP

@[lantana_alias fupd_mprog]
theorem fupd_mprog (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P : IProp GF) :
    (|={∅}=> mprog n tc crashed mv i P) ⊢ mprog n tc crashed mv i P := by
  unfold mprog
  iintro H %h %a %Ω₁ %W₁ %FW₁ HM
  imod H with H
  iapply H $$ HM

/-- Running the progress round against the model, from fairness witnesses above the counters
`δ₁` to fairness witnesses above the counters `δ₂`, which `mv` relates to `δ₁`. -/
theorem mprog_run (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (δ₁ δ₂ : Idx → Nat) (hδ : ∀ f, (mv f).Rel (δ₁ f) (δ₂ f)) (P : IProp GF) :
    mprog n tc crashed mv i P ⊢
      ∀ (h : List MEvent) (a : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
        (FW₁ : FairWitnessMap (Idx × FairWitness)),
      ⌜FairInvLb δ₁ FW₁⌝ → modelInterp h a Ω₁ W₁ FW₁ n tc crashed ={∅}=∗
        ∃ Ω₂, ⌜Obligations.CondProgress (Obligation.CondOwner i) Ω₁ Ω₂⌝ ∗
        ∀ W₂, ⌜Witnesses.CondProgress Witness.CondAssigned W₁ W₂ ∧ OWitInvFair Ω₂ W₂⌝ ={∅}=∗
          ∃ FW₂, ⌜FairInvLb δ₂ FW₂⌝ ∗
            modelInterp (h ++ [(n, Ω₂)]) (a + 1) Ω₂ W₂ FW₂ n tc crashed ∗ P := by
  unfold mprog
  iintro H %h %a %Ω₁ %W₁ %FW₁ %hFLb HM
  imod H $$ HM with ⟨%Ω₂, %hΩ, Hk⟩
  imodintro
  iexists Ω₂
  isplitr
  · ipureintro
    exact hΩ
  iintro %W₂ %⟨hW, hI₂⟩
  obtain ⟨FW₂, hmv, hFLb₂⟩ := FairInvLb.exists_move hδ hFLb
  imod Hk $$ %W₂ %FW₂ %(⟨hW, hI₂, hmv⟩) with ⟨HM, HP⟩
  imodintro
  iexists FW₂
  iframe HM HP
  ipureintro
  exact hFLb₂

theorem mcrash_wand (n tc : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P Q : IProp GF) :
    (P -∗ Q) ⊢ mcrash n tc crashed₁ crashed₂ P -∗ mcrash n tc crashed₁ crashed₂ Q := by
  unfold mcrash
  iintro HPQ H %h %a %Ω %W %FW HM
  imod H $$ HM with ⟨HM, HP⟩
  imodintro
  iframe HM
  iapply HPQ $$ HP

/-- When the crash map does not change, the last stage of the physical round is trivial. -/
theorem mcrash_intro (n tc : Nat) (crashed : ThreadId → Prop) (P : IProp GF) :
    P ⊢ mcrash n tc crashed crashed P := by
  unfold mcrash
  iintro HP %h %a %Ω %W %FW HM
  imodintro
  iframe HM HP

theorem mphys_wand (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P Q : IProp GF) :
    (P -∗ Q) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P -∗ mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ Q := by
  unfold mphys
  iintro HPQ H %h %a %Ω %W %FW HM
  imod H $$ HM with ⟨HM, HP⟩
  imodintro
  iframe HM
  iapply alc_wand $$ [HPQ] HP
  iintro HP
  iapply mupd_bind n₂ _ _ $$ [HPQ] HP
  iintro HP
  iapply mupd_intro
  iapply mcrash_wand $$ HPQ HP

@[lantana_alias mphys_mono]
theorem mphys_mono (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) {P Q : IProp GF}
    (h : P ⊢ Q) :
    mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P ⊢ mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ Q := by
  iintro H
  iapply mphys_wand n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P Q $$ [] H
  iintro HP
  iapply h $$ HP

@[lantana_alias fupd_mphys]
theorem fupd_mphys (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : IProp GF) :
    (|={∅}=> mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  unfold mphys
  iintro H %h %a %Ω %W %FW HM
  imod H with H
  iapply H $$ HM

/-- Running the physical round against the model, keeping the lower bound `γ` of the witnesses
and the lower bound `δ` of the fairness witnesses. -/
theorem mphys_run (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (γ : ThreadId → Fuel → Fuel) (hγ : OWitInvLbMonoFair γ) (δ : Idx → Nat) (P : IProp GF) :
    mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P ⊢
      ∀ (h : List MEvent) (a : Nat) (Ω : Obligations) (W : Witnesses)
        (FW : FairWitnessMap (Idx × FairWitness)),
      ⌜OWitInvLb γ Ω W ∧ FairInvLb δ FW⌝ → modelInterp h a Ω W FW n₁ tc₁ crashed₁ ={∅}=∗
        alc iprop(|={∅}=> P ∗ ∃ h' a' Ω' W' FW',
          ⌜Obligations.le Ω Ω' ∧ OWitInvLb γ Ω' W' ∧ FairInvLb δ FW'⌝ ∗
          modelInterp (h ++ h') (a + a') Ω' W' FW' n₂ tc₂ crashed₂) := by
  unfold mphys
  iintro H %h %a %Ω %W %FW %hLb HM
  imod H $$ %h %a %Ω %W %FW HM with ⟨HM, H⟩
  imodintro
  iapply alc_wand $$ [HM] H
  iintro H
  imod modelInterp_mupd_steps n₂ γ hγ δ _ $$ H %(h ++ [(n₂, Ω)]) %(a + 1) %Ω %W %FW %tc₂
    %crashed₁ %hLb HM with ⟨H, %h', %a', %Ω', %W', %FW', %⟨hle, hLb', hFLb'⟩, HM⟩
  unfold mcrash
  imod H $$ %_ %_ %_ %_ %_ HM with ⟨HM, HP⟩
  imodintro
  iframe HP
  iexists [(n₂, Ω)] ++ h', 1 + a', Ω', W', FW'
  isplitr
  · ipureintro
    exact ⟨hle, hLb', hFLb'⟩
  · rw [← List.append_assoc, ← Nat.add_assoc]
    iexact HM

end Physical

end Model

end Lantana
