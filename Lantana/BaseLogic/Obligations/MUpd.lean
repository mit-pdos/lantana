/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Model.Order.Lattice
public import Lantana.BaseLogic.FUpd
public import Lantana.BaseLogic.Obligations.ModelHistory
public import Lantana.BaseLogic.Obligations.OSat
public import Lantana.BaseLogic.Obligations.OWit
public import Lantana.BaseLogic.Obligations.OForest
public import Lantana.BaseLogic.Obligations.OFair

/-! # The model interpretation and the model update

The ghost state `ModelGS_gen Idx` of the model, with fairness assumptions indexed by `Idx`, its
interpretation `modelInterp h i Ω W FW n tc crashed`, the model update `mupd n P`, a least fixpoint
of rounds that may add fairness witnesses, with its elimination `mupd_run`, and the
two rounds of a physical step: `mprog`, which moves the fairness witnesses, with its run
`mprog_run`, and `mphys` with its last stage `mcrash` and its run `mphys_run`.
See `docs/model.md`, §5.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Lantana.Model
open Fairness.FairnessAssumption (CounterMove)

/-- The ghost state of the model that a world provides, with fairness assumptions indexed by
`Idx`. -/
class ModelGpreS_gen (Idx : outParam Type) (G : GSig) where
  [osatG : OSatGpreS_gen G]
  [owitG : OWitGpreS_gen G]
  [oforestG : OForestGpreS_gen G]
  [mhistG : MHistGpreS_gen G]
  [ofairG : OFairGpreS_gen Idx G]

attribute [reducible, instance] ModelGpreS_gen.osatG ModelGpreS_gen.owitG ModelGpreS_gen.oforestG
  ModelGpreS_gen.mhistG ModelGpreS_gen.ofairG

/-- The ghost state of the model: obligations, witnesses, the forest, the model history and the
fairness witnesses of assumptions indexed by `Idx`. -/
class ModelGS_gen (Idx : outParam Type) (G : GSig) where
  [toOSatGS : OSatGS_gen G]
  [toOWitGS : OWitGS_gen G]
  [toOForestGS : OForestGS_gen G]
  [toMHistGS : MHistGS_gen G]
  [toOFairGS : OFairGS_gen Idx G]

attribute [reducible, instance] ModelGS_gen.toOSatGS ModelGS_gen.toOWitGS ModelGS_gen.toOForestGS
  ModelGS_gen.toMHistGS ModelGS_gen.toOFairGS

namespace Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

section ModelInterp

variable {PROP : Type _} {G : GSig} [GhostG PROP G] {Idx : Type} [ModelGS_gen Idx G]

/-- The model interpretation: the history of `i + 1` events ending at `(n, Ω)`, the obligations
`Ω`, the forest at the view `tc`, `crashed`, the witnesses `W` with their invariant, and the
fairness witnesses `FW`. -/
def modelInterp (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) : PROP :=
  iprop(modelHistoryInterp h i n Ω ∗ osat Ω ∗ oforest Ω tc crashed ∗ owit W ∗ ofair FW ∗
    ⌜OWitInvFair Ω W⌝)

theorem modelInterp_unfold (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp (PROP := PROP) h i Ω W FW n tc crashed ⊣⊢
      modelHistoryInterp h i n Ω ∗ osat Ω ∗ oforest Ω tc crashed ∗ owit W ∗ ofair FW ∗
        ⌜OWitInvFair Ω W⌝ :=
  .rfl

theorem modelInterp_owitInv (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp (PROP := PROP) h i Ω W FW n tc crashed ⊢ ⌜OWitInvFair Ω W⌝ := by
  unfold modelInterp
  iintro ⟨-, -, -, -, -, %h⟩
  ipureintro
  exact h

theorem modelInterp_owitInv' (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp (PROP := PROP) h i Ω W FW n tc crashed ⊢
      modelInterp h i Ω W FW n tc crashed ∗ ⌜OWitInvFair Ω W⌝ := by
  unfold modelInterp
  iintro ⟨HH, Hs, Hf, Hw, HFW, %hI⟩
  iframe HH Hs Hf Hw HFW
  ipureintro
  exact ⟨hI, hI⟩

/-- A trivial round: the obligations do not change, the environment may lower the witnesses. -/
theorem modelInterp_trivial_round (h : List MEvent) (i : Nat) (Ω : Obligations) (W₁ W₂ : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop)
    (hW : W₁.StayOrStep W₂) (hI₂ : OWitInvFair Ω W₂) :
    modelInterp (PROP := PROP) h i Ω W₁ FW n tc crashed ⊢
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

end ModelInterp

/-! ### The model update as a least fixpoint -/

section MUpd

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K] {Idx : Type}
  [DecGS PROP K] [ModelGS_gen Idx G]

/-- The body of the model update: `P` now, or one round and then the update again; a round may
add the fairness witnesses `new`, at fresh ids. -/
def mupdPre (n : Nat) (mupd : PROP → PROP) (P : PROP) : PROP :=
  iprop((|={∅}=> P) ∨
    ∀ (h : List MEvent) (i : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
      (FW₁ : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      modelInterp h i Ω₁ W₁ FW₁ n tc crashed ={∅}=∗
        ∃ (Ω₂ : Obligations) (new : FairWitMap Idx),
        ⌜Obligations.StayOrStep Ω₁ Ω₂ ∧ ∀ k, (get? new k).isSome → get? FW₁ k = none⌝ ∗
        ∀ (W₂ : Witnesses) (FW₂ : FairWitMap (Idx × FairWitness)),
          ⌜W₁.StayOrStep W₂ ∧ OWitInvFair Ω₂ W₂ ∧ FairWitnesses.Extends new FW₁ FW₂⌝ ={∅}=∗
          modelInterp (h ++ [(n, Ω₂)]) (i + 1) Ω₂ W₂ FW₂ n tc crashed ∗ mupd P)

theorem mupdPre_mono (n : Nat) {Φ Ψ : PROP → PROP} :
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

theorem mupdPre_monoPred (n : Nat) : Lattice.Monotone (mupdPre (PROP := PROP) n) := by
  intro Φ Ψ h P
  iintro Hpre
  iapply mupdPre_mono n $$ [] Hpre
  iintro !> %P' HΦ
  iapply h P' $$ HΦ

/-- The base model update `|=[n]=>m P` at position `n`. -/
def mupd (n : Nat) (P : PROP) : PROP := Lattice.lfp (mupdPre n) P

theorem mupd_unfold (n : Nat) (P : PROP) :
    mupd n P ⊣⊢ mupdPre n (mupd n) P :=
  .of_eq (congrFun (Lattice.lfp_unfold (mupdPre_monoPred n)) P)

theorem mupd_ind_strong (n : Nat) (Ψ : PROP → PROP) :
    □ (∀ P, mupdPre n (fun P => iprop(Ψ P ∧ mupd n P)) P -∗ Ψ P) ⊢
      ∀ P, mupd n P -∗ Ψ P := by
  have h : ∀ P, mupd n P ⊢
      □ (∀ P, mupdPre n (fun P => iprop(Ψ P ∧ mupd n P)) P -∗ Ψ P) -∗ Ψ P :=
    Lattice.lfp_ind_strong (x := fun P => iprop(□ (∀ P, mupdPre n
      (fun P => iprop(Ψ P ∧ mupd n P)) P -∗ Ψ P) -∗ Ψ P)) (mupdPre_monoPred n) <| by
      rw [Lattice.pi_inf_eq]
      intro P
      iintro Hpre #H
      iapply H
      iapply mupdPre_mono n $$ [] Hpre
      iintro !> %P' HX
      isplit
      · icases HX with ⟨HX, -⟩
        iapply HX $$ H
      · icases HX with ⟨-, HP'⟩
        unfold mupd
        iexact HP'
  iintro #H %P HP
  iapply h P $$ HP H

theorem mupd_ind (n : Nat) (Ψ : PROP → PROP) :
    □ (∀ P, mupdPre n Ψ P -∗ Ψ P) ⊢ ∀ P, mupd n P -∗ Ψ P := by
  have h : ∀ P, mupd n P ⊢ □ (∀ P, mupdPre n Ψ P -∗ Ψ P) -∗ Ψ P :=
    Lattice.lfp_ind (x := fun P => iprop(□ (∀ P, mupdPre n Ψ P -∗ Ψ P) -∗ Ψ P)) fun P => by
      iintro Hpre #H
      iapply H
      iapply mupdPre_mono n $$ [] Hpre
      iintro !> %P' HX
      iapply HX $$ H
  iintro #H %P HP
  iapply h P $$ HP H

theorem fupd_mupd (n : Nat) (P : PROP) : (|={∅}=> P) ⊢ mupd n P := by
  iintro H
  iapply (mupd_unfold n P).2
  unfold mupdPre
  ileft
  iexact H

theorem mupd_intro (n : Nat) (P : PROP) : P ⊢ mupd n P :=
  fupd_intro.trans (fupd_mupd n P)

/-- A fancy update at the empty mask before the model update is absorbed by a trivial round. -/
theorem fupd_mupd_elim (n : Nat) (P : PROP) :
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
theorem mupd_read (n : Nat) (P : PROP) :
    (∀ (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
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

omit [DecGS PROP K] in
/-- A snapshot of the current obligation `k`. -/
theorem modelInterp_eventObl {h : List MEvent} {i : Nat} {Ω : Obligations} {W : Witnesses}
    {FW : FairWitMap (Idx × FairWitness)} {n tc : Nat} {crashed : ThreadId → Prop} {k : OblId}
    {o : Obligation} (hk : get? Ω k = some o) :
    modelInterp h i Ω W FW n tc crashed ⊢ eventObl (PROP := PROP) i (n, Ω) k o := by
  unfold modelInterp
  iintro ⟨HH, -, -, -, -, -⟩
  iapply modelHistoryInterp_eventObl_now h i n Ω hk $$ HH

omit [DecGS PROP K] in
/-- What a snapshot says about the current model (`eventObl_modelHistoryInterp_lookup`). -/
theorem modelInterp_eventObl_lookup (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) (j : Nat)
    (e : MEvent) (k : OblId) (o : Obligation) :
    modelInterp h i Ω W FW n tc crashed ∗ eventObl (PROP := PROP) j e k o ⊢
      ⌜h[j]? = some e ∧ get? e.2 k = some o ∧ j ≤ i ∧ e.1 ≤ n ∧ Obligations.le e.2 Ω⌝ := by
  unfold modelInterp
  iintro ⟨⟨HH, -, -, -, -, -⟩, He⟩
  iapply eventObl_modelHistoryInterp_lookup h i n Ω j e k o
  iframe HH He

theorem mupd_bind (n : Nat) (P Q : PROP) :
    (P -∗ mupd n Q) ⊢ mupd n P -∗ mupd n Q := by
  letI Ψ : PROP → PROP := fun P => iprop((P -∗ mupd n Q) -∗ mupd n Q)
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
theorem mupd_noDischarge_step (n : Nat) (P : PROP) :
    (∀ (h : List MEvent) (i : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      modelInterp h i Ω₁ W₁ FW n tc crashed ={∅}=∗ ∃ Ω₂, ⌜Obligations.NoDischarge Ω₁ Ω₂⌝ ∗
        ∀ W₂, ⌜W₁.NoDischarge W₂ ∧ OWitInvFair Ω₂ W₂⌝ ={∅}=∗
          modelInterp (h ++ [(n, Ω₂)]) (i + 1) Ω₂ W₂ FW n tc crashed ∗ mupd n P)
      ⊢@{PROP} mupd n P := by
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
theorem mupd_run (n : Nat) (γ : ThreadId → Fuel → Fuel)
    (hγ : OWitInvLbMonoFair γ) (δ : Idx → Nat) (P : PROP) :
    mupd n P ⊢@{PROP} ∀ (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      ⌜OWitInvLb γ Ω W ∧ FairInvLb δ FW⌝ → modelInterp h i Ω W FW n tc crashed ={∅}=∗
        P ∗ ∃ h' i' Ω' W' FW', ⌜Obligations.le Ω Ω' ∧ OWitInvLb γ Ω' W' ∧ FairInvLb δ FW'⌝ ∗
          modelInterp (h ++ h') (i + i') Ω' W' FW' n tc crashed := by
  letI Ψ : PROP → PROP := fun P => iprop(∀ (h : List MEvent) (i : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop),
      ⌜OWitInvLb γ Ω W ∧ FairInvLb δ FW⌝ → modelInterp h i Ω W FW n tc crashed ={∅}=∗
      P ∗ ∃ h' i' Ω' W' FW', ⌜Obligations.le Ω Ω' ∧ OWitInvLb γ Ω' W' ∧ FairInvLb δ FW'⌝ ∗
        modelInterp (h ++ h') (i + i') Ω' W' FW' n tc crashed)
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

end MUpd

/-- The ghost names of the model, allocated together at adequacy. -/
structure _root_.Lantana.ModelNames where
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
@[reducible] def _root_.Lantana.ModelGS_gen.ofNames {G : GSig} {Idx : Type} [ModelGpreS_gen Idx G]
    (γ : ModelNames) : ModelGS_gen Idx G where
  toOSatGS := OSatGS_gen.ofNames γ.osat
  toOWitGS := OWitGS_gen.ofName γ.owit
  toOForestGS := OForestGS_gen.ofNames γ.oforest
  toMHistGS := MHistGS_gen.ofName γ.mhist
  toOFairGS := OFairGS_gen.ofNames γ.ofair

/-- Allocation of the model at fresh ghost names `γ`, with the counts of all fairness
assumptions at `0`, at any crash map. -/
theorem modelInterp_alloc_names {PROP : Type _} {G : GSig} [GhostG PROP G] {Idx : Type}
    [ModelGpreS_gen Idx G] (n : Nat) (crashed : ThreadId → Prop) :
    ⊢@{PROP} |==> ∃ γ : ModelNames, letI := ModelGS_gen.ofNames (G := G) γ
      iprop(modelInterp [(n, ∅)] 0 ∅ ∅ ∅ n 0 crashed ∗ OFair.counts fun _ => some 0) := by
  imod modelHistoryInterp_init_names (PROP := PROP) n ∅ with ⟨%γh, HH⟩
  imod osat_alloc_names (PROP := PROP) with ⟨%γs, Hs⟩
  imod @owit_alloc_names PROP G _ (OSatGS_gen.ofNames γs) _ with ⟨%γw, Hwit⟩
  imod @oforest_alloc_names PROP G _ (OSatGS_gen.ofNames γs) _ crashed with ⟨%γf, Hf⟩
  imod ofair_alloc_names (Idx := Idx) (PROP := PROP) with ⟨%γa, Hfw, Hcounts⟩
  imodintro
  iexists ⟨γs, γw, γf, γh, γa⟩
  iframe Hcounts
  unfold modelInterp
  iframe HH Hs Hf Hwit Hfw
  ipureintro
  exact owitInv_empty

/-! ### The rounds of a physical step -/

section Physical

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K] {Idx : Type}
  [DecGS PROP K] [ModelGS_gen Idx G]

/-- The progress round of the scheduled thread `i`, at the moves `mv` of the assumptions: every
obligation of `i` and every assigned witness progress strictly, and every fairness witness
moves by `mv`, the witnesses being the environment's choice. -/
def mprog (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove) (i : ThreadId)
    (P : PROP) : PROP :=
  iprop(∀ (h : List MEvent) (a : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
    (FW₁ : FairWitMap (Idx × FairWitness)),
    modelInterp h a Ω₁ W₁ FW₁ n tc crashed ={∅}=∗
      ∃ Ω₂, ⌜Obligations.CondProgress (Obligation.CondOwner i) Ω₁ Ω₂⌝ ∗
      ∀ W₂ FW₂, ⌜Witnesses.CondProgress Witness.CondAssigned W₁ W₂ ∧
        OWitInvFair Ω₂ W₂ ∧ FairWitnesses.Move mv FW₁ FW₂⌝ ={∅}=∗
        modelInterp (h ++ [(n, Ω₂)]) (a + 1) Ω₂ W₂ FW₂ n tc crashed ∗ P)

/-- The last stage of the physical round: the crash map changes from `crashed₁` to `crashed₂`,
the rest of the model does not. -/
def mcrash (n tc : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : PROP) : PROP :=
  iprop(∀ (h : List MEvent) (a : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)),
    modelInterp h a Ω W FW n tc crashed₁ ={∅}=∗ modelInterp h a Ω W FW n tc crashed₂ ∗ P)

/-- The physical round, in three stages: the position and the thread count change; a model
update at `n₂`; the crash map changes (`mcrash`). -/
def mphys (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : PROP) : PROP :=
  iprop(∀ (h : List MEvent) (a : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)),
    modelInterp h a Ω W FW n₁ tc₁ crashed₁ ={∅}=∗
      modelInterp (h ++ [(n₂, Ω)]) (a + 1) Ω W FW n₂ tc₂ crashed₁ ∗
      mupd n₂ (mcrash n₂ tc₂ crashed₁ crashed₂ P))

theorem mprog_wand (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P Q : PROP) :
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

theorem mupd_mono {n : Nat} {P Q : PROP} (h : P ⊢ Q) :
    mupd n P ⊢ mupd n Q := by
  iintro H
  iapply mupd_bind n P Q $$ [] H
  iintro HP
  iapply mupd_intro
  iapply h $$ HP

theorem mprog_mono (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) {P Q : PROP} (h : P ⊢ Q) :
    mprog n tc crashed mv i P ⊢ mprog n tc crashed mv i Q := by
  iintro H
  iapply mprog_wand n tc crashed mv i P Q $$ [] H
  iintro HP
  iapply h $$ HP

theorem fupd_mprog (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P : PROP) :
    (|={∅}=> mprog n tc crashed mv i P) ⊢ mprog n tc crashed mv i P := by
  unfold mprog
  iintro H %h %a %Ω₁ %W₁ %FW₁ HM
  imod H with H
  iapply H $$ HM

/-- Running the progress round against the model, from fairness witnesses above the counters
`δ₁` to fairness witnesses above the counters `δ₂`, which `mv` relates to `δ₁`. -/
theorem mprog_run (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (δ₁ δ₂ : Idx → Nat) (hδ : ∀ f, (mv f).Rel (δ₁ f) (δ₂ f)) (P : PROP) :
    mprog n tc crashed mv i P ⊢
      ∀ (h : List MEvent) (a : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
        (FW₁ : FairWitMap (Idx × FairWitness)),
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

theorem mcrash_wand (n tc : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P Q : PROP) :
    (P -∗ Q) ⊢ mcrash n tc crashed₁ crashed₂ P -∗ mcrash n tc crashed₁ crashed₂ Q := by
  unfold mcrash
  iintro HPQ H %h %a %Ω %W %FW HM
  imod H $$ HM with ⟨HM, HP⟩
  imodintro
  iframe HM
  iapply HPQ $$ HP

/-- When the crash map does not change, the last stage of the physical round is trivial. -/
theorem mcrash_intro (n tc : Nat) (crashed : ThreadId → Prop) (P : PROP) :
    P ⊢ mcrash n tc crashed crashed P := by
  unfold mcrash
  iintro HP %h %a %Ω %W %FW HM
  imodintro
  iframe HM HP

theorem mphys_wand (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P Q : PROP) :
    (P -∗ Q) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P -∗ mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ Q := by
  unfold mphys
  iintro HPQ H %h %a %Ω %W %FW HM
  imod H $$ HM with ⟨HM, HP⟩
  imodintro
  iframe HM
  iapply mupd_bind n₂ _ _ $$ [HPQ] HP
  iintro HP
  iapply mupd_intro
  iapply mcrash_wand $$ HPQ HP

theorem mphys_mono (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) {P Q : PROP}
    (h : P ⊢ Q) :
    mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P ⊢ mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ Q := by
  iintro H
  iapply mphys_wand n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P Q $$ [] H
  iintro HP
  iapply h $$ HP

theorem fupd_mphys (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : PROP) :
    (|={∅}=> mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  unfold mphys
  iintro H %h %a %Ω %W %FW HM
  imod H with H
  iapply H $$ HM

/-- Running the physical round against the model, keeping the lower bound `γ` of the witnesses
and the lower bound `δ` of the fairness witnesses. -/
theorem mphys_run (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (γ : ThreadId → Fuel → Fuel) (hγ : OWitInvLbMonoFair γ) (δ : Idx → Nat) (P : PROP) :
    mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P ⊢
      ∀ (h : List MEvent) (a : Nat) (Ω : Obligations) (W : Witnesses)
        (FW : FairWitMap (Idx × FairWitness)),
      ⌜OWitInvLb γ Ω W ∧ FairInvLb δ FW⌝ → modelInterp h a Ω W FW n₁ tc₁ crashed₁ ={∅}=∗
        P ∗ ∃ h' a' Ω' W' FW',
          ⌜Obligations.le Ω Ω' ∧ OWitInvLb γ Ω' W' ∧ FairInvLb δ FW'⌝ ∗
          modelInterp (h ++ h') (a + a') Ω' W' FW' n₂ tc₂ crashed₂ := by
  unfold mphys
  iintro H %h %a %Ω %W %FW %hLb HM
  imod H $$ %h %a %Ω %W %FW HM with ⟨HM, H⟩
  imod mupd_run n₂ γ hγ δ _ $$ H %(h ++ [(n₂, Ω)]) %(a + 1) %Ω %W %FW %tc₂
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
