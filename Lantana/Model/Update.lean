/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Model.Order.Lattice
public import Lantana.IProp
public import Lantana.Model.Ghost.ModelHistory
public import Lantana.Model.Ghost.OSat
public import Lantana.Model.Ghost.OWit
public import Lantana.Model.Ghost.OForest
public import Lantana.Model.Ghost.OFair

/-! # The model interpretation and the model update

The interpretation `modelInterp` of the model, and the model update `mupdBase β d n P` under the
bound `β` at the decoder `d`: the least fixed point of rounds against the model, each of which may
change the obligations and the witnesses and add fairness witnesses, the witnesses being the
environment's choice. Every masked update of a round is `fupd β d ∅ ∅`. The two rounds of a
physical step are the progress round `mprog`, which moves the fairness witnesses, and the
physical round `mphys`, which ends with a change of the crash map `mcrash`. See `docs/model.md`,
§5.

## Main statements
`modelInterp_init`, `mupdBase_unfold`, `mupdBase_ind`, `mupdBase_run`, `mprog_run`, `mphys_run` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals (Ordinal)
open Fairness.FairnessAssumption (CounterMove)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-! ## The model interpretation -/

/-- The model interpretation: the history of `m + 1` events ending at `(n, Ω)`, the obligations
`Ω`, the forest at the view `tc`, `crashed`, the witnesses `W` with their invariant, and the
fairness witnesses `FW`. -/
def modelInterp (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) : iProp B GF :=
  iprop(modelHistoryInterp h m n Ω ∗ osat Ω ∗ oforest Ω tc crashed ∗ owit ModelIn.wit W ∗
    ofair FW ∗ ⌜OWitInvFair Ω W⌝)

instance modelInterp_hasRank (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    HasRank (modelInterp h m Ω W FW n tc crashed : iProp B GF) Rank.zero := by
  unfold modelInterp; infer_instance

theorem modelInterp_unfold (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp h m Ω W FW n tc crashed ⊣⊢@{iProp B GF}
      modelHistoryInterp h m n Ω ∗ osat Ω ∗ oforest Ω tc crashed ∗ owit ModelIn.wit W ∗
        ofair FW ∗ ⌜OWitInvFair Ω W⌝ :=
  .rfl

theorem modelInterp_owitInv (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp h m Ω W FW n tc crashed ⊢@{iProp B GF}
      modelInterp h m Ω W FW n tc crashed ∗ ⌜OWitInvFair Ω W⌝ := by
  unfold modelInterp
  iintro ⟨HH, Hs, Hf, Hw, HFW, %hI⟩
  iframe HH Hs Hf Hw HFW
  ipureintro
  exact ⟨hI, hI⟩

theorem modelInterp_trivial_round (h : List MEvent) (m : Nat) (Ω : Obligations)
    (W₁ W₂ : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat)
    (crashed : ThreadId → Prop) (hW : W₁.StayOrStep W₂) (hI₂ : OWitInvFair Ω W₂) :
    modelInterp h m Ω W₁ FW n tc crashed ⊢@{iProp B GF}
      |==> modelInterp (h ++ [(n, Ω)]) (m + 1) Ω W₂ FW n tc crashed := by
  unfold modelInterp
  iintro ⟨HH, Hs, Hf, Hw, HFW, %hI₁⟩
  imod modelHistoryInterp_step h m (Nat.le_refl n) (Obligations.le_refl Ω) $$ HH with HH
  imodintro
  iframe HH Hs Hf HFW
  isplitl [Hw]
  · iapply owit_mono (Witnesses.stayOrStep_same_mono hI₁ hW hI₂) $$ Hw
  · ipureintro
    exact hI₂

theorem modelInterp_eventObl {h : List MEvent} {m : Nat} {Ω : Obligations} {W : Witnesses}
    {FW : FairWitMap (Idx × FairWitness)} {n tc : Nat} {crashed : ThreadId → Prop} {k : OblId}
    {o : Obligation} (hk : get? Ω k = some o) :
    modelInterp h m Ω W FW n tc crashed ⊢@{iProp B GF} eventObl m (n, Ω) k o := by
  unfold modelInterp
  iintro ⟨HH, -, -, -, -, -⟩
  iapply modelHistoryInterp_eventObl_now h m n Ω hk $$ HH

theorem modelInterp_eventObl_lookup (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) (j : Nat)
    (e : MEvent) (k : OblId) (o : Obligation) :
    modelInterp h m Ω W FW n tc crashed ∗ eventObl j e k o ⊢@{iProp B GF}
      ⌜h[j]? = some e ∧ get? e.2 k = some o ∧ j ≤ m ∧ e.1 ≤ n ∧ Obligations.le e.2 Ω⌝ := by
  unfold modelInterp
  iintro ⟨⟨HH, -, -, -, -, -⟩, He⟩
  iapply eventObl_modelHistoryInterp_lookup h m n Ω j e k o
  iframe HH He

/-- The initial element of the cells of the model is the model of no obligation, no witness and
no thread, at the history of the one event `(n, ∅)`, with the user's half of the counts at zero. -/
theorem modelInterp_init (n : Nat) (crashed : ThreadId → Prop) :
    (ownBaseIn (modelInit Idx n) : iProp B GF) ⊢
      modelInterp [(n, ∅)] 0 ∅ ∅ ∅ n 0 crashed ∗ OFair.counts fun _ => some 0 := by
  refine (ownBaseIn_modelInit n).trans <| (sep_mono osat_init <| sep_mono owit_init <|
    sep_mono (oforest_init crashed) <| sep_mono (modelHistoryInterp_init n ∅) ofair_init).trans ?_
  unfold modelInterp
  iintro ⟨Hs, Hw, Hf, HH, HFW, Hc⟩
  iframe Hs Hw Hf HH HFW Hc
  ipureintro
  exact owitInv_empty

/-! ## The model update -/

variable {U : Type 3 → Type 3} [InvIn GF U]

/-- The body of the model update at position `n`: `P` now, or one round and then `M P`; a round
may add the fairness witnesses `new`, at fresh ids. -/
def mupdPre (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) (n : Nat)
    (M : iProp B GF → iProp B GF) (P : iProp B GF) : iProp B GF :=
  iprop(fupd β d ∅ ∅ P ∨
    ∀ (h : List MEvent) (m : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
      (FW₁ : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      modelInterp h m Ω₁ W₁ FW₁ n tc crashed -∗ fupd β d ∅ ∅ iprop(
        ∃ (Ω₂ : Obligations) (new : FairWitMap Idx),
        ⌜Obligations.StayOrStep Ω₁ Ω₂ ∧ ∀ k, (get? new k).isSome → get? FW₁ k = none⌝ ∗
        ∀ (W₂ : Witnesses) (FW₂ : FairWitMap (Idx × FairWitness)),
          ⌜W₁.StayOrStep W₂ ∧ OWitInvFair Ω₂ W₂ ∧ FairWitnesses.Extends new FW₁ FW₂⌝ -∗
          fupd β d ∅ ∅ iprop(modelInterp (h ++ [(n, Ω₂)]) (m + 1) Ω₂ W₂ FW₂ n tc crashed ∗
            M P)))

/-- The model update at position `n` under the bound `β` at the decoder `d`: finitely many
rounds against the model, then `P`. -/
def mupdBase (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) (n : Nat)
    (P : iProp B GF) : iProp B GF :=
  Lattice.lfp (mupdPre β d n) P

section Laws

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

theorem mupdPre_mono (n : Nat) {Φ Ψ : iProp B GF → iProp B GF} :
    □ (∀ P, Φ P -∗ Ψ P) ⊢ ∀ P, mupdPre β d n Φ P -∗ mupdPre β d n Ψ P := by
  iintro #H %P Hpre
  unfold mupdPre
  icases Hpre with (HP | Hround)
  · ileft
    iexact HP
  · iright
    iintro %h %m %Ω₁ %W₁ %FW₁ %tc %crashed HM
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

theorem mupdPre_monotone (n : Nat) : Lattice.Monotone (mupdPre β d n) := by
  intro Φ Ψ h P
  iintro Hpre
  iapply mupdPre_mono n $$ [] Hpre
  iintro !> %P' HΦ
  iapply h P' $$ HΦ

theorem mupdBase_unfold (n : Nat) (P : iProp B GF) :
    mupdBase β d n P ⊣⊢ mupdPre β d n (mupdBase β d n) P :=
  .of_eq (congrFun (Lattice.lfp_unfold (mupdPre_monotone n)) P)

theorem mupdBase_ind_strong (n : Nat) (Ψ : iProp B GF → iProp B GF) :
    □ (∀ P, mupdPre β d n (fun P => iprop(Ψ P ∧ mupdBase β d n P)) P -∗ Ψ P) ⊢
      ∀ P, mupdBase β d n P -∗ Ψ P := by
  have h : ∀ P, mupdBase β d n P ⊢
      □ (∀ P, mupdPre β d n (fun P => iprop(Ψ P ∧ mupdBase β d n P)) P -∗ Ψ P) -∗ Ψ P :=
    Lattice.lfp_ind_strong (x := fun P => iprop(□ (∀ P, mupdPre β d n
      (fun P => iprop(Ψ P ∧ mupdBase β d n P)) P -∗ Ψ P) -∗ Ψ P)) (mupdPre_monotone n) <| by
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
        unfold mupdBase
        iexact HP'
  iintro #H %P HP
  iapply h P $$ HP H

theorem mupdBase_ind (n : Nat) (Ψ : iProp B GF → iProp B GF) :
    □ (∀ P, mupdPre β d n Ψ P -∗ Ψ P) ⊢ ∀ P, mupdBase β d n P -∗ Ψ P := by
  have h : ∀ P, mupdBase β d n P ⊢ □ (∀ P, mupdPre β d n Ψ P -∗ Ψ P) -∗ Ψ P :=
    Lattice.lfp_ind (x := fun P => iprop(□ (∀ P, mupdPre β d n Ψ P -∗ Ψ P) -∗ Ψ P)) fun P => by
      iintro Hpre #H
      iapply H
      iapply mupdPre_mono n $$ [] Hpre
      iintro !> %P' HX
      iapply HX $$ H
  iintro #H %P HP
  iapply h P $$ HP H

theorem mupdBase_intro (n : Nat) (P : iProp B GF) : P ⊢ mupdBase β d n P := by
  iintro H
  iapply (mupdBase_unfold n P).2
  unfold mupdPre
  ileft
  imodintro
  iexact H

theorem fupd_mupdBase_elim (n : Nat) (P : iProp B GF) :
    fupd β d ∅ ∅ (mupdBase β d n P) ⊢ mupdBase β d n P := by
  iintro H
  iapply (mupdBase_unfold n P).2
  unfold mupdPre
  iright
  iintro %h %m %Ω₁ %W₁ %FW %tc %crashed HM
  imod H with H
  imodintro
  iexists Ω₁, ∅
  isplitr
  · ipureintro
    exact ⟨Obligations.stayOrStep_refl Ω₁, fun k hk => by simp [get?_empty] at hk⟩
  iintro %W₂ %FW₂ %⟨hW, hI₂, hext⟩
  obtain rfl := FairWitnesses.extends_empty_iff.mp hext
  imod modelInterp_trivial_round h m Ω₁ W₁ W₂ _ n tc crashed hW hI₂ $$ HM with HM
  imodintro
  iframe

/-- A model update that only reads the model, which it returns unchanged. -/
theorem mupdBase_read (n : Nat) (P : iProp B GF) :
    (∀ (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      modelInterp h m Ω W FW n tc crashed -∗ modelInterp h m Ω W FW n tc crashed ∗ P) ⊢
      mupdBase β d n P := by
  iintro H
  iapply (mupdBase_unfold n P).2
  unfold mupdPre
  iright
  iintro %h %m %Ω₁ %W₁ %FW %tc %crashed HM
  icases H $$ %h %m %Ω₁ %W₁ %FW %tc %crashed HM with ⟨HM, HP⟩
  imodintro
  iexists Ω₁, ∅
  isplitr
  · ipureintro
    exact ⟨Obligations.stayOrStep_refl Ω₁, fun k hk => by simp [get?_empty] at hk⟩
  iintro %W₂ %FW₂ %⟨hW, hI₂, hext⟩
  obtain rfl := FairWitnesses.extends_empty_iff.mp hext
  imod modelInterp_trivial_round h m Ω₁ W₁ W₂ _ n tc crashed hW hI₂ $$ HM with HM
  imodintro
  iframe HM
  iapply mupdBase_intro n P $$ HP

theorem mupdBase_bind (n : Nat) (P Q : iProp B GF) :
    (P -∗ mupdBase β d n Q) ⊢ mupdBase β d n P -∗ mupdBase β d n Q := by
  letI Ψ : iProp B GF → iProp B GF := fun P => iprop((P -∗ mupdBase β d n Q) -∗ mupdBase β d n Q)
  iintro HPQ HP
  iapply mupdBase_ind_strong n Ψ $$ [] HP HPQ
  iintro !> %P' Hpre HPQ'
  unfold mupdPre
  icases Hpre with (HP' | Hround)
  · iapply fupd_mupdBase_elim
    imod HP' with HP'
    imodintro
    iapply HPQ' $$ HP'
  · iapply (mupdBase_unfold n Q).2
    unfold mupdPre
    iright
    iintro %h %m %Ω₁ %W₁ %FW₁ %tc %crashed HM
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
theorem mupdBase_noDischarge_step (n : Nat) (P : iProp B GF) :
    (∀ (h : List MEvent) (m : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      modelInterp h m Ω₁ W₁ FW n tc crashed -∗ fupd β d ∅ ∅ iprop(
        ∃ Ω₂, ⌜Obligations.NoDischarge Ω₁ Ω₂⌝ ∗
        ∀ W₂, ⌜W₁.NoDischarge W₂ ∧ OWitInvFair Ω₂ W₂⌝ -∗ fupd β d ∅ ∅ iprop(
          modelInterp (h ++ [(n, Ω₂)]) (m + 1) Ω₂ W₂ FW n tc crashed ∗ mupdBase β d n P)))
      ⊢ mupdBase β d n P := by
  iintro H
  iapply (mupdBase_unfold n P).2
  unfold mupdPre
  iright
  iintro %h %m %Ω₁ %W₁ %FW %tc %crashed HM
  icases modelInterp_owitInv h m Ω₁ W₁ FW n tc crashed $$ HM with ⟨HM, %hI₁⟩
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
theorem mupdBase_run (n : Nat) (γ : ThreadId → Fuel → Fuel)
    (hγ : OWitInvLbMonoFair γ) (δ : Idx → Nat) (P : iProp B GF) :
    mupdBase β d n P ⊢ ∀ (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      ⌜OWitInvLb γ Ω W ∧ FairInvLb δ FW⌝ → modelInterp h m Ω W FW n tc crashed -∗
        fupd β d ∅ ∅ iprop(P ∗ ∃ h' m' Ω' W' FW',
          ⌜Obligations.le Ω Ω' ∧ OWitInvLb γ Ω' W' ∧ FairInvLb δ FW'⌝ ∗
          modelInterp (h ++ h') (m + m') Ω' W' FW' n tc crashed) := by
  letI Ψ : iProp B GF → iProp B GF := fun P => iprop(∀ (h : List MEvent) (m : Nat)
    (Ω : Obligations) (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop),
      ⌜OWitInvLb γ Ω W ∧ FairInvLb δ FW⌝ → modelInterp h m Ω W FW n tc crashed -∗
      fupd β d ∅ ∅ iprop(P ∗ ∃ h' m' Ω' W' FW',
        ⌜Obligations.le Ω Ω' ∧ OWitInvLb γ Ω' W' ∧ FairInvLb δ FW'⌝ ∗
        modelInterp (h ++ h') (m + m') Ω' W' FW' n tc crashed))
  iintro HM
  iapply mupdBase_ind n Ψ $$ [] HM
  iintro !> %P' Hpre %h %m %Ω %W %FW %tc %crashed %⟨hLb, hFLb⟩ HM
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
  · icases modelInterp_owitInv h m Ω W FW n tc crashed $$ HM with ⟨HM, %hI⟩
    imod Hround $$ HM with ⟨%Ω₂, %new, %⟨hΩ, hnew⟩, Hk⟩
    obtain ⟨W₂, hW, hI₂, hLb₂⟩ := owitInv_exists_witnesses hγ hΩ hI hLb
    obtain ⟨FW₂, hext, hFLb₂⟩ := hFLb.exists_extends hnew
    imod Hk $$ %W₂ %FW₂ %(⟨hW, hI₂, hext⟩) with ⟨HM, HΨ⟩
    imod HΨ $$ %(h ++ [(n, Ω₂)]) %(m + 1) %Ω₂ %W₂ %FW₂ %tc %crashed %⟨hLb₂, hFLb₂⟩ HM
      with ⟨HP, %h', %m', %Ω', %W', %FW', %⟨hle, hLb', hFLb'⟩, HM⟩
    imodintro
    iframe HP
    iexists [(n, Ω₂)] ++ h', 1 + m', Ω', W', FW'
    isplitr
    · ipureintro
      exact ⟨Obligations.le_trans hΩ.le hle, hLb', hFLb'⟩
    · rw [← List.append_assoc, ← Nat.add_assoc]
      iexact HM

/-! ### Derived laws -/

variable {n : Nat} {P Q R : iProp B GF}

theorem mupdBase_wand : (P -∗ Q) ⊢ mupdBase β d n P -∗ mupdBase β d n Q :=
  (wand_mono_right (mupdBase_intro n Q)).trans (mupdBase_bind n P Q)

theorem mupdBase_mono (h : P ⊢ Q) : mupdBase β d n P ⊢ mupdBase β d n Q :=
  wand_entails ((entails_wand h).trans mupdBase_wand)

theorem mupdBase_trans : mupdBase β d n (mupdBase β d n P) ⊢ mupdBase β d n P :=
  wand_entails (wand_rfl.trans (mupdBase_bind n _ P))

theorem mupdBase_frame_right : mupdBase β d n P ∗ R ⊢ mupdBase β d n iprop(P ∗ R) := by
  iintro ⟨HP, HR⟩
  iapply mupdBase_wand $$ [HR] HP
  iintro HP
  isplitl [HP]
  · iexact HP
  · iexact HR

theorem fupd_mupdBase : fupd β d ∅ ∅ P ⊢ mupdBase β d n P :=
  (fupd_mono (mupdBase_intro n P)).trans (fupd_mupdBase_elim n P)

/-! ### Proof-mode instances -/

/-- `imodintro` on the model update. -/
instance fromModal_mupdBase {io} :
    FromModal io modality_id True (mupdBase β d n P) (mupdBase β d n P) P where
  from_modal _ := mupdBase_intro n P

/-- `imod` on a model update in a model-update goal at the same position. -/
instance elimModal_mupdBase {p io} :
    ElimModal True p io false (mupdBase β d n P) P (mupdBase β d n Q) (mupdBase β d n Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    sep_comm.mp.trans <| wand_elim_left_trans (mupdBase_bind n P Q)

/-- `imod` on a masked update at the empty mask in a model-update goal. -/
instance elimModal_fupd_mupdBase {p io} :
    ElimModal True p io false (fupd β d ∅ ∅ P) P (mupdBase β d n Q) (mupdBase β d n Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans (fupd_mupdBase_elim n Q)

end Laws

/-! ## The rounds of a physical step -/

/-- The progress round of the scheduled thread `i`, at the moves `mv` of the assumptions: every
obligation of `i` and every assigned witness progress strictly, and every fairness witness
moves by `mv`, the witnesses being the environment's choice. -/
def mprog (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) (n tc : Nat)
    (crashed : ThreadId → Prop) (mv : Idx → CounterMove) (i : ThreadId) (P : iProp B GF) :
    iProp B GF :=
  iprop(∀ (h : List MEvent) (m : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
    (FW₁ : FairWitMap (Idx × FairWitness)),
    modelInterp h m Ω₁ W₁ FW₁ n tc crashed -∗ fupd β d ∅ ∅ iprop(
      ∃ Ω₂, ⌜Obligations.CondProgress (Obligation.CondOwner i) Ω₁ Ω₂⌝ ∗
      ∀ W₂ FW₂, ⌜Witnesses.CondProgress Witness.CondAssigned W₁ W₂ ∧
        OWitInvFair Ω₂ W₂ ∧ FairWitnesses.Move mv FW₁ FW₂⌝ -∗
        fupd β d ∅ ∅ iprop(modelInterp (h ++ [(n, Ω₂)]) (m + 1) Ω₂ W₂ FW₂ n tc crashed ∗ P)))

/-- The last stage of the physical round: the crash map changes from `crashed₁` to `crashed₂`,
the rest of the model does not. -/
def mcrash (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) (n tc : Nat)
    (crashed₁ crashed₂ : ThreadId → Prop) (P : iProp B GF) : iProp B GF :=
  iprop(∀ (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)),
    modelInterp h m Ω W FW n tc crashed₁ -∗
      fupd β d ∅ ∅ iprop(modelInterp h m Ω W FW n tc crashed₂ ∗ P))

/-- The physical round, in three stages: the position and the thread count change; a model
update at `n₂`; the crash map changes (`mcrash`). -/
def mphys (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : iProp B GF) : iProp B GF :=
  iprop(∀ (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)),
    modelInterp h m Ω W FW n₁ tc₁ crashed₁ -∗ fupd β d ∅ ∅ iprop(
      modelInterp (h ++ [(n₂, Ω)]) (m + 1) Ω W FW n₂ tc₂ crashed₁ ∗
      mupdBase β d n₂ (mcrash β d n₂ tc₂ crashed₁ crashed₂ P)))

section Laws

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

theorem mprog_wand (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P Q : iProp B GF) :
    (P -∗ Q) ⊢ mprog β d n tc crashed mv i P -∗ mprog β d n tc crashed mv i Q := by
  unfold mprog
  iintro HPQ H %h %m %Ω₁ %W₁ %FW₁ HM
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

theorem mprog_mono (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) {P Q : iProp B GF} (h : P ⊢ Q) :
    mprog β d n tc crashed mv i P ⊢ mprog β d n tc crashed mv i Q := by
  iintro H
  iapply mprog_wand n tc crashed mv i P Q $$ [] H
  iintro HP
  iapply h $$ HP

theorem fupd_mprog (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P : iProp B GF) :
    fupd β d ∅ ∅ (mprog β d n tc crashed mv i P) ⊢ mprog β d n tc crashed mv i P := by
  unfold mprog
  iintro H %h %m %Ω₁ %W₁ %FW₁ HM
  imod H with H
  iapply H $$ HM

/-- Running the progress round against the model, from fairness witnesses above the counters
`δ₁` to fairness witnesses above the counters `δ₂`, which `mv` relates to `δ₁`. -/
theorem mprog_run (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (δ₁ δ₂ : Idx → Nat) (hδ : ∀ f, (mv f).Rel (δ₁ f) (δ₂ f)) (P : iProp B GF) :
    mprog β d n tc crashed mv i P ⊢
      ∀ (h : List MEvent) (m : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
        (FW₁ : FairWitMap (Idx × FairWitness)),
      ⌜FairInvLb δ₁ FW₁⌝ → modelInterp h m Ω₁ W₁ FW₁ n tc crashed -∗ fupd β d ∅ ∅ iprop(
        ∃ Ω₂, ⌜Obligations.CondProgress (Obligation.CondOwner i) Ω₁ Ω₂⌝ ∗
        ∀ W₂, ⌜Witnesses.CondProgress Witness.CondAssigned W₁ W₂ ∧ OWitInvFair Ω₂ W₂⌝ -∗
          fupd β d ∅ ∅ iprop(∃ FW₂, ⌜FairInvLb δ₂ FW₂⌝ ∗
            modelInterp (h ++ [(n, Ω₂)]) (m + 1) Ω₂ W₂ FW₂ n tc crashed ∗ P)) := by
  unfold mprog
  iintro H %h %m %Ω₁ %W₁ %FW₁ %hFLb HM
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

theorem mcrash_wand (n tc : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P Q : iProp B GF) :
    (P -∗ Q) ⊢ mcrash β d n tc crashed₁ crashed₂ P -∗ mcrash β d n tc crashed₁ crashed₂ Q := by
  unfold mcrash
  iintro HPQ H %h %m %Ω %W %FW HM
  imod H $$ HM with ⟨HM, HP⟩
  imodintro
  iframe HM
  iapply HPQ $$ HP

theorem mcrash_intro (n tc : Nat) (crashed : ThreadId → Prop) (P : iProp B GF) :
    P ⊢ mcrash β d n tc crashed crashed P := by
  unfold mcrash
  iintro HP %h %m %Ω %W %FW HM
  imodintro
  iframe HM HP

theorem mphys_wand (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (P Q : iProp B GF) :
    (P -∗ Q) ⊢ mphys β d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P -∗
      mphys β d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ Q := by
  unfold mphys
  iintro HPQ H %h %m %Ω %W %FW HM
  imod H $$ HM with ⟨HM, HP⟩
  imodintro
  iframe HM
  iapply mupdBase_bind n₂ _ _ $$ [HPQ] HP
  iintro HP
  iapply mupdBase_intro
  iapply mcrash_wand $$ HPQ HP

theorem mphys_mono (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    {P Q : iProp B GF} (h : P ⊢ Q) :
    mphys β d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P ⊢ mphys β d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ Q := by
  iintro H
  iapply mphys_wand n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P Q $$ [] H
  iintro HP
  iapply h $$ HP

theorem fupd_mphys (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : iProp B GF) :
    fupd β d ∅ ∅ (mphys β d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) ⊢
      mphys β d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  unfold mphys
  iintro H %h %m %Ω %W %FW HM
  imod H with H
  iapply H $$ HM

/-- Running the physical round against the model, keeping the lower bound `γ` of the witnesses
and the lower bound `δ` of the fairness witnesses. -/
theorem mphys_run (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (γ : ThreadId → Fuel → Fuel) (hγ : OWitInvLbMonoFair γ) (δ : Idx → Nat) (P : iProp B GF) :
    mphys β d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P ⊢
      ∀ (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
        (FW : FairWitMap (Idx × FairWitness)),
      ⌜OWitInvLb γ Ω W ∧ FairInvLb δ FW⌝ → modelInterp h m Ω W FW n₁ tc₁ crashed₁ -∗
        fupd β d ∅ ∅ iprop(P ∗ ∃ h' m' Ω' W' FW',
          ⌜Obligations.le Ω Ω' ∧ OWitInvLb γ Ω' W' ∧ FairInvLb δ FW'⌝ ∗
          modelInterp (h ++ h') (m + m') Ω' W' FW' n₂ tc₂ crashed₂) := by
  unfold mphys
  iintro H %h %m %Ω %W %FW %hLb HM
  imod H $$ %h %m %Ω %W %FW HM with ⟨HM, H⟩
  imod mupdBase_run n₂ γ hγ δ _ $$ H %(h ++ [(n₂, Ω)]) %(m + 1) %Ω %W %FW %tc₂
    %crashed₁ %hLb HM with ⟨H, %h', %m', %Ω', %W', %FW', %⟨hle, hLb', hFLb'⟩, HM⟩
  unfold mcrash
  imod H $$ %_ %_ %_ %_ %_ HM with ⟨HM, HP⟩
  imodintro
  iframe HP
  iexists [(n₂, Ω)] ++ h', 1 + m', Ω', W', FW'
  isplitr
  · ipureintro
    exact ⟨hle, hLb', hFLb'⟩
  · rw [← List.append_assoc, ← Nat.add_assoc]
    iexact HM

end Laws

end Lantana.Model
