/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.ModelUpdate.Defs

/-! # The laws of the masked model update

The laws of the model update at a position (`mupdFancy`) and of the masked model update (`mupd`)
under the bound `β` at the decoder `d`: three core rules (`fupd_mupd`, `mupd_bind`,
`mupd_of_base`), from the laws of the model's update (`Lantana/Model/Update.lean`); the laws of an
update modality derived from them, the masked updates around it, its big separating conjunctions,
the reads of the model under it; and its proof-mode instances, beside the laws as the package
keeps those of `fupd`. See `docs/model.md`, §7.

## Main statements
`fupd_mupd`, `mupd_bind`, `mupd_of_base`, `mupd_mask_mono`, `mupd_of_stateInterp`,
`mupd_read`, `elimModal_mupd`, `frame_mupd` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-! ## The model update at a position -/

section Fancy

theorem fupd_mupdFancy (E₁ E₂ : NSet Name) (n : Nat) (P : iProp B GF) :
    fupd β d E₁ E₂ P ⊢ mupdFancy β d E₁ E₂ n P := by
  unfold mupdFancy
  iintro HP
  imod HP with HP
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hclose
  iapply mupdBase_intro
  imod Hclose with -
  imodintro
  iexact HP

theorem mupdFancy_wand (E₁ E₂ : NSet Name) (n : Nat) (P Q : iProp B GF) :
    (P -∗ Q) ⊢ mupdFancy β d E₁ E₂ n P -∗ mupdFancy β d E₁ E₂ n Q := by
  unfold mupdFancy
  iintro HPQ HP
  imod HP with HP
  imodintro
  iapply mupdBase_bind n _ _ $$ [HPQ] HP
  iintro HP
  iapply mupdBase_intro
  imod HP with HP
  imodintro
  iapply HPQ $$ HP

theorem mupdFancy_elim (E₁ E₂ : NSet Name) (n : Nat) (P Q : iProp B GF) :
    mupdFancy β d E₁ E₂ n P ⊢
      (P -∗ fupd β d E₂ ∅ (mupdBase β d n Q)) -∗ fupd β d E₁ ∅ (mupdBase β d n Q) := by
  unfold mupdFancy
  iintro HP HPQ
  imod HP with HP
  imodintro
  iapply mupdBase_bind n _ _ $$ [HPQ] HP
  iintro HP
  iapply fupd_mupdBase_elim
  imod HP with HP
  iapply HPQ $$ HP

end Fancy

section ModelUpdate

variable {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Iris.ProgramLogic.Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-! ## The three core rules -/

theorem fupd_mupd (E₁ E₂ : NSet Name) (P : iProp B GF) :
    fupd β d E₁ E₂ P ⊢ mupd β d E₁ E₂ P := by
  unfold mupd
  iintro HP %h %n %σ %tp HT
  iapply fupd_mupdFancy
  imod HP with HP
  imodintro
  iframe HT HP

theorem mupd_bind (E₁ E₂ E₃ : NSet Name) (P Q : iProp B GF) :
    (P -∗ mupd β d E₂ E₃ Q) ⊢ mupd β d E₁ E₂ P -∗ mupd β d E₁ E₃ Q := by
  unfold mupd mupdFancy
  iintro HPQ HP %h %n %σ %tp HT
  imod HP $$ %h %n %σ %tp HT with HP
  imodintro
  iapply mupdBase_bind n _ _ $$ [HPQ] HP
  iintro HP
  iapply fupd_mupdBase_elim
  imod HP with ⟨HT, HP⟩
  iapply HPQ $$ HP %h %n %σ %tp HT

/-- A model update at every position is a masked model update at one mask: how the operations of
the forest are lifted from the model's. -/
theorem mupd_of_base (E : NSet Name) (P : iProp B GF) :
    (∀ n, mupdBase β d n P) ⊢ mupd β d E E P := by
  unfold mupd mupdFancy
  iintro H %h %n %σ %tp HT
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hclose
  ihave H := H $$ %n
  iapply mupdBase_bind n P _ $$ [Hclose HT] H
  iintro HP
  iapply mupdBase_intro
  imod Hclose with -
  imodintro
  iframe HT HP

/-! ## Derived laws -/

variable {E E₁ E₂ E₃ E₄ : NSet Name} {P Q R : iProp B GF}

theorem mupd_bind' : (P -∗ mupd β d E₂ E₃ Q) ∗ mupd β d E₁ E₂ P ⊢ mupd β d E₁ E₃ Q :=
  (sep_mono_left (mupd_bind E₁ E₂ E₃ P Q)).trans wand_elim_left

theorem mupd_wand : (P -∗ Q) ⊢ mupd β d E₁ E₂ P -∗ mupd β d E₁ E₂ Q :=
  (wand_mono_right (fupd_intro.trans (fupd_mupd E₂ E₂ Q))).trans (mupd_bind E₁ E₂ E₂ P Q)

theorem mupd_intro : P ⊢ mupd β d E E P :=
  fupd_intro.trans (fupd_mupd E E P)

theorem mupd_mono (h : P ⊢ Q) : mupd β d E₁ E₂ P ⊢ mupd β d E₁ E₂ Q :=
  wand_entails ((entails_wand h).trans mupd_wand)

theorem mupd_trans : mupd β d E₁ E₂ (mupd β d E₂ E₃ P) ⊢ mupd β d E₁ E₃ P :=
  wand_entails (wand_rfl.trans (mupd_bind E₁ E₂ E₃ _ P))

theorem mupd_frame_right : mupd β d E₁ E₂ P ∗ R ⊢ mupd β d E₁ E₂ iprop(P ∗ R) :=
  sep_comm.1.trans <| (sep_mono_left (wand_intro (sep_comm.1.trans mupd_intro))).trans mupd_bind'

theorem mupd_frame_left : R ∗ mupd β d E₁ E₂ Q ⊢ mupd β d E₁ E₂ iprop(R ∗ Q) :=
  sep_comm.1.trans <| mupd_frame_right.trans (mupd_mono sep_comm.1)

theorem fupd_mupd_elim : fupd β d E₁ E₁ (mupd β d E₁ E₂ P) ⊢ mupd β d E₁ E₂ P :=
  (fupd_mupd E₁ E₁ _).trans mupd_trans

theorem fupd_mupd_elim_2 : mupd β d E₁ E₂ (fupd β d E₂ E₂ P) ⊢ mupd β d E₁ E₂ P :=
  (mupd_mono (fupd_mupd E₂ E₂ P)).trans mupd_trans

theorem mupd_fupd_left : fupd β d E₁ E₂ (mupd β d E₂ E₂ P) ⊢ mupd β d E₁ E₂ P :=
  (fupd_mupd E₁ E₂ _).trans mupd_trans

theorem mupd_fupd_right : mupd β d E₁ E₁ (fupd β d E₁ E₂ P) ⊢ mupd β d E₁ E₂ P :=
  (mupd_mono (fupd_mupd E₁ E₂ P)).trans mupd_trans

/-- Masked updates around a model update. -/
theorem mupd_fupd_acc :
    fupd β d E₁ E₂ (mupd β d E₂ E₃ (fupd β d E₃ E₄ P)) ⊢ mupd β d E₁ E₄ P :=
  (fupd_mono ((mupd_mono (fupd_mupd E₃ E₄ P)).trans mupd_trans)).trans <|
    (fupd_mupd E₁ E₂ _).trans mupd_trans

theorem mupd_mask_mono (h : E₁ ⊆ E₂) : mupd β d E₁ E₁ P ⊢ mupd β d E₂ E₂ P := by
  iintro H
  iapply mupd_fupd_acc (E₁ := E₂) (E₂ := E₁) (E₃ := E₁) (E₄ := E₂)
  imod fupd_mask_subset (β := β) (d := d) h with Hclose
  imodintro
  iapply mupd_wand $$ [Hclose] H
  iintro HP
  imod Hclose with -
  imodintro
  iexact HP

theorem mupd_wand_left : (P -∗ Q) ∗ mupd β d E₁ E₂ P ⊢ mupd β d E₁ E₂ Q :=
  mupd_frame_left.trans (mupd_mono wand_elim_left)

theorem mupd_wand_right : mupd β d E₁ E₂ P ∗ (P -∗ Q) ⊢ mupd β d E₁ E₂ Q :=
  mupd_frame_right.trans (mupd_mono wand_elim_right)

theorem mupd_sep : mupd β d E E P ∗ mupd β d E E Q ⊢ mupd β d E E iprop(P ∗ Q) :=
  mupd_frame_right.trans <| (mupd_mono mupd_frame_left).trans mupd_trans

theorem mupd_idem : mupd β d E E (mupd β d E E P) ⊣⊢ mupd β d E E P :=
  ⟨mupd_trans, mupd_intro⟩

/-- A model update from the state interpretation at any view, which it gives back. -/
theorem mupd_of_stateInterp :
    (∀ (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      stateInterp σ es tp -∗ fupd β d E₁ ∅ (mupdBase β d n
        (fupd β d ∅ E₂ iprop(stateInterp σ es tp ∗ P)))) ⊢
      mupd β d E₁ E₂ P := by
  unfold mupd mupdFancy
  iintro H %h %n %σ %tp HT
  icases historyTInterp_acc h n σ tp $$ HT with ⟨Hs, HT⟩
  imod H $$ %n %σ %(histEvents h) %tp Hs with H
  imodintro
  iapply mupdBase_wand $$ [HT] H
  iintro H
  imod H with ⟨Hs, HP⟩
  imodintro
  iframe HP
  iapply HT $$ Hs

/-! ### Big separating conjunctions -/

theorem bigSepL_mupd {A : Type _} (Φ : Nat → A → iProp B GF) (E : NSet Name) (l : List A) :
    ([∗list] k ↦ x ∈ l, mupd β d E E (Φ k x)) ⊢ mupd β d E E iprop([∗list] k ↦ x ∈ l, Φ k x) :=
  match l with
  | [] => mupd_intro
  | _ :: l => (sep_mono_right (bigSepL_mupd (fun k => Φ (k + 1)) E l)).trans mupd_sep

theorem bigSepM_mupd {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K]
    (Φ : K → V → iProp B GF) (E : NSet Name) (m : M V) :
    ([∗map] k ↦ x ∈ m, mupd β d E E (Φ k x)) ⊢ mupd β d E E iprop([∗map] k ↦ x ∈ m, Φ k x) := by
  simp only [bigSepM, Algebra.BigOpM.bigOpM_toList_eq]
  exact bigSepL_mupd _ E _

theorem bigSepS_mupd {A S : Type _} [LawfulFiniteSet S A] (Φ : A → iProp B GF) (E : NSet Name)
    (X : S) :
    ([∗set] x ∈ X, mupd β d E E (Φ x)) ⊢ mupd β d E E iprop([∗set] x ∈ X, Φ x) := by
  unfold bigSepS Algebra.bigOpS
  exact bigSepL_mupd _ E _

theorem bigSepMS_mupd {A MS : Type _} [LawfulFiniteMultiSet MS A] (Φ : A → iProp B GF)
    (E : NSet Name) (X : MS) :
    ([∗mset] x ∈ X, mupd β d E E (Φ x)) ⊢ mupd β d E E iprop([∗mset] x ∈ X, Φ x) := by
  unfold bigSepMS Algebra.bigOpMS
  exact bigSepL_mupd _ E _

/-! ### Reading the model -/

/-- A model update with masked updates before and after reading the model, at any view, which it
gives back with the interpretation of the temporal layer. -/
theorem mupd_read_fupd :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      historyInterp h n σ tp -∗ regStateFull β d -∗
        fupd β d E ∅ iprop(∀ (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
          (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
          modelInterp g v Ω W FW n tc crashed -∗ modelInterp g v Ω W FW n tc crashed ∗
            fupd β d ∅ E iprop(historyInterp h n σ tp ∗ regStateFull β d ∗ P))) ⊢
      mupd β d E E P := by
  unfold mupd mupdFancy historyTInterp
  iintro H %h %n %σ %tp ⟨HI, TI⟩
  imod H $$ %h %n %σ %tp HI TI with H
  imodintro
  iapply mupdBase_read
  iintro %g %i %Ω %W %FW %tc %crashed MI
  icases H $$ %g %i %Ω %W %FW %tc %crashed MI with ⟨MI, H⟩
  iframe MI
  imod H with ⟨HI, TI, HP⟩
  imodintro
  iframe HP
  iframe HI
  iexact TI

/-- A model update that reads the history and the model, at any view, and updates the
interpretation of the temporal layer. -/
theorem mupd_read :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      historyInterp h n σ tp -∗ regStateFull β d -∗
        modelInterp g v Ω W FW n tc crashed -∗ modelInterp g v Ω W FW n tc crashed ∗
          fupd β d E E iprop(historyInterp h n σ tp ∗ regStateFull β d ∗ P)) ⊢
      mupd β d E E P := by
  iintro H
  iapply mupd_read_fupd
  iintro %h %n %σ %tp HI TI
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hclose %g %i %Ω %W %FW %tc %crashed MI
  icases H $$ %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI with ⟨MI, H⟩
  iframe MI
  imod Hclose with -
  iexact H

/-- `mupd_read_fupd` at the registry state, the base of the registry kept. -/
theorem mupd_read_reg_fupd :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      historyInterp h n σ tp -∗ regState β d -∗
        fupd β d E ∅ iprop(∀ (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
          (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
          modelInterp g v Ω W FW n tc crashed -∗ modelInterp g v Ω W FW n tc crashed ∗
            fupd β d ∅ E iprop(historyInterp h n σ tp ∗ regState β d ∗ P))) ⊢
      mupd β d E E P := by
  refine Entails.trans ?_ mupd_read_fupd
  unfold regStateFull
  iintro H %h %n %σ %tp HI ⟨TI, HB⟩
  imod H $$ %h %n %σ %tp HI TI with H
  imodintro
  iintro %g %i %Ω %W %FW %tc %crashed MI
  icases H $$ %g %i %Ω %W %FW %tc %crashed MI with ⟨MI, H⟩
  iframe MI
  imod H with ⟨HI, TI, HP⟩
  imodintro
  iframe HI TI HB HP

/-- `mupd_read` at the registry state, the base of the registry kept. -/
theorem mupd_read_reg :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      historyInterp h n σ tp -∗ regState β d -∗ modelInterp g v Ω W FW n tc crashed -∗
        modelInterp g v Ω W FW n tc crashed ∗
          fupd β d E E iprop(historyInterp h n σ tp ∗ regState β d ∗ P)) ⊢
      mupd β d E E P := by
  refine Entails.trans ?_ mupd_read
  unfold regStateFull
  iintro H %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI ⟨TI, HB⟩ MI
  icases H $$ %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI with ⟨MI, H⟩
  iframe MI
  imod H with ⟨HI, TI, HP⟩
  imodintro
  iframe HI TI HB HP

/-! ## Proof-mode instances -/

/-- `imod` on a basic update in a model-update goal. -/
instance elimModal_bupd_mupd (p : Bool) {io} (E₁ E₂ : NSet Name) (P Q : iProp B GF) :
    ElimModal True p io false iprop(|==> P) P (mupd β d E₁ E₂ Q) (mupd β d E₁ E₂ Q) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans
    (bupd_fupd (E := E₁)))).trans <| fupd_wand_right.trans fupd_mupd_elim

/-- `imod` on a masked update in a model-update goal from its starting mask. -/
instance elimModal_fupd_mupd (p : Bool) {io} (E₁ E₂ E₃ : NSet Name) (P Q : iProp B GF) :
    ElimModal True p io false (fupd β d E₁ E₂ P) P (mupd β d E₁ E₃ Q) (mupd β d E₂ E₃ Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_wand_right.trans <| (fupd_mupd E₁ E₂ _).trans mupd_trans

/-- `imod` on a model update in a model-update goal from its starting mask. -/
instance elimModal_mupd (p : Bool) {io} (E₁ E₂ E₃ : NSet Name) (P Q : iProp B GF) :
    ElimModal True p io false (mupd β d E₁ E₂ P) P (mupd β d E₁ E₃ Q) (mupd β d E₂ E₃ Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_wand_right.trans mupd_trans

/-- `ihave`/`ispecialize` with a `>` pattern on a masked update at one mask. -/
instance addModal_fupd_mupd (E₁ E₂ : NSet Name) (P Q : iProp B GF) :
    AddModal (fupd β d E₁ E₁ P) P (mupd β d E₁ E₂ Q) where
  add_modal := (sep_mono_left (fupd_mupd E₁ E₁ P)).trans (sep_comm.1.trans mupd_bind')

/-- `ihave`/`ispecialize` with a `>` pattern on a model update at one mask. -/
instance addModal_mupd (E₁ E₂ : NSet Name) (P Q : iProp B GF) :
    AddModal (mupd β d E₁ E₁ P) P (mupd β d E₁ E₂ Q) where
  add_modal := sep_comm.1.trans mupd_bind'

/-- `iexact`/`iassumption` into a model-update goal at one mask. -/
instance fromAssumption_mupd (E : NSet Name) (p : Bool) {ioP} (P Q : iProp B GF)
    [h : FromAssumption p ioP P (fupd β d E E Q)] : FromAssumption p ioP P (mupd β d E E Q) where
  from_assumption := h.from_assumption.trans (fupd_mupd E E Q)

/-- `ipureintro` in a model-update goal at one mask. -/
instance fromPure_mupd (E : NSet Name) (a : Bool) {io} (P : iProp B GF) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a (mupd β d E E P) io φ where
  from_pure := h.from_pure.trans mupd_intro

/-- `ispecialize` of a wand under a model update at one mask, with an argument under the same
update: the two updates run in turn. -/
instance intoWand_mupd (E : NSet Name) (p q : Bool) {m} (R P Q : iProp B GF)
    [h : IntoWand false false R m P Q] :
    IntoWand p q (mupd β d E E R) m (mupd β d E E P) (mupd β d E E Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono (mupd_mono h.into_wand) intuitionisticallyIf_elim).trans <|
      mupd_sep.trans (mupd_mono wand_elim_left)

/-- `ispecialize` of a wand under a model update, with an argument outside it: the conclusion
stays under the update. -/
instance intoWand_mupd_persistent (E₁ E₂ : NSet Name) (p q : Bool) {m} (R P Q : iProp B GF)
    [h : IntoWand false q R m P Q] :
    IntoWand p q (mupd β d E₁ E₂ R) m P (mupd β d E₁ E₂ Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono_left (mupd_mono h.into_wand)).trans <|
      mupd_frame_right.trans (mupd_mono wand_elim_left)

-- The slot of the mode `s`, an input, fixes the bound, the decoder and the masks; the check of
-- the order of synthesis does not see it, as for the package's `intoWand_fupd_args`.
set_option synthInstance.checkSynthOrder false in
/-- `iapply HΦ` with `HΦ : P -∗ Φ v` in the goal `mupd β d E₁ E₂ (Φ v)` leaves the model update
of `P`. -/
instance (priority := low) intoWand_mupd_args (E₁ E₂ : NSet Name) (p q : Bool)
    (s : WandMode.Side) (R P Q : iProp B GF) [h : IntoWand p false R (.matching s) P Q] :
    IntoWand p q R (.matching s) (mupd β d E₁ E₂ P) (mupd β d E₁ E₂ Q) where
  into_wand := wand_intro_left <|
    (sep_mono intuitionisticallyIf_elim h.into_wand).trans mupd_wand_right

/-- `isplit` in a model-update goal at one mask (the updates run in turn). -/
instance fromSep_mupd (E : NSet Name) (P Q₁ Q₂ : iProp B GF) [h : FromSep P Q₁ Q₂] :
    FromSep (mupd β d E E P) (mupd β d E E Q₁) (mupd β d E E Q₂) where
  from_sep := mupd_sep.trans (mupd_mono h.from_sep)

/-- `ileft`/`iright` in a model-update goal. -/
instance fromOr_mupd (E₁ E₂ : NSet Name) (P Q₁ Q₂ : iProp B GF) [h : FromOr P Q₁ Q₂] :
    FromOr (mupd β d E₁ E₂ P) (mupd β d E₁ E₂ Q₁) (mupd β d E₁ E₂ Q₂) where
  from_or := or_elim (mupd_mono (or_intro_l.trans h.from_or))
    (mupd_mono (or_intro_r.trans h.from_or))

/-- `iexists` in a model-update goal. -/
instance fromExists_mupd (E₁ E₂ : NSet Name) {α : Sort _} (P : iProp B GF) (Φ : α → iProp B GF)
    [h : FromExists P Φ] : FromExists (mupd β d E₁ E₂ P) (fun a => mupd β d E₁ E₂ (Φ a)) where
  from_exists := exists_elim fun a => mupd_mono ((exists_intro a).trans h.from_exists)

/-- `imodintro` on a model update at one mask. -/
instance fromModal_mupd (E : NSet Name) {io} (P : iProp B GF) :
    FromModal io modality_id True (mupd β d E E P) (mupd β d E E P) P where
  from_modal _ := mupd_intro

/-- `imodintro` on a mask-changing model update fails, with the advice to change the mask
first. Below `fromModal_mupd`, which applies at one mask. -/
instance (priority := low) fromModal_mupd_wrongMask (E₁ E₂ : NSet Name) {io} (P : iProp B GF) :
    FromModal io modality_id
      (PMError "Only non-mask-changing model updates can be introduced directly. \
        Use `mupd_mask_mono` or a mask-changing masked update to change the mask.")
      (mupd β d E₁ E₂ P) (mupd β d E₁ E₂ P) P where
  from_modal h := by cases h

/-- `iframe` in the body of a model-update goal. -/
@[ipm_backtrack]
instance frame_mupd (p : Bool) (E₁ E₂ : NSet Name) (R P Q : iProp B GF) [h : Frame p R P Q] :
    Frame p R (mupd β d E₁ E₂ P) (mupd β d E₁ E₂ Q) where
  frame := mupd_frame_left.trans (mupd_mono h.frame)

end ModelUpdate

end Lantana
