/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.OblForest

/-! # The rules of the model update

The rules of the base model update `|=[n]=>m P` and of the model update `|={E₁,E₂}=>m P`: the
rules of an update modality, the updates around them and their big separating conjunctions,
and their proof-mode instances. All are derived from the core rules of
`Lantana.ProgramLogic.OblForest`.
See `docs/model.md`, §7. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure Ordinals.Ordinal

/-! ## The base model update -/

section Base

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G] {n : Nat}
  {P Q R : PROP}

theorem mupdBase_wand : (P -∗ Q) ⊢ (|=[n]=>m P) -∗ |=[n]=>m Q :=
  (wand_mono_right (mupdBase_intro n Q)).trans (mupdBase_bind n P Q)

theorem mupdBase_mono (h : P ⊢ Q) : (|=[n]=>m P) ⊢ |=[n]=>m Q :=
  wand_entails ((entails_wand h).trans mupdBase_wand)

theorem mupdBase_trans : (|=[n]=>m |=[n]=>m P) ⊢ |=[n]=>m P :=
  wand_entails (wand_rfl.trans (mupdBase_bind n _ P))

theorem mupdBase_frame_right : (|=[n]=>m P) ∗ R ⊢ |=[n]=>m (P ∗ R) := by
  iintro ⟨HP, HR⟩
  iapply mupdBase_wand $$ [HR] HP
  iintro HP
  isplitl [HP]
  · iexact HP
  · iexact HR

theorem fupd_mupdBase : (|={∅}=> P) ⊢ |=[n]=>m P :=
  (fupd_mono (mupdBase_intro n P)).trans (fupd_mupdBase_elim n P)

instance fromModal_mupdBase {io} : FromModal io modality_id True (|=[n]=>m P)
    (|=[n]=>m P) P where
  from_modal _ := mupdBase_intro n P

instance elimModal_mupdBase {p io} :
    ElimModal True p io false (|=[n]=>m P) P (|=[n]=>m Q) (|=[n]=>m Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    sep_comm.mp.trans <| wand_elim_left_trans (mupdBase_bind n P Q)

instance elimModal_fupd_mupdBase {p io} :
    ElimModal True p io false iprop(|={∅}=> P) P (|=[n]=>m Q) (|=[n]=>m Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans (fupd_mupdBase_elim n Q)

end Base

/-! ## The model update -/

section Modality

variable {Expr State Event : Type} {Lv : Type _} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G]
  [TemporalGS_gen Expr State Event Lv G] [StateInterp_gen Expr State Event PROP]
  [TemporalInterp_gen Expr State Event PROP]
variable {E E₁ E₂ E₃ E₄ : CoPset} {P Q R : PROP}

/-- `mupd_bind` with the wand applied. -/
theorem mupd_bind' : (P -∗ |={E₂,E₃}=>m Q) ∗ (|={E₁,E₂}=>m P) ⊢ |={E₁,E₃}=>m Q :=
  (sep_mono_left (mupd_bind E₁ E₂ E₃ P Q)).trans wand_elim_left

theorem mupd_wand : (P -∗ Q) ⊢ (|={E₁,E₂}=>m P) -∗ |={E₁,E₂}=>m Q :=
  (wand_mono_right (fupd_intro.trans (fupd_mupd E₂ E₂ Q))).trans (mupd_bind E₁ E₂ E₂ P Q)

theorem mupd_intro : P ⊢ |={E}=>m P :=
  fupd_intro.trans (fupd_mupd E E P)

theorem mupd_mono (h : P ⊢ Q) : (|={E₁,E₂}=>m P) ⊢ |={E₁,E₂}=>m Q :=
  wand_entails ((entails_wand h).trans mupd_wand)

theorem mupd_trans : (|={E₁,E₂}=>m |={E₂,E₃}=>m P) ⊢ |={E₁,E₃}=>m P :=
  wand_entails (wand_rfl.trans (mupd_bind E₁ E₂ E₃ _ P))

theorem mupd_frame_right : (|={E₁,E₂}=>m P) ∗ R ⊢ |={E₁,E₂}=>m (P ∗ R) :=
  sep_comm.1.trans <| (sep_mono_left (wand_intro (sep_comm.1.trans mupd_intro))).trans mupd_bind'

theorem mupd_frame_left : R ∗ (|={E₁,E₂}=>m Q) ⊢ |={E₁,E₂}=>m (R ∗ Q) :=
  sep_comm.1.trans <| mupd_frame_right.trans (mupd_mono sep_comm.1)

theorem fupd_mupd_elim : (|={E₁}=> |={E₁,E₂}=>m P) ⊢ |={E₁,E₂}=>m P :=
  (fupd_mupd E₁ E₁ _).trans mupd_trans

theorem fupd_mupd_elim_2 : (|={E₁,E₂}=>m |={E₂}=> P) ⊢ |={E₁,E₂}=>m P :=
  (mupd_mono (fupd_mupd E₂ E₂ P)).trans mupd_trans

theorem mupd_fupd_left : (|={E₁,E₂}=> |={E₂}=>m P) ⊢ |={E₁,E₂}=>m P :=
  (fupd_mupd E₁ E₂ _).trans mupd_trans

theorem mupd_fupd_right : (|={E₁}=>m |={E₁,E₂}=> P) ⊢ |={E₁,E₂}=>m P :=
  (mupd_mono (fupd_mupd E₁ E₂ P)).trans mupd_trans

theorem mupd_mask_mono (h : E₁ ⊆ E₂) : (|={E₁}=>m P) ⊢ |={E₂}=>m P := by
  refine (sep_emp.2.trans (sep_mono_right ((fupd_mask_subseteq h).trans
    (fupd_mupd E₂ E₁ _)))).trans ?_
  refine (sep_mono_left (wand_intro ?_)).trans mupd_bind'
  refine (sep_comm.1.trans (sep_mono_left (wand_intro ?_))).trans mupd_bind'
  exact fupd_frame_right.trans <| (fupd_mono emp_sep.1).trans (fupd_mupd E₁ E₂ P)

/-- `mupd_wand` with the wand applied. -/
theorem mupd_wand_left : (P -∗ Q) ∗ (|={E₁,E₂}=>m P) ⊢ |={E₁,E₂}=>m Q :=
  mupd_frame_left.trans (mupd_mono wand_elim_left)

theorem mupd_wand_right : (|={E₁,E₂}=>m P) ∗ (P -∗ Q) ⊢ |={E₁,E₂}=>m Q :=
  mupd_frame_right.trans (mupd_mono wand_elim_right)

theorem mupd_sep : (|={E}=>m P) ∗ (|={E}=>m Q) ⊢ |={E}=>m (P ∗ Q) :=
  mupd_frame_right.trans <| (mupd_mono mupd_frame_left).trans mupd_trans

theorem mupd_idem : (|={E}=>m |={E}=>m P) ⊣⊢ |={E}=>m P :=
  ⟨mupd_trans, mupd_intro⟩

/-- The model update `|={E₁,E₂}=>m P` applied to the history interpretation. -/
theorem mupd_elim {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State}
    {tp : ThreadPool Expr} :
    (|={E₁,E₂}=>m P) ⊢ historyTInterp h n σ tp -∗
      |={E₁,∅}=> |=[n]=>m |={∅,E₂}=> (historyTInterp h n σ tp ∗ P) := by
  unfold mupd mupdFancy
  iintro H Hσ
  iapply H $$ %h %n %σ %tp Hσ

/-- A model update from a base update at the current position that is handed the state
interpretation and returns it at the same state, events and pool. -/
theorem mupd_of_stateInterp :
    (∀ (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      stateInterp σ es tp ={E₁,∅}=∗ |=[n]=>m |={∅,E₂}=> stateInterp σ es tp ∗ P) ⊢
      |={E₁,E₂}=>m P := by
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

theorem bigSepL_mupd {A : Type _} (Φ : Nat → A → PROP) (E : CoPset) (l : List A) :
    ([∗list] k ↦ x ∈ l, |={E}=>m Φ k x) ⊢ |={E}=>m ([∗list] k ↦ x ∈ l, Φ k x) :=
  match l with
  | [] => mupd_intro
  | _ :: l => (sep_mono_right (bigSepL_mupd (fun k => Φ (k + 1)) E l)).trans mupd_sep

theorem bigSepM_mupd {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K]
    (Φ : K → V → PROP) (E : CoPset) (m : M V) :
    ([∗map] k ↦ x ∈ m, |={E}=>m Φ k x) ⊢ |={E}=>m ([∗map] k ↦ x ∈ m, Φ k x) := by
  simp only [bigSepM, Algebra.BigOpM.bigOpM_toList_eq]
  exact bigSepL_mupd _ E _

theorem bigSepS_mupd {A S : Type _} [LawfulFiniteSet S A] (Φ : A → PROP) (E : CoPset)
    (X : S) :
    ([∗set] x ∈ X, |={E}=>m Φ x) ⊢ |={E}=>m ([∗set] x ∈ X, Φ x) := by
  unfold bigSepS Algebra.bigOpS
  exact bigSepL_mupd _ E _

theorem bigSepMS_mupd {A MS : Type _} [LawfulFiniteMultiSet MS A] (Φ : A → PROP)
    (E : CoPset) (X : MS) :
    ([∗mset] x ∈ X, |={E}=>m Φ x) ⊢ |={E}=>m ([∗mset] x ∈ X, Φ x) := by
  unfold bigSepMS Algebra.bigOpMS
  exact bigSepL_mupd _ E _

/-! ### Fancy updates around the model update -/

theorem mupd_fupd_acc : (|={E₁,E₂}=> |={E₂,E₃}=>m |={E₃,E₄}=> P) ⊢ |={E₁,E₄}=>m P :=
  (fupd_mono ((mupd_mono (fupd_mupd E₃ E₄ P)).trans mupd_trans)).trans <|
    (fupd_mupd E₁ E₂ _).trans mupd_trans

/-! ### Proof-mode instances -/

instance elimModal_bupd_mupd (p : Bool) {io} (E₁ E₂ : CoPset) (P Q : PROP) :
    ElimModal True p io false iprop(|==> P) P (|={E₁,E₂}=>m Q) (|={E₁,E₂}=>m Q) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans
    (fupd_of_bupd (E := E₁)))).trans <| fupd_wand_right.trans fupd_mupd_elim

instance elimModal_fupd_mupd (p : Bool) {io} (E₁ E₂ E₃ : CoPset) (P Q : PROP) :
    ElimModal True p io false iprop(|={E₁,E₂}=> P) P (|={E₁,E₃}=>m Q) (|={E₂,E₃}=>m Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_wand_right.trans <| (fupd_mupd E₁ E₂ _).trans mupd_trans

instance elimModal_mupd (p : Bool) {io} (E₁ E₂ E₃ : CoPset) (P Q : PROP) :
    ElimModal True p io false (|={E₁,E₂}=>m P) P (|={E₁,E₃}=>m Q) (|={E₂,E₃}=>m Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_wand_right.trans mupd_trans

instance addModal_fupd_mupd (E₁ E₂ : CoPset) (P Q : PROP) :
    AddModal iprop(|={E₁}=> P) P (|={E₁,E₂}=>m Q) where
  add_modal := (sep_mono_left (fupd_mupd E₁ E₁ P)).trans (sep_comm.1.trans mupd_bind')

instance addModal_mupd (E₁ E₂ : CoPset) (P Q : PROP) :
    AddModal (|={E₁}=>m P) P (|={E₁,E₂}=>m Q) where
  add_modal := sep_comm.1.trans mupd_bind'

instance fromAssumption_mupd (E : CoPset) (p : Bool) {ioP} (P Q : PROP)
    [h : FromAssumption p ioP P iprop(|={E}=> Q)] : FromAssumption p ioP P (|={E}=>m Q) where
  from_assumption := h.from_assumption.trans (fupd_mupd E E Q)

instance fromPure_mupd (E : CoPset) (a : Bool) {io} (P : PROP) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a (|={E}=>m P) io φ where
  from_pure := h.from_pure.trans mupd_intro

instance intoWand_mupd (E : CoPset) (p q : Bool) {m} (R P Q : PROP)
    [h : IntoWand false false R m P Q] :
    IntoWand p q (|={E}=>m R) m (|={E}=>m P) (|={E}=>m Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono (mupd_mono h.into_wand) intuitionisticallyIf_elim).trans <|
      mupd_sep.trans (mupd_mono wand_elim_left)

instance intoWand_mupd_persistent (E₁ E₂ : CoPset) (p q : Bool) {m} (R P Q : PROP)
    [h : IntoWand false q R m P Q] :
    IntoWand p q (|={E₁,E₂}=>m R) m P (|={E₁,E₂}=>m Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono_left (mupd_mono h.into_wand)).trans <|
      mupd_frame_right.trans (mupd_mono wand_elim_left)

-- The masks are not determined by the argument and result slots (as for `intoWand_fupd_args`).
set_option synthInstance.checkSynthOrder false in
instance (priority := low) intoWand_mupd_args (E₁ E₂ : CoPset) (p q : Bool) (s : WandMode.Side)
    (R P Q : PROP) [h : IntoWand p false R (.matching s) P Q] :
    IntoWand p q R (.matching s) (|={E₁,E₂}=>m P) (|={E₁,E₂}=>m Q) where
  into_wand := wand_intro_left <|
    (sep_mono intuitionisticallyIf_elim h.into_wand).trans mupd_wand_right

instance fromSep_mupd (E : CoPset) (P Q₁ Q₂ : PROP) [h : FromSep P Q₁ Q₂] :
    FromSep (|={E}=>m P) (|={E}=>m Q₁) (|={E}=>m Q₂) where
  from_sep := mupd_sep.trans (mupd_mono h.from_sep)

instance fromOr_mupd (E₁ E₂ : CoPset) (P Q₁ Q₂ : PROP) [h : FromOr P Q₁ Q₂] :
    FromOr (|={E₁,E₂}=>m P) (|={E₁,E₂}=>m Q₁) (|={E₁,E₂}=>m Q₂) where
  from_or := or_elim (mupd_mono (or_intro_l.trans h.from_or))
    (mupd_mono (or_intro_r.trans h.from_or))

instance fromExists_mupd (E₁ E₂ : CoPset) {α : Sort _} (P : PROP) (Φ : α → PROP)
    [h : FromExists P Φ] : FromExists (|={E₁,E₂}=>m P) (fun a => |={E₁,E₂}=>m Φ a) where
  from_exists := exists_elim fun a => mupd_mono ((exists_intro a).trans h.from_exists)

instance fromModal_mupd (E : CoPset) {io} (P : PROP) :
    FromModal io modality_id True (|={E}=>m P) (|={E}=>m P) P where
  from_modal _ := mupd_intro

instance (priority := low) fromModal_mupd_wrongMask (E₁ E₂ : CoPset) {io} (P : PROP) :
    FromModal io modality_id
      (PMError "Only non-mask-changing model updates can be introduced directly.
        Use `mupd_mask_mono` or a mask-changing fancy update to change the mask.")
      (|={E₁,E₂}=>m P) (|={E₁,E₂}=>m P) P where
  from_modal h := by cases h

@[ipm_backtrack]
instance frame_mupd (p : Bool) (E₁ E₂ : CoPset) (R P Q : PROP) [h : Frame p R P Q] :
    Frame p R (|={E₁,E₂}=>m P) (|={E₁,E₂}=>m Q) where
  frame := mupd_frame_left.trans (mupd_mono h.frame)

end Modality

end Lantana
