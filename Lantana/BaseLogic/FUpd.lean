/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Mask.FUpd

/-! # The fancy update

The fancy update `|={E₁,E₂}=> P` at the decoder `DecGS PROP K` of a development
(`Lantana/BaseLogic/Mask/FUpd.lean`), with world satisfaction over every name and `CoPset`
masks. The laws of `Lantana.Mask` under Iris-Lean's names, the pure facts under updates
(`fupd_pure_keep`, …) and soundness (`fupd_soundness`, and from nothing `fupd_soundness_emp_gen`),
also with the decoder chosen after a basic update (`fupd_soundness_emp_dec_late`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex

/-! ## The fancy update -/

export Mask (fupd_eq fupd_of_bupd fupd_intro fupd_mono fupd_trans
  fupd_mask_intro_subseteq fupd_mask_subseteq fupd_mask_frame_right fupd_mask_intro
  fupd_mask_intro_discard fupd_elim fupd_frame_right fupd_frame_left fupd_wand_left
  fupd_wand_right fupd_sep fupd_mask_weaken fupd_idem fupd_or fupd_and fupd_exist fupd_forall
  fupd_mask_mono fupd_mask_frame fupd_trans_frame bigSepL_fupd bigSepM_fupd bigSepS_fupd
  fupd_soundness fupd_soundness_mask fupd_soundness_dec_late fupd_soundness_mask_dec_late)

section FUpd

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K] [D : DecGS PROP K]
  {E E₁ E₂ : CoPset} {P R : PROP}

/-- Unfold the fancy update. -/
theorem fupd_unfold :
    (|={E₁,E₂}=> P) ⊣⊢ (wsat NSet.univ D.dec ∗ Registry.ownE (Mask.names PROP E₁) -∗
      |==> (wsat NSet.univ D.dec ∗ Registry.ownE (Mask.names PROP E₂) ∗ P)) := .rfl

/-! ## Pure facts under fancy updates -/

/-- A pure fact proved by a fancy update from world satisfaction and the tokens of `E`. -/
theorem fupd_pure_elim {φ : Prop} :
    (|={E}=> ⌜φ⌝) ∗ wsat NSet.univ D.dec ∗ Registry.ownE (Mask.names PROP E)
      ⊢@{PROP} ⌜φ⌝ :=
  NoStepIndex.fupd_pure_elim

/-- The hypothetical run: a pure fact proved by a fancy update from `R` holds, and `R` is kept. -/
theorem fupd_pure_keep {φ : Prop} : (R -∗ |={E}=> ⌜φ⌝) ∗ R ⊢ |={E}=> ⌜φ⌝ ∗ R :=
  NoStepIndex.fupd_pure_keep

/-- A family of fancy updates of pure facts is a fancy update of their conjunction. -/
theorem fupd_pure_forall {α : Sort _} {φ : α → Prop} :
    (∀ a, |={E}=> ⌜φ a⌝) ⊢@{PROP} |={E}=> ⌜∀ a, φ a⌝ :=
  NoStepIndex.fupd_pure_forall

/-- The hypothetical runs of a family, from one resource `R`, which is kept. -/
theorem fupd_pure_forall_keep {α : Sort _} {φ : α → Prop} :
    (∀ a, R -∗ |={E}=> ⌜φ a⌝) ∗ R ⊢ |={E}=> ⌜∀ a, φ a⌝ ∗ R :=
  NoStepIndex.fupd_pure_forall_keep

end FUpd

/-- Soundness from nothing, with the decoder chosen late: a pure fact proved under a basic
update that gives a decoder and then a fancy update at it from the full mask is true. -/
theorem fupd_soundness_emp_dec_late (PROP : Type _) {G : GSig} {Nm K : Type _}
    [LogicG PROP G Nm K] [SoundG PROP] {φ : Prop}
    (h : ⊢@{PROP} |==> ∃ D : DecGS PROP K, letI := D; iprop(|={⊤}=> ⌜φ⌝)) : φ :=
  fupd_soundness_dec_late UCMRA.unit_valid (BI.Affine.affine.trans h)

/-- Soundness from nothing, as for a closed program: a pure fact proved under a fancy update
from the full mask is true. -/
theorem fupd_soundness_emp_gen (PROP : Type _) {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K]
    [DecGS PROP K] [SoundG PROP] {φ : Prop} (h : ⊢@{PROP} |={⊤}=> ⌜φ⌝) : φ := by
  refine fupd_soundness_emp_dec_late PROP ?_
  iintro
  imodintro
  iexists inferInstance
  iapply h

export NoStepIndex (bupd_pure)

end Lantana
