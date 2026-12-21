/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import NoStepIndex.Model.Inv.FUpd

/-! # More laws of the masked update

The laws and proof-mode instances of the package's masked update `fupd β d E₁ E₂ P`
(`NoStepIndex/Model/Inv/FUpd.lean`) that Lantana's proofs use and that file does not state, under
its binders and names and in its namespace: a mask-changing update introduced with the update
that closes it (`fupd_mask_intro`), a mask framed around an update (`fupd_mask_frame_right`), the
update at one mask as a homomorphism of `∗` (`bigSepL_fupd`), and the instances of the proof mode
for wands, conjunctions and universal quantifiers under an update, and for `imod` and `imodintro`
at a mask that does not fit, which fail with a message that says what to do. The last section
makes the names that the package shares with Iris-Lean the package's inside `Lantana`.

## Main statements
`fupd_mask_intro`, `fupd_mask_frame_right`, `bigSepL_fupd`, `elimModal_fupd_fupd_wrongMask` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

variable {β : Bound I} {d : Label I B GF U → IProp I B GF}

/-! ## Laws -/

section laws

variable {E₁ E₂ Ef : NSet Name} {P Q : IProp I B GF}

theorem fupd_wand_right : fupd β d E₁ E₂ P ∗ (P -∗ Q) ⊢ fupd β d E₁ E₂ Q :=
  fupd_frame_right.trans (fupd_mono wand_elim_right)

theorem fupd_and : fupd β d E₁ E₂ iprop(P ∧ Q) ⊢ iprop(fupd β d E₁ E₂ P ∧ fupd β d E₁ E₂ Q) :=
  and_intro (fupd_mono and_elim_l) (fupd_mono and_elim_r)

theorem fupd_forall {A : Sort _} {Φ : A → IProp I B GF} :
    fupd β d E₁ E₂ iprop(∀ a, Φ a) ⊢ iprop(∀ a, fupd β d E₁ E₂ (Φ a)) :=
  forall_intro fun a => fupd_mono (forall_elim a)

/-- A mask-changing update, introduced with the update that changes the mask back. -/
theorem fupd_mask_intro (h : E₂ ⊆ E₁) : (fupd β d E₂ E₁ emp -∗ P) ⊢ fupd β d E₁ E₂ P :=
  emp_sep.2.trans <| (sep_mono_left (fupd_mask_subset h)).trans <|
    fupd_frame_right.trans (fupd_mono wand_elim_right)

/-- An update from `E₁` to `E₂` is one from `E₁ ∪ Ef` to `E₂ ∪ Ef` for a mask `Ef` apart from
`E₁`: the tokens of `Ef` are kept aside, and are apart from `E₂` after the update. -/
theorem fupd_mask_frame_right (h : E₁ ## Ef) :
    fupd β d E₁ E₂ P ⊢ fupd β d (E₁ ∪ Ef) (E₂ ∪ Ef) P := by
  have hu : (ownE E₂ ∗ ownE Ef : IProp I B GF) ⊢ ownE (E₂ ∪ Ef) :=
    (and_intro ownE_disjoint .rfl).trans (pure_elim_left fun hd => (ownE_union hd).2)
  unfold fupd
  iintro H ⟨Hw, HE⟩
  icases (ownE_union h).1 $$ HE with ⟨HE, HEf⟩
  imod H $$ [$Hw $HE] with ⟨Hw, HE, HP⟩
  ihave HE := hu $$ [$HE $HEf]
  imodintro
  iframe

end laws

/-! ## Big separating conjunctions -/

section BigOp

/-- The update at one mask is a monoid homomorphism for `∗`. -/
instance fupd_sep_homomorphism (E : NSet Name) :
    Algebra.MonoidHomomorphism (M₁ := IProp I B GF) sep sep emp emp (flip Entails)
      (fupd β d E E) where
  rel_refl := .rfl
  rel_trans := flip .trans
  op_proper := sep_mono
  map_ne := ⟨fun _ _ _ h => BI.wand_ne.ne .rfl
    (BIUpdate.bupd_ne.ne (BI.sep_ne.ne .rfl (BI.sep_ne.ne .rfl h)))⟩
  map_op := fupd_sep
  map_unit := fupd_intro

theorem bigSepL_fupd {A : Type _} {E : NSet Name} (Φ : Nat → A → IProp I B GF) (l : List A) :
    ([∗list] k↦x ∈ l, fupd β d E E (Φ k x)) ⊢ fupd β d E E iprop([∗list] k↦x ∈ l, Φ k x) :=
  Algebra.BigOpL.bigOpL_hom (R := flip Entails) Φ l

end BigOp

/-! ## Proof-mode instances -/

section ProofMode

variable {E E₀ E₁ E₂ E₃ : NSet Name}

/-- `imod` on a masked update whose starting mask is not the goal's fails, with the advice to
change the goal's mask first. Below the instances that apply. -/
instance (priority := low) elimModal_fupd_fupd_wrongMask {β' : Bound I} (p : Bool) (io : InOut)
    (P Q : IProp I B GF) :
    ElimModal (PMError "Goal and eliminated modality must have the same mask. \
      Use `fupd_mask_subset` to adjust the goal mask before using `imod`.")
      p io false (fupd β d E₁ E₂ P) iprop(False) (fupd β' d E₀ E₃ Q) iprop(False) where
  elim_modal h := by cases h

/-- `imodintro` on a mask-changing update fails, with the advice to introduce it by
`fupd_mask_intro`. Below `fromModal_fupd`, which applies at an unchanged mask. -/
instance (priority := low) fromModal_fupd_wrongMask (io : InOut) (P : IProp I B GF) :
    FromModal io modality_id (PMError "Only non-mask-changing update modalities can be \
      introduced directly. Use `fupd_mask_intro` to introduce a mask-changing update.")
      (fupd β d E₁ E₂ P) (fupd β d E₁ E₂ P) P where
  from_modal h := by cases h

/-- `ispecialize` of a wand under an update at one mask, with an argument under the same update:
the two updates run in turn. -/
instance intoWand_fupd (p q : Bool) (m : WandMode) (R P Q : IProp I B GF)
    [h : IntoWand false false R m P Q] :
    IntoWand p q (fupd β d E E R) m (fupd β d E E P) (fupd β d E E Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono (fupd_mono h.into_wand) intuitionisticallyIf_elim).trans <|
      fupd_sep.trans (fupd_mono wand_elim_left)

/-- `ispecialize` of a wand under an update, with an argument outside it: the conclusion stays
under the update. -/
instance intoWand_fupd_persistent (p q : Bool) (m : WandMode) (R P Q : IProp I B GF)
    [h : IntoWand false q R m P Q] :
    IntoWand p q (fupd β d E₁ E₂ R) m P (fupd β d E₁ E₂ Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono_left (fupd_mono h.into_wand)).trans <|
      fupd_frame_right.trans (fupd_mono wand_elim_left)

/-- `icases` of a conjunction under an update: each conjunct under the update. -/
instance intoAnd_fupd (P Q₁ Q₂ : IProp I B GF) [h : IntoAnd false P Q₁ Q₂] :
    IntoAnd false (fupd β d E₁ E₂ P) (fupd β d E₁ E₂ Q₁) (fupd β d E₁ E₂ Q₂) where
  into_and := (fupd_mono h.into_and).trans fupd_and

/-- `ispecialize` of a universal quantifier under an update: the instance under the update. -/
instance intoForall_fupd {A : Sort _} (P : IProp I B GF) (Φ : A → IProp I B GF)
    [h : IntoForall P Φ] :
    IntoForall (fupd β d E₁ E₂ P) (fun a => fupd β d E₁ E₂ (Φ a)) where
  into_forall := (fupd_mono h.into_forall).trans fupd_forall

end ProofMode

end NoStepIndex

/-! ## The names inside `Lantana`

Iris-Lean states laws of its own masked update under the names below, in the namespace `Iris`,
which Lantana's files open beside `NoStepIndex`: a bare name would be ambiguous under `iapply` and
`imod`. Inside the namespace `Lantana` these names are the package's. -/

namespace Lantana

export NoStepIndex (fupd_and fupd_elim fupd_forall fupd_frame_left fupd_frame_right fupd_intro
  fupd_mask_frame_right fupd_mask_intro fupd_mask_mono fupd_mono fupd_or fupd_sep fupd_trans
  fupd_wand_right)

end Lantana

end
