module

public import NoStepIndex.Model.Inv.WSat

/-! # Masked updates without a later

The masked update `fupd S d E₁ E₂ P` over the domain `S` at the decoder `d`: given world
satisfaction and the enabled tokens of the mask `E₁`, a basic update yields world satisfaction,
the enabled tokens of `E₂`, and `P`
(`docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`, §4, `FU_b^{E,E'}`).
There is no except-zero modality: there is no later.

The laws are those of Iris's fancy update (`fupd_intro`, `fupd_mono`, `fupd_trans`,
`fupd_frame_right`, `fupd_mask_subset`, `fupd_mask_frame_right`, …), and in addition
`fupd_lift`: an update over a domain `S` is an update over any disjoint enlargement `S ∪ T`, with
any disjoint mask `F` framed (note 1, §4, "Lifting a lower masked update"); so an update over a
domain is one over any larger domain (`fupd_mono_domain`). An update over `S` reads its decoder
only at the labels admitted by the names of `S` (`fupd_congr_on`).

Proof-mode support: `imod` eliminates a masked update (or a basic update) in a masked-update goal
of the same domain and decoder, and `imodintro` introduces a non-mask-changing masked update. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]

/-- The masked update over the domain `S` at the decoder `d`, from the mask `E₁` to the mask
`E₂`. -/
def fupd (S : NSet Nm) (d : K → PROP) (E₁ E₂ : NSet Nm) (P : PROP) : PROP :=
  iprop(wsat S d ∗ ownE E₁ -∗ |==> (wsat S d ∗ ownE E₂ ∗ P))

section ownE

omit [BIAffine PROP]

/-- Split a mask along a subset. -/
theorem ownE_diff_sep {E₁ E₂ : NSet Nm} (h : NSet.Subset E₂ E₁) :
    ownE (PROP := PROP) E₁ ⊣⊢ ownE (NSet.diff E₁ E₂) ∗ ownE E₂ := by
  conv => lhs; rw [← NSet.diff_union_of_subset h]
  exact ownE_union NSet.disjoint_diff_left

end ownE

variable {S : NSet Nm} {d : K → PROP}

section laws

variable {E E₁ E₂ E₃ : NSet Nm} {P Q R : PROP}

omit [BIAffine PROP]

/-- A basic update is a masked update with an unchanged mask. -/
theorem bupd_fupd : (|==> P) ⊢ fupd S d E E P := by
  unfold fupd
  iintro HP ⟨Hw, HE⟩
  imod HP
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE]
  · iexact HE
  · iexact HP

/-- Introduction with an unchanged mask. -/
theorem fupd_intro : P ⊢ fupd S d E E P :=
  BIUpdate.intro.trans bupd_fupd

/-- Monotonicity in the postcondition. -/
theorem fupd_mono (h : P ⊢ Q) : fupd S d E₁ E₂ P ⊢ fupd S d E₁ E₂ Q :=
  wand_mono_right (bupd_mono (sep_mono_right (sep_mono_right h)))

/-- Composition: an update from `E₁` to `E₂` followed by one from `E₂` to `E₃`. -/
theorem fupd_trans : fupd S d E₁ E₂ (fupd S d E₂ E₃ P) ⊢ fupd S d E₁ E₃ P := by
  unfold fupd
  iintro H Hw
  imod H $$ Hw with ⟨Hw, HE, H⟩
  iapply H
  isplitl [Hw]
  · iexact Hw
  · iexact HE

/-- Framing a resource on the right through a masked update. -/
theorem fupd_frame_right : fupd S d E₁ E₂ P ∗ R ⊢ fupd S d E₁ E₂ iprop(P ∗ R) := by
  unfold fupd
  iintro ⟨H, HR⟩ Hw
  imod H $$ Hw with ⟨Hw, HE, HP⟩
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE]
  · iexact HE
  isplitl [HP]
  · iexact HP
  · iexact HR

/-- Framing a resource on the left through a masked update. -/
theorem fupd_frame_left : R ∗ fupd S d E₁ E₂ P ⊢ fupd S d E₁ E₂ iprop(R ∗ P) :=
  sep_comm.1.trans <| fupd_frame_right.trans <| fupd_mono sep_comm.1

/-- Applying a wand under a masked update. -/
theorem fupd_wand_right : fupd S d E₁ E₂ P ∗ (P -∗ Q) ⊢ fupd S d E₁ E₂ Q :=
  fupd_frame_right.trans <| fupd_mono wand_elim_right

/-- Applying a wand under a masked update (wand on the left). -/
theorem fupd_wand_left : (P -∗ Q) ∗ fupd S d E₁ E₂ P ⊢ fupd S d E₁ E₂ Q :=
  sep_comm.1.trans fupd_wand_right

/-- Elimination: continue a masked update with an entailment into another one. -/
theorem fupd_elim (h : Q ⊢ fupd S d E₂ E₃ P) : fupd S d E₁ E₂ Q ⊢ fupd S d E₁ E₃ P :=
  (fupd_mono h).trans fupd_trans

/-- Idempotence with an unchanged mask. -/
theorem fupd_idem : fupd S d E E (fupd S d E E P) ⊣⊢ fupd S d E E P :=
  ⟨fupd_trans, fupd_intro⟩

/-- Two updates with the same unchanged mask run in sequence. -/
theorem fupd_sep : fupd S d E E P ∗ fupd S d E E Q ⊢ fupd S d E E iprop(P ∗ Q) :=
  fupd_frame_left.trans <| (fupd_mono fupd_frame_right).trans fupd_trans

/-- A disjunction of updates is an update of the disjunction. -/
theorem fupd_or : fupd S d E₁ E₂ P ∨ fupd S d E₁ E₂ Q ⊢ fupd S d E₁ E₂ iprop(P ∨ Q) :=
  or_elim (fupd_mono or_intro_l) (fupd_mono or_intro_r)

/-- An existential of updates is an update of the existential. -/
theorem fupd_exists {A : Sort _} {Φ : A → PROP} :
    (∃ a, fupd S d E₁ E₂ (Φ a)) ⊢ fupd S d E₁ E₂ iprop(∃ a, Φ a) :=
  exists_elim fun a => fupd_mono (exists_intro a)

/-- Mask-changing introduction: for `E₂ ⊆ E₁`, `P` gives an update from `E₁` to `E₂` that
yields an update back from `E₂` to `E₁` giving `P`. -/
theorem fupd_mask_intro_subset (h : NSet.Subset E₂ E₁) :
    P ⊢ fupd S d E₁ E₂ (fupd S d E₂ E₁ P) := by
  unfold fupd
  iintro HP ⟨Hw, HE⟩
  icases (ownE_diff_sep h).1 $$ HE with ⟨HF, HE⟩
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE]
  · iexact HE
  iintro ⟨Hw, HE⟩
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE HF]
  · iapply (ownE_diff_sep h).2
    isplitl [HF]
    · iexact HF
    · iexact HE
  · iexact HP

/-- For `E₂ ⊆ E₁`, shrink the mask from `E₁` to `E₂`, obtaining the update that restores it. -/
theorem fupd_mask_subset (h : NSet.Subset E₂ E₁) : ⊢ fupd S d E₁ E₂ (fupd S d E₂ E₁ emp) :=
  fupd_mask_intro_subset h

/-- Framing a mask: an update from `E₁` to `E₂` is an update from `E₁ ∪ F` to `E₂ ∪ F` for any
`F` disjoint from `E₁`. (Disjointness of `E₂` and `F` follows from the tokens.) -/
theorem fupd_mask_frame_right {F : NSet Nm} (hF : NSet.Disjoint E₁ F) :
    fupd S d E₁ E₂ P ⊢ fupd S d (NSet.union E₁ F) (NSet.union E₂ F) P := by
  unfold fupd
  iintro H ⟨Hw, HE⟩
  icases (ownE_union hF).1 $$ HE with ⟨HE, HF⟩
  imod H $$ [Hw HE] with ⟨Hw, HE, HP⟩
  · isplitl [Hw]
    · iexact Hw
    · iexact HE
  ihave %hF₂ : ⌜NSet.Disjoint E₂ F⌝ $$ [HE HF]
  · iapply ownE_disjoint
    isplitl [HE]
    · iexact HE
    · iexact HF
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE HF]
  · iapply (ownE_union hF₂).2
    isplitl [HE]
    · iexact HE
    · iexact HF
  · iexact HP

end laws

section lift

variable {E₁ E₂ : NSet Nm} {P : PROP}

/-- Lifting a lower masked update (note 1, §4): an update over the domain `S` is an update over
the larger domain `S ∪ T`, for `T` disjoint from `S`, with a disjoint mask `F` framed.
(Disjointness of `E₂` and `F` follows from the tokens.) -/
theorem fupd_lift {T F : NSet Nm} (hST : NSet.Disjoint S T) (hF : NSet.Disjoint E₁ F) :
    fupd S d E₁ E₂ P ⊢ fupd (NSet.union S T) d (NSet.union E₁ F) (NSet.union E₂ F) P := by
  unfold fupd
  iintro H ⟨Hw, HE⟩
  icases (wsat_union hST).1 $$ Hw with ⟨HwS, HwT⟩
  icases (ownE_union hF).1 $$ HE with ⟨HE, HF⟩
  imod H $$ [HwS HE] with ⟨HwS, HE, HP⟩
  · isplitl [HwS]
    · iexact HwS
    · iexact HE
  ihave %hF₂ : ⌜NSet.Disjoint E₂ F⌝ $$ [HE HF]
  · iapply ownE_disjoint
    isplitl [HE]
    · iexact HE
    · iexact HF
  imodintro
  isplitl [HwS HwT]
  · iapply (wsat_union hST).2
    isplitl [HwS]
    · iexact HwS
    · iexact HwT
  isplitl [HE HF]
  · iapply (ownE_union hF₂).2
    isplitl [HE]
    · iexact HE
    · iexact HF
  · iexact HP

/-- Lifting along the domain alone, with the masks unchanged. -/
theorem fupd_lift_domain {T : NSet Nm} (hST : NSet.Disjoint S T) :
    fupd S d E₁ E₂ P ⊢ fupd (NSet.union S T) d E₁ E₂ P := by
  have h := fupd_lift (d := d) (E₁ := E₁) (E₂ := E₂) (P := P) hST (NSet.disjoint_empty E₁)
  rwa [NSet.union_empty, NSet.union_empty] at h

/-- `fupd_lift` with the lifted masks given up to equality. -/
theorem fupd_lift_eq {S T F E₁ E₂ E₁' E₂' : NSet Nm} {d : K → PROP} {P : PROP}
    (hST : NSet.Disjoint S T) (hF : NSet.Disjoint E₁ F) (h₁ : NSet.union E₁ F = E₁')
    (h₂ : NSet.union E₂ F = E₂') :
    fupd S d E₁ E₂ P ⊢ fupd (NSet.union S T) d E₁' E₂' P :=
  h₁ ▸ h₂ ▸ fupd_lift hST hF

variable {S' : NSet Nm} in
/-- A masked update over a domain is one over any larger domain. -/
theorem fupd_mono_domain {E₁ E₂ : NSet Nm} {P : PROP} (h : NSet.Subset S S') :
    fupd S d E₁ E₂ P ⊢ fupd S' d E₁ E₂ P := by
  have := fupd_lift_domain (d := d) (E₁ := E₁) (E₂ := E₂) (P := P) (T := NSet.diff S' S)
    NSet.disjoint_diff_right
  rwa [NSet.union_diff_of_subset h] at this

end lift

section locality

omit [BIAffine PROP]

variable {d' : K → PROP} {E₁ E₂ : NSet Nm} {P : PROP}

/-- A masked update over `S` depends on the decoder only at the labels admitted by the names of
`S` (the locality of the decoder, `wsat_congr_on`). -/
theorem fupd_congr_on (h : DecAgree S d d') : fupd S d E₁ E₂ P ⊣⊢ fupd S d' E₁ E₂ P :=
  wand_congr (sep_congr_left (wsat_congr_on h))
    ⟨bupd_mono (sep_mono_left (wsat_congr_on h).1), bupd_mono (sep_mono_left (wsat_congr_on h).2)⟩

end locality

/-! ## Proof-mode instances -/

section ProofMode

omit [BIAffine PROP]

variable {E E₁ E₂ E₃ : NSet Nm}

/-- `imod` on a masked update in a masked-update goal of the same domain and decoder: the goal's
starting mask must be the hypothesis's starting mask, and becomes its final mask. -/
instance (priority := high) elimModal_fupd_fupd (p : Bool) (io : InOut) (P Q : PROP) :
    ElimModal True p io false (fupd S d E₁ E₂ P) P (fupd S d E₁ E₃ Q) (fupd S d E₂ E₃ Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

/-- `imod` on a basic update in a masked-update goal. -/
instance elimModal_bupd_fupd (p : Bool) (io : InOut) (P Q : PROP) :
    ElimModal True p io false iprop(|==> P) P (fupd S d E₁ E₂ Q) (fupd S d E₁ E₂ Q) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

/-- `imodintro` on a masked update with an unchanged mask. -/
instance fromModal_fupd (io : InOut) (P : PROP) :
    FromModal io modality_id True (fupd S d E E P) (fupd S d E E P) P where
  from_modal _ := by simp [modality_id]; exact fupd_intro

/-- `ihave`/`ispecialize` with a `>` pattern in a masked-update goal. -/
instance addModal_fupd (P Q : PROP) :
    AddModal (fupd S d E₁ E₁ P) P (fupd S d E₁ E₂ Q) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

/-- `iexact`/`iassumption` into a masked-update goal with an unchanged mask. -/
instance fromAssumption_fupd (p : Bool) (ioP : InOut) (P Q : PROP)
    [h : FromAssumption p ioP P iprop(|==> Q)] : FromAssumption p ioP P (fupd S d E E Q) where
  from_assumption := h.from_assumption.trans bupd_fupd

/-- `ipureintro` in a masked-update goal with an unchanged mask. -/
instance fromPure_fupd (a : Bool) (io : InOut) (P : PROP) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a (fupd S d E₁ E₁ P) io φ where
  from_pure := h.from_pure.trans fupd_intro

/-- `isplit` in a masked-update goal with an unchanged mask (the updates run in turn). -/
instance fromSep_fupd (P Q₁ Q₂ : PROP) [h : FromSep P Q₁ Q₂] :
    FromSep (fupd S d E E P) (fupd S d E E Q₁) (fupd S d E E Q₂) where
  from_sep := fupd_sep.trans (fupd_mono h.from_sep)

/-- `ileft`/`iright` in a masked-update goal. -/
instance fromOr_fupd (P Q₁ Q₂ : PROP) [h : FromOr P Q₁ Q₂] :
    FromOr (fupd S d E₁ E₂ P) (fupd S d E₁ E₂ Q₁) (fupd S d E₁ E₂ Q₂) where
  from_or := fupd_or.trans (fupd_mono h.from_or)

/-- `iexists` in a masked-update goal. -/
instance fromExists_fupd {A : Sort _} (P : PROP) (Φ : A → PROP) [h : FromExists P Φ] :
    FromExists (fupd S d E₁ E₂ P) (fun a => fupd S d E₁ E₂ (Φ a)) where
  from_exists := fupd_exists.trans (fupd_mono h.from_exists)

end ProofMode

/-! ## Derived mask laws -/

section derived

omit [BIAffine PROP]

variable {E E₁ E₂ : NSet Nm} {P : PROP}

/-- Mask-changing introduction in wand form: for `E₂ ⊆ E₁`, to update from `E₁` to `E₂` to
`P`, it suffices to prove `P` from the update that restores `E₁`. -/
theorem fupd_mask_intro (h : NSet.Subset E₂ E₁) :
    (fupd S d E₂ E₁ emp -∗ P) ⊢ fupd S d E₁ E₂ P := by
  iintro H
  imod fupd_mask_subset (S := S) (d := d) h with Hclose
  imodintro
  iapply H
  iexact Hclose

/-- Weakening the mask of a non-mask-changing update. -/
theorem fupd_mask_mono (h : NSet.Subset E₁ E₂) : fupd S d E₁ E₁ P ⊢ fupd S d E₂ E₂ P := by
  iintro H
  imod fupd_mask_subset (S := S) (d := d) h with Hclose
  imod H
  imod Hclose
  imodintro
  iexact H

end derived

end NoStepIndex

end
