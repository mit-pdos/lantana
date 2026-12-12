/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.IProp
public import Lantana.BaseLogic.Mask.CoPset

/-! # The fancy update of the tower, with `CoPset` masks

`InvGS GF` is the invariant state of the world signature `GF`: the registry of invariants, a
component of the ghost state at the ranks (`InvIn GF.F GF.U`), and a stratified interpretation of
the application labels, which gives the decoder of the development (`InvGS.toLabelGS`). Its fancy
update `|={E₁,E₂}=> P` (Iris-Lean's `FUpd`) is `NoStepIndex.fupd` with world satisfaction over
every name, at the names of the masks (`Mask.names`). The laws carry Iris-Lean's names in the
namespace `Mask` (Iris-Lean's need `BIFUpdate`, which has no instance here: its law `except0`
fails without a later), with the proof-mode instances; then soundness. -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex

universe u

/-- The invariant state of a world signature: the registry of invariants in its ghost state, and
a stratified interpretation of the application labels. -/
class InvGS (GF : WorldSig.{u}) where
  /-- The registry of invariants is a component of the ghost state at the ranks. -/
  [invIn : InvIn GF.F GF.U]
  /-- The interpretation of the application labels. -/
  interp : (r : GF.I) → GF.U (Carrier (GRes GF.G) GF.F r) → IProp GF
  /-- The interpretation is stratified. -/
  [stratified : Stratified interp]

attribute [instance_reducible, instance] InvGS.invIn

attribute [instance] InvGS.stratified

section
variable {GF : WorldSig.{u}}

/-- The decoder of the development: the interpretation of the application labels. -/
instance InvGS.toLabelGS [G : InvGS GF] : LabelGS GF.I (GRes GF.G) GF.F GF.U := ⟨G.interp⟩

/-- The fancy update from the mask `E₁` to the mask `E₂`, with world satisfaction over every
name. -/
def InvGS.fupd [G : InvGS GF] (E₁ E₂ : CoPset) (P : IProp GF) : IProp GF :=
  NoStepIndex.fupd NSet.univ (dec G.interp) (Mask.names E₁) (Mask.names E₂) P

/-- The fancy update of `Iris-Lean`'s notation `|={E₁,E₂}=> P`, at the instance of `InvGS`. -/
instance InvGS.toFUpd [InvGS GF] : FUpd (IProp GF) := ⟨InvGS.fupd⟩

end

namespace Mask

variable {GF : WorldSig.{u}} [G : InvGS GF] {E E' E₁ E₂ E₃ Ef : CoPset} {P Q R : IProp GF}

/-! ## The laws -/

theorem fupd_eq :
    iprop(|={E₁,E₂}=> P) = NoStepIndex.fupd NSet.univ (dec G.interp) (names E₁) (names E₂) P :=
  rfl

theorem fupd_of_bupd : (|==> P) ⊢ |={E}=> P := bupd_fupd

theorem fupd_intro : P ⊢ |={E}=> P := NoStepIndex.fupd_intro

theorem fupd_mono (h : P ⊢ Q) : (|={E₁,E₂}=> P) ⊢ |={E₁,E₂}=> Q := NoStepIndex.fupd_mono h

theorem fupd_trans : (|={E₁,E₂}=> |={E₂,E₃}=> P) ⊢ |={E₁,E₃}=> P := NoStepIndex.fupd_trans

theorem fupd_mask_intro_subseteq (h : E₂ ⊆ E₁) : P ⊢ |={E₁,E₂}=> |={E₂,E₁}=> P :=
  NoStepIndex.fupd_mask_intro_subset (names_subset h)

theorem fupd_mask_subseteq (h : E₂ ⊆ E₁) : ⊢@{IProp GF} |={E₁,E₂}=> |={E₂,E₁}=> emp :=
  fupd_mask_intro_subseteq h

theorem fupd_mask_frame_right (h : E₁ ## Ef) :
    (|={E₁,E₂}=> P) ⊢ |={E₁ ∪ Ef,E₂ ∪ Ef}=> P := by
  rw [fupd_eq, fupd_eq, names_union, names_union]
  exact NoStepIndex.fupd_mask_frame_right (names_disjoint h)

theorem fupd_mask_intro (h : E₂ ⊆ E₁) : ((|={E₂,E₁}=> emp) -∗ P) ⊢ |={E₁,E₂}=> P :=
  NoStepIndex.fupd_mask_intro (names_subset h)

theorem fupd_mask_intro_discard (h : E₂ ⊆ E₁) : P ⊢ |={E₁,E₂}=> P :=
  (wand_intro_left sep_elim_right).trans (fupd_mask_intro h)

theorem fupd_elim (h : Q ⊢ |={E₂,E₃}=> P) : (|={E₁,E₂}=> Q) ⊢ |={E₁,E₃}=> P :=
  (fupd_mono h).trans fupd_trans

theorem fupd_frame_right : (|={E₁,E₂}=> P) ∗ Q ⊢ |={E₁,E₂}=> P ∗ Q :=
  NoStepIndex.fupd_frame_right

theorem fupd_frame_left : P ∗ (|={E₁,E₂}=> Q) ⊢ |={E₁,E₂}=> P ∗ Q :=
  NoStepIndex.fupd_frame_left

theorem fupd_wand_left : (P -∗ Q) ∗ (|={E₁,E₂}=> P) ⊢ |={E₁,E₂}=> Q :=
  NoStepIndex.fupd_wand_left

theorem fupd_wand_right : (|={E₁,E₂}=> P) ∗ (P -∗ Q) ⊢ |={E₁,E₂}=> Q :=
  NoStepIndex.fupd_wand_right

theorem fupd_sep : (|={E}=> P) ∗ (|={E}=> Q) ⊢ |={E}=> P ∗ Q := NoStepIndex.fupd_sep

theorem fupd_mask_weaken (E₂ : CoPset) (h : E₂ ⊆ E₁) :
    ((|={E₂,E₁}=> emp) ={E₂,E₃}=∗ P) ⊢ |={E₁,E₃}=> P :=
  emp_sep.2.trans <| (sep_mono_left (fupd_mask_subseteq h)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

theorem fupd_idem : (|={E}=> |={E}=> P) ⊣⊢ |={E}=> P := ⟨fupd_trans, fupd_intro⟩

theorem fupd_or : (|={E₁,E₂}=> P) ∨ (|={E₁,E₂}=> Q) ⊢ |={E₁,E₂}=> P ∨ Q := NoStepIndex.fupd_or

theorem fupd_and : (|={E₁,E₂}=> P ∧ Q) ⊢ (|={E₁,E₂}=> P) ∧ (|={E₁,E₂}=> Q) :=
  and_intro (fupd_mono and_elim_l) (fupd_mono and_elim_r)

theorem fupd_exist {A : Sort _} {Φ : A → IProp GF} :
    (∃ a, |={E₁,E₂}=> Φ a) ⊢ |={E₁,E₂}=> ∃ a, Φ a :=
  NoStepIndex.fupd_exists

theorem fupd_forall {A : Sort _} {Φ : A → IProp GF} :
    (|={E₁,E₂}=> ∀ a, Φ a) ⊢ ∀ a, |={E₁,E₂}=> Φ a :=
  forall_intro fun a => fupd_mono (forall_elim a)

theorem fupd_mask_mono (h : E₁ ⊆ E₂) : (|={E₁}=> P) ⊢ |={E₂}=> P :=
  NoStepIndex.fupd_mask_mono (names_subset h)

theorem fupd_mask_frame (h : E₁ ⊆ E) :
    (|={E₁,E₂}=> |={E₂ ∪ (E \ E₁),E'}=> P) ⊢ |={E,E'}=> P := by
  have := (fupd_mask_frame_right (E₂ := E₂) (P := iprop(|={E₂ ∪ (E \ E₁),E'}=> P))
    (LawfulSet.disjoint_diff_right (s₁ := E₁) (s₂ := E))).trans fupd_trans
  rwa [LawfulSet.subset_union_diff h] at this

theorem fupd_trans_frame : ((Q ={E₂,E₃}=∗ emp) ∗ |={E₁,E₂}=> (Q ∗ P)) ⊢ |={E₁,E₃}=> P :=
  fupd_frame_left.trans <| fupd_elim <| sep_assoc.2.trans <|
    (sep_mono_left (sep_comm.1.trans wand_elim_right)).trans <|
      fupd_frame_right.trans (fupd_mono emp_sep.1)

/-! ## Big separating conjunctions -/

/-- A non-mask-changing fancy update is a monoid homomorphism for `∗`. -/
instance fupd_sep_homomorphism (E : CoPset) :
    Algebra.MonoidHomomorphism (M₁ := IProp GF) sep sep emp emp (flip Entails)
      (FUpd.fupd E E) where
  rel_refl := .rfl
  rel_trans := flip .trans
  op_proper := sep_mono
  map_ne := ⟨by rintro _ _ _ h; exact (h : _ = _) ▸ rfl⟩
  map_op := fupd_sep
  map_unit := fupd_intro

theorem bigSepL_fupd {A : Type _} (E : CoPset) (Φ : Nat → A → IProp GF) (l : List A) :
    ([∗list] k↦x ∈ l, |={E}=> Φ k x) ⊢ |={E}=> [∗list] k↦x ∈ l, Φ k x :=
  Algebra.BigOpL.bigOpL_hom (R := flip Entails) Φ l

theorem bigSepM_fupd {K V : Type _} {M' : Type _ → Type _} [LawfulFiniteMap M' K] (E : CoPset)
    (Φ : K → V → IProp GF) (m : M' V) :
    ([∗map] k↦x ∈ m, |={E}=> Φ k x) ⊢ |={E}=> [∗map] k↦x ∈ m, Φ k x :=
  Algebra.BigOpM.bigOpM_hom (R := flip Entails) Φ m

theorem bigSepS_fupd {S A : Type _} [LawfulFiniteSet S A] (E : CoPset) (Φ : A → IProp GF)
    (X : S) : ([∗set] x ∈ X, |={E}=> Φ x) ⊢ |={E}=> [∗set] x ∈ X, Φ x :=
  Algebra.BigOpS.hom (R := flip Entails) (fupd_sep_homomorphism E) Φ X

/-! ## Proof-mode instances -/

/-- `imod` on a fancy update in a fancy-update goal: the goal's starting mask must be the
hypothesis's starting mask, and becomes its final mask. -/
instance (priority := high) elimModal_fupd_fupd (p : Bool) (io : InOut) (E₁ E₂ E₃ : CoPset)
    (P Q : IProp GF) :
    ElimModal True p io false iprop(|={E₁,E₂}=> P) P iprop(|={E₁,E₃}=> Q)
      iprop(|={E₂,E₃}=> Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

instance (priority := low) elimModal_fupd_fupd_wrongMask (p : Bool) (io : InOut)
    (E₀ E₁ E₂ E₃ : CoPset) (P Q : IProp GF) :
    ElimModal (PMError "Goal and eliminated modality must have the same mask.
      Use `fupd_mask_subseteq` to adjust the goal mask before using `imod`.")
      p io false iprop(|={E₁,E₂}=> P) iprop(False) iprop(|={E₀,E₃}=> Q) iprop(False) where
  elim_modal h := by cases h

instance elimModal_bupd_fupd (p : Bool) (io : InOut) (E₁ E₂ : CoPset) (P Q : IProp GF) :
    ElimModal True p io false iprop(|==> P) P iprop(|={E₁,E₂}=> Q) iprop(|={E₁,E₂}=> Q) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans fupd_of_bupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

instance fromModal_fupd (E : CoPset) (io : InOut) (P : IProp GF) :
    FromModal io modality_id True iprop(|={E}=> P) iprop(|={E}=> P) P where
  from_modal _ := by simp [modality_id]; exact fupd_intro

instance (priority := low) fromModal_fupd_wrongMask (E₁ E₂ : CoPset) (io : InOut)
    (P : IProp GF) :
    FromModal io modality_id (PMError "Only non-mask-changing update modalities can be introduced
      directly. Use `iapply (fupd_mask_intro ...)` to introduce a mask-changing fancy update.")
      iprop(|={E₁,E₂}=> P) iprop(|={E₁,E₂}=> P) P where
  from_modal h := by cases h

instance addModal_fupd (E₁ E₂ : CoPset) (P Q : IProp GF) :
    AddModal iprop(|={E₁}=> P) P iprop(|={E₁,E₂}=> Q) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

instance fromAssumption_fupd (E : CoPset) (p : Bool) (ioP : InOut) (P Q : IProp GF)
    [h : FromAssumption p ioP P iprop(|==> Q)] : FromAssumption p ioP P iprop(|={E}=> Q) where
  from_assumption := h.from_assumption.trans fupd_of_bupd

instance fromPure_fupd (E : CoPset) (a : Bool) {io : InOut} (P : IProp GF) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a iprop(|={E}=> P) io φ where
  from_pure := h.from_pure.trans fupd_intro

instance intoWand_fupd (E : CoPset) (p q : Bool) (m : WandMode) (R P Q : IProp GF)
    [h : IntoWand false false R m P Q] :
    IntoWand p q iprop(|={E}=> R) m iprop(|={E}=> P) iprop(|={E}=> Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono (fupd_mono h.into_wand) intuitionisticallyIf_elim).trans <|
      fupd_sep.trans (fupd_mono wand_elim_left)

instance intoWand_fupd_persistent (E₁ E₂ : CoPset) (p q : Bool) (m : WandMode)
    (R P Q : IProp GF) [h : IntoWand false q R m P Q] :
    IntoWand p q iprop(|={E₁,E₂}=> R) m P iprop(|={E₁,E₂}=> Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono_left (fupd_mono h.into_wand)).trans <|
      fupd_frame_right.trans (fupd_mono wand_elim_left)

set_option synthInstance.checkSynthOrder false in
instance (priority := low) intoWand_fupd_args (E₁ E₂ : CoPset) (p q : Bool)
    (s : WandMode.Side) (R P Q : IProp GF) [h : IntoWand p false R (.matching s) P Q] :
    IntoWand p q R (.matching s) iprop(|={E₁,E₂}=> P) iprop(|={E₁,E₂}=> Q) where
  into_wand := wand_intro_left <|
    (sep_mono intuitionisticallyIf_elim h.into_wand).trans fupd_wand_right

instance fromSep_fupd (E : CoPset) (P Q₁ Q₂ : IProp GF) [h : FromSep P Q₁ Q₂] :
    FromSep iprop(|={E}=> P) iprop(|={E}=> Q₁) iprop(|={E}=> Q₂) where
  from_sep := fupd_sep.trans (fupd_mono h.from_sep)

instance fromOr_fupd (E₁ E₂ : CoPset) (P Q₁ Q₂ : IProp GF) [h : FromOr P Q₁ Q₂] :
    FromOr iprop(|={E₁,E₂}=> P) iprop(|={E₁,E₂}=> Q₁) iprop(|={E₁,E₂}=> Q₂) where
  from_or := fupd_or.trans (fupd_mono h.from_or)

instance intoAnd_fupd (E₁ E₂ : CoPset) (P Q₁ Q₂ : IProp GF) [h : IntoAnd false P Q₁ Q₂] :
    IntoAnd false iprop(|={E₁,E₂}=> P) iprop(|={E₁,E₂}=> Q₁) iprop(|={E₁,E₂}=> Q₂) where
  into_and := (fupd_mono h.into_and).trans fupd_and

instance fromExists_fupd {A : Sort _} (E₁ E₂ : CoPset) (P : IProp GF) (Φ : A → IProp GF)
    [h : FromExists P Φ] :
    FromExists iprop(|={E₁,E₂}=> P) (fun a => iprop(|={E₁,E₂}=> Φ a)) where
  from_exists := fupd_exist.trans (fupd_mono h.from_exists)

instance intoForall_fupd {A : Sort _} (E₁ E₂ : CoPset) (P : IProp GF) (Φ : A → IProp GF)
    [h : IntoForall P Φ] :
    IntoForall iprop(|={E₁,E₂}=> P) (fun a => iprop(|={E₁,E₂}=> Φ a)) where
  into_forall := (fupd_mono h.into_forall).trans fupd_forall

/-- `Q` is `|={E₁,E₂}=> P`, simplified (`True` for `|={E}=> True`); used by `iframe`. -/
@[ipm_class]
class MakeFUpd (E₁ E₂ : CoPset) (P : IProp GF) (Q : outParam (IProp GF)) where
  /-- The simplified form is equivalent. -/
  make_fupd : (|={E₁,E₂}=> P) ⊣⊢ Q

instance makeFUpd_true (E : CoPset) : MakeFUpd (G := G) E E iprop(True) iprop(True) where
  make_fupd := ⟨true_intro, fupd_intro⟩

instance (priority := low) makeFUpd_default (E₁ E₂ : CoPset) (P : IProp GF) :
    MakeFUpd E₁ E₂ P iprop(|={E₁,E₂}=> P) where
  make_fupd := .rfl

@[ipm_backtrack]
instance frame_fupd (p : Bool) (E₁ E₂ : CoPset) (R P Q Q' : IProp GF) [h : Frame p R P Q]
    [h₂ : MakeFUpd E₁ E₂ Q Q'] : Frame p R iprop(|={E₁,E₂}=> P) Q' where
  frame := (sep_mono_right h₂.make_fupd.2).trans <| fupd_frame_left.trans (fupd_mono h.frame)

/-- `iinv` and accessors in a fancy-update goal. -/
instance elimAcc_fupd {X : Type} (E₁ E₂ E : CoPset) (α β : X → IProp GF)
    (mγ : X → Option (IProp GF)) (Q : IProp GF) :
    ElimAcc True (FUpd.fupd E₁ E₂) (FUpd.fupd E₂ E₁) α β mγ iprop(|={E₁,E}=> Q)
      (fun x => iprop(|={E₂}=> β x ∗ (mγ x -∗? |={E₁,E}=> Q))) where
  elim_acc := by
    simp only [accessor, BIBase.wandM]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    ispecialize Hinner $$ %x Hα
    cases (mγ x) with simp_all
    | none =>
      imod Hinner with ⟨Hβ, Hfin⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      iexact Hfin
    | some p =>
      imod Hinner with ⟨Hβ, Hfin⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      iapply Hfin $$ Hclose

end Mask

/-! ## Soundness -/

section
variable {GF : WorldSig.{u}}

namespace Mask

/-- Soundness: a pure fact proved under a fancy update from the full mask, from ownership of a
valid base resource, is true. -/
theorem fupd_soundness [G : InvGS GF] {b : GRes GF.G} (hb : ✓ b) {φ : Prop}
    (h : (ownBase b : IProp GF) ⊢ |={⊤}=> ⌜φ⌝) : φ := by
  rw [fupd_eq, names_top] at h
  exact NoStepIndex.fupd_soundness hb h

/-- Soundness of a fancy update that ends at any mask. -/
theorem fupd_soundness_mask [G : InvGS GF] {b : GRes GF.G} (hb : ✓ b) {φ : Prop} {E : CoPset}
    (h : (ownBase b : IProp GF) ⊢ |={⊤,E}=> ⌜φ⌝) : φ := by
  rw [fupd_eq, names_top] at h
  exact NoStepIndex.fupd_soundness_mask hb h

end Mask

end

end Lantana

end
