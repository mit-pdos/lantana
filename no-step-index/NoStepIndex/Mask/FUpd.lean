/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Mask.CoPset
public import NoStepIndex.Tower.Registry

/-! # The fancy update of the tower, with `CoPset` masks

`InvGS I B U` fixes a stratified interpretation of the application labels and the domain of world
satisfaction: every name (`InvGS.full`) or the names below a rank (`InvGS.cut`). Its fancy update
`|={E₁,E₂}=> P` (Iris-Lean's `FUpd`) is `fupd` over the domain at the masks' names in the domain
(`InvGS.mask`); `InDomain G r` says that the names of rank `r` are in the domain. The laws carry
Iris-Lean's names in the namespace `Mask` (Iris-Lean's need `BIFUpdate`, which has no instance
here: its law `except0` fails without a later), with the proof-mode instances; then the rank of an
update over a cut (`HasRank.fupd_cut`), the lifting of a cut (`fupd_lift_cut`, and
`fupd_lift_cut_bracket` for an update that opens the masks and closes them) and soundness. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Iris.Std

universe u

/-- The invariant state of the tower: a stratified interpretation of the application labels and
the domain of world satisfaction. -/
class InvGS (I : Type u) [Rank I] (B : Type u) [UCMRA B] (U : Type u → Type u) where
  /-- The interpretation of the application labels. -/
  interp : (r : I) → U (Carrier B U r) → IProp I B U
  /-- The interpretation is stratified. -/
  stratified : Stratified interp
  /-- The domain of world satisfaction. -/
  dom : NSet (IName I)

attribute [instance] InvGS.stratified

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

namespace InvGS

/-- The full domain, at the interpretation `D`. -/
@[instance_reducible] def full (D : (r : I) → U (Carrier B U r) → IProp I B U) [Stratified D] :
    InvGS I B U :=
  ⟨D, inferInstance, NSet.univ⟩

/-- The domain cut at `b`, at the interpretation of `G`. -/
@[instance_reducible] def cut (G : InvGS I B U) (b : I) : InvGS I B U :=
  ⟨G.interp, G.stratified, NoStepIndex.cut b⟩

/-- The names of the mask `E` in the domain. -/
def mask (G : InvGS I B U) (E : CoPset) : NSet (IName I) :=
  NSet.inter (Mask.names E) G.dom

/-- The fancy update over the domain of `G`, from the mask `E₁` to the mask `E₂`. -/
def fupd (G : InvGS I B U) (E₁ E₂ : CoPset) (P : IProp I B U) : IProp I B U :=
  NoStepIndex.fupd G.dom (dec G.interp) (G.mask E₁) (G.mask E₂) P

variable (G : InvGS I B U) {E₁ E₂ : CoPset}

theorem mask_union (E₁ E₂ : CoPset) :
    G.mask (E₁ ∪ E₂) = NSet.union (G.mask E₁) (G.mask E₂) := by
  unfold mask; rw [Mask.names_union, NSet.union_inter]

theorem mask_diff (E₁ E₂ : CoPset) : G.mask (E₁ \ E₂) = NSet.diff (G.mask E₁) (G.mask E₂) := by
  unfold mask; rw [Mask.names_diff, NSet.diff_inter]

theorem mask_empty : G.mask ∅ = NSet.empty := by
  unfold mask; rw [Mask.names_empty, NSet.empty_inter]

theorem mask_top : G.mask ⊤ = G.dom := by
  unfold mask; rw [Mask.names_top, NSet.univ_inter]

theorem mask_subset (h : E₁ ⊆ E₂) : NSet.Subset (G.mask E₁) (G.mask E₂) :=
  NSet.inter_mono_left (Mask.names_subset h) _

theorem mask_disjoint (h : E₁ ## E₂) : NSet.Disjoint (G.mask E₁) (G.mask E₂) :=
  ((Mask.names_disjoint h).inter_left _).mono_right (NSet.inter_subset_left _ _)

theorem mask_subset_dom (E : CoPset) : NSet.Subset (G.mask E) G.dom :=
  NSet.inter_subset_right _ _

@[simp] theorem full_dom (D : (r : I) → U (Carrier B U r) → IProp I B U) [Stratified D] :
    (full D).dom = NSet.univ := rfl

@[simp] theorem cut_dom (b : I) : (G.cut b).dom = NoStepIndex.cut b := rfl

@[simp] theorem cut_interp (b : I) : (G.cut b).interp = G.interp := rfl

end InvGS

/-- The fancy update of `Iris-Lean`'s notation `|={E₁,E₂}=> P`, at the instance of `InvGS`. -/
instance InvGS.toFUpd [G : InvGS I B U] : FUpd (IProp I B U) := ⟨G.fupd⟩

/-- The names of rank `r` are in the domain of `G`. -/
class InDomain (G : InvGS I B U) (r : I) : Prop where
  /-- Every name of rank `r` is in the domain. -/
  mem : ∀ i, G.dom (r, i)

/-- Every rank is in the full domain. Instance search finds it for a named instance only if that
instance is `@[reducible]` (it must unfold to `InvGS.full D`). -/
instance InDomain.full (D : (r : I) → U (Carrier B U r) → IProp I B U) [Stratified D] (r : I) :
    InDomain (InvGS.full D) r :=
  ⟨fun _ => trivial⟩

/-- A rank below `b` is in the cut at `b`. -/
theorem InDomain.cut_of_lt (G : InvGS I B U) {b r : I} (h : r < b) : InDomain (G.cut b) r :=
  ⟨fun _ => h⟩

/-- The names of rank `r` are in the domain. -/
theorem InvGS.nspace_subset_dom (G : InvGS I B U) {r : I} [InDomain G r] (N : Name → Prop) :
    NSet.Subset (nspace r N) G.dom := fun ⟨s, i⟩ hk => by
  obtain ⟨rfl, -⟩ : s = r ∧ _ := hk
  exact InDomain.mem i

/-- The names at rank `r` of a mask are in the domain at any larger mask. -/
theorem InvGS.nspace_subset_mask (G : InvGS I B U) {r : I} [InDomain G r] {E₁ E₂ : CoPset}
    (h : E₁ ⊆ E₂) : NSet.Subset (nspace r (Mask.localNames E₁)) (G.mask E₂) :=
  NSet.subset_inter (Mask.nspace_subset_names h) (G.nspace_subset_dom _)

end

namespace Mask

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u} [G : InvGS I B U]
  {E E' E₁ E₂ E₃ Ef : CoPset} {P Q R : IProp I B U}

/-! ## The laws -/

theorem fupd_eq :
    iprop(|={E₁,E₂}=> P) = NoStepIndex.fupd G.dom (dec G.interp) (G.mask E₁) (G.mask E₂) P :=
  rfl

theorem fupd_of_bupd : (|==> P) ⊢ |={E}=> P := bupd_fupd

theorem fupd_intro : P ⊢ |={E}=> P := NoStepIndex.fupd_intro

theorem fupd_mono (h : P ⊢ Q) : (|={E₁,E₂}=> P) ⊢ |={E₁,E₂}=> Q := NoStepIndex.fupd_mono h

theorem fupd_trans : (|={E₁,E₂}=> |={E₂,E₃}=> P) ⊢ |={E₁,E₃}=> P := NoStepIndex.fupd_trans

theorem fupd_mask_intro_subseteq (h : E₂ ⊆ E₁) : P ⊢ |={E₁,E₂}=> |={E₂,E₁}=> P :=
  NoStepIndex.fupd_mask_intro_subseteq (G.mask_subset h)

theorem fupd_mask_subseteq (h : E₂ ⊆ E₁) : ⊢@{IProp I B U} |={E₁,E₂}=> |={E₂,E₁}=> emp :=
  fupd_mask_intro_subseteq h

theorem fupd_mask_frame_right (h : E₁ ## Ef) :
    (|={E₁,E₂}=> P) ⊢ |={E₁ ∪ Ef,E₂ ∪ Ef}=> P := by
  rw [fupd_eq, fupd_eq, G.mask_union, G.mask_union]
  exact NoStepIndex.fupd_mask_frame_right (G.mask_disjoint h)

theorem fupd_mask_intro (h : E₂ ⊆ E₁) : ((|={E₂,E₁}=> emp) -∗ P) ⊢ |={E₁,E₂}=> P :=
  NoStepIndex.fupd_mask_intro (G.mask_subset h)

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

theorem fupd_exist {A : Sort _} {Φ : A → IProp I B U} :
    (∃ a, |={E₁,E₂}=> Φ a) ⊢ |={E₁,E₂}=> ∃ a, Φ a :=
  NoStepIndex.fupd_exist

theorem fupd_forall {A : Sort _} {Φ : A → IProp I B U} :
    (|={E₁,E₂}=> ∀ a, Φ a) ⊢ ∀ a, |={E₁,E₂}=> Φ a :=
  forall_intro fun a => fupd_mono (forall_elim a)

theorem fupd_mask_mono (h : E₁ ⊆ E₂) : (|={E₁}=> P) ⊢ |={E₂}=> P :=
  NoStepIndex.fupd_mask_mono (G.mask_subset h)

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
    Algebra.MonoidHomomorphism (M₁ := IProp I B U) sep sep emp emp (flip Entails)
      (FUpd.fupd E E) where
  rel_refl := .rfl
  rel_trans := flip .trans
  op_proper := sep_mono
  map_ne := ⟨by rintro _ _ _ h; exact (h : _ = _) ▸ rfl⟩
  map_op := fupd_sep
  map_unit := fupd_intro

theorem bigSepL_fupd {A : Type _} (E : CoPset) (Φ : Nat → A → IProp I B U) (l : List A) :
    ([∗list] k↦x ∈ l, |={E}=> Φ k x) ⊢ |={E}=> [∗list] k↦x ∈ l, Φ k x :=
  Algebra.BigOpL.bigOpL_hom (R := flip Entails) Φ l

theorem bigSepM_fupd {K V : Type _} {M' : Type _ → Type _} [LawfulFiniteMap M' K] (E : CoPset)
    (Φ : K → V → IProp I B U) (m : M' V) :
    ([∗map] k↦x ∈ m, |={E}=> Φ k x) ⊢ |={E}=> [∗map] k↦x ∈ m, Φ k x :=
  Algebra.BigOpM.bigOpM_hom (R := flip Entails) Φ m

theorem bigSepS_fupd {S A : Type _} [LawfulFiniteSet S A] (E : CoPset) (Φ : A → IProp I B U)
    (X : S) : ([∗set] x ∈ X, |={E}=> Φ x) ⊢ |={E}=> [∗set] x ∈ X, Φ x :=
  Algebra.BigOpS.hom (R := flip Entails) (fupd_sep_homomorphism E) Φ X

/-! ## Proof-mode instances -/

/-- `imod` on a fancy update in a fancy-update goal: the goal's starting mask must be the
hypothesis's starting mask, and becomes its final mask. -/
instance (priority := high) elimModal_fupd_fupd (p : Bool) (io : InOut) (E₁ E₂ E₃ : CoPset)
    (P Q : IProp I B U) :
    ElimModal True p io false iprop(|={E₁,E₂}=> P) P iprop(|={E₁,E₃}=> Q)
      iprop(|={E₂,E₃}=> Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

instance (priority := low) elimModal_fupd_fupd_wrongMask (p : Bool) (io : InOut)
    (E₀ E₁ E₂ E₃ : CoPset) (P Q : IProp I B U) :
    ElimModal (PMError "Goal and eliminated modality must have the same mask.
      Use `fupd_mask_subseteq` to adjust the goal mask before using `imod`.")
      p io false iprop(|={E₁,E₂}=> P) iprop(False) iprop(|={E₀,E₃}=> Q) iprop(False) where
  elim_modal h := by cases h

instance elimModal_bupd_fupd (p : Bool) (io : InOut) (E₁ E₂ : CoPset) (P Q : IProp I B U) :
    ElimModal True p io false iprop(|==> P) P iprop(|={E₁,E₂}=> Q) iprop(|={E₁,E₂}=> Q) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans fupd_of_bupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

instance fromModal_fupd (E : CoPset) (io : InOut) (P : IProp I B U) :
    FromModal io modality_id True iprop(|={E}=> P) iprop(|={E}=> P) P where
  from_modal _ := by simp [modality_id]; exact fupd_intro

instance (priority := low) fromModal_fupd_wrongMask (E₁ E₂ : CoPset) (io : InOut)
    (P : IProp I B U) :
    FromModal io modality_id (PMError "Only non-mask-changing update modalities can be introduced
      directly. Use `iapply (fupd_mask_intro ...)` to introduce a mask-changing fancy update.")
      iprop(|={E₁,E₂}=> P) iprop(|={E₁,E₂}=> P) P where
  from_modal h := by cases h

instance addModal_fupd (E₁ E₂ : CoPset) (P Q : IProp I B U) :
    AddModal iprop(|={E₁}=> P) P iprop(|={E₁,E₂}=> Q) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

instance fromAssumption_fupd (E : CoPset) (p : Bool) (ioP : InOut) (P Q : IProp I B U)
    [h : FromAssumption p ioP P iprop(|==> Q)] : FromAssumption p ioP P iprop(|={E}=> Q) where
  from_assumption := h.from_assumption.trans fupd_of_bupd

instance fromPure_fupd (E : CoPset) (a : Bool) {io : InOut} (P : IProp I B U) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a iprop(|={E}=> P) io φ where
  from_pure := h.from_pure.trans fupd_intro

instance intoWand_fupd (E : CoPset) (p q : Bool) (m : WandMode) (R P Q : IProp I B U)
    [h : IntoWand false false R m P Q] :
    IntoWand p q iprop(|={E}=> R) m iprop(|={E}=> P) iprop(|={E}=> Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono (fupd_mono h.into_wand) intuitionisticallyIf_elim).trans <|
      fupd_sep.trans (fupd_mono wand_elim_left)

instance intoWand_fupd_persistent (E₁ E₂ : CoPset) (p q : Bool) (m : WandMode)
    (R P Q : IProp I B U) [h : IntoWand false q R m P Q] :
    IntoWand p q iprop(|={E₁,E₂}=> R) m P iprop(|={E₁,E₂}=> Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono_left (fupd_mono h.into_wand)).trans <|
      fupd_frame_right.trans (fupd_mono wand_elim_left)

set_option synthInstance.checkSynthOrder false in
instance (priority := low) intoWand_fupd_args (E₁ E₂ : CoPset) (p q : Bool)
    (s : WandMode.Side) (R P Q : IProp I B U) [h : IntoWand p false R (.matching s) P Q] :
    IntoWand p q R (.matching s) iprop(|={E₁,E₂}=> P) iprop(|={E₁,E₂}=> Q) where
  into_wand := wand_intro_left <|
    (sep_mono intuitionisticallyIf_elim h.into_wand).trans fupd_wand_right

instance fromSep_fupd (E : CoPset) (P Q₁ Q₂ : IProp I B U) [h : FromSep P Q₁ Q₂] :
    FromSep iprop(|={E}=> P) iprop(|={E}=> Q₁) iprop(|={E}=> Q₂) where
  from_sep := fupd_sep.trans (fupd_mono h.from_sep)

instance fromOr_fupd (E₁ E₂ : CoPset) (P Q₁ Q₂ : IProp I B U) [h : FromOr P Q₁ Q₂] :
    FromOr iprop(|={E₁,E₂}=> P) iprop(|={E₁,E₂}=> Q₁) iprop(|={E₁,E₂}=> Q₂) where
  from_or := fupd_or.trans (fupd_mono h.from_or)

instance intoAnd_fupd (E₁ E₂ : CoPset) (P Q₁ Q₂ : IProp I B U) [h : IntoAnd false P Q₁ Q₂] :
    IntoAnd false iprop(|={E₁,E₂}=> P) iprop(|={E₁,E₂}=> Q₁) iprop(|={E₁,E₂}=> Q₂) where
  into_and := (fupd_mono h.into_and).trans fupd_and

instance fromExists_fupd {A : Sort _} (E₁ E₂ : CoPset) (P : IProp I B U) (Φ : A → IProp I B U)
    [h : FromExists P Φ] :
    FromExists iprop(|={E₁,E₂}=> P) (fun a => iprop(|={E₁,E₂}=> Φ a)) where
  from_exists := fupd_exist.trans (fupd_mono h.from_exists)

instance intoForall_fupd {A : Sort _} (E₁ E₂ : CoPset) (P : IProp I B U) (Φ : A → IProp I B U)
    [h : IntoForall P Φ] :
    IntoForall iprop(|={E₁,E₂}=> P) (fun a => iprop(|={E₁,E₂}=> Φ a)) where
  into_forall := (fupd_mono h.into_forall).trans fupd_forall

/-- `Q` is `|={E₁,E₂}=> P`, simplified (`True` for `|={E}=> True`); used by `iframe`. -/
@[ipm_class]
class MakeFUpd (E₁ E₂ : CoPset) (P : IProp I B U) (Q : outParam (IProp I B U)) where
  /-- The simplified form is equivalent. -/
  make_fupd : (|={E₁,E₂}=> P) ⊣⊢ Q

instance makeFUpd_true (E : CoPset) : MakeFUpd (G := G) E E iprop(True) iprop(True) where
  make_fupd := ⟨true_intro, fupd_intro⟩

instance (priority := low) makeFUpd_default (E₁ E₂ : CoPset) (P : IProp I B U) :
    MakeFUpd E₁ E₂ P iprop(|={E₁,E₂}=> P) where
  make_fupd := .rfl

@[ipm_backtrack]
instance frame_fupd (p : Bool) (E₁ E₂ : CoPset) (R P Q Q' : IProp I B U) [h : Frame p R P Q]
    [h₂ : MakeFUpd E₁ E₂ Q Q'] : Frame p R iprop(|={E₁,E₂}=> P) Q' where
  frame := (sep_mono_right h₂.make_fupd.2).trans <| fupd_frame_left.trans (fupd_mono h.frame)

/-- `iinv` and accessors in a fancy-update goal. -/
instance elimAcc_fupd {X : Type} (E₁ E₂ E : CoPset) (α β : X → IProp I B U)
    (mγ : X → Option (IProp I B U)) (Q : IProp I B U) :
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

/-! ## Ranks, lifting and soundness -/

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}
  {E₁ E₂ : CoPset} {P : IProp I B U}

/-- A fancy update over the cut at `b` has the rank of the maximum of `b` and the rank of its
postcondition. -/
instance HasRank.fupd_cut [G : InvGS I B U] {b r t : I} [HasRank P r]
    [e : RankEq (Rank.max b r) t] :
    HasRank (letI := G.cut b; iprop(|={E₁,E₂}=> P)) t := by
  have hb : b ≤ t := e.eq ▸ Rank.le_max_left b r
  refine ⟨fits_fupd_of (fits_wsat_of (D := G.interp) (cut_mono hb)) ?_ ?_
    (HasRank.fits_of_le (e.eq ▸ Rank.le_max_right b r))⟩ <;>
  exact ((G.cut b).mask_subset_dom _).trans (cut_mono hb)

/-- Lifting a cut: a fancy update over the cut at `b` of a domain that contains it is a fancy
update over the domain, with the same masks if the final mask is in the first. -/
theorem fupd_lift_cut (G : InvGS I B U) {b : I} (hb : NSet.Subset (cut b) G.dom)
    (h : E₂ ⊆ E₁) :
    (letI := G.cut b; iprop(|={E₁,E₂}=> P)) ⊢ letI := G; iprop(|={E₁,E₂}=> P) := by
  classical
  let T := NSet.diff G.dom (cut b)
  have hF : NSet.Disjoint ((G.cut b).mask E₁) (NSet.inter (Mask.names E₁) T) :=
    fun _ h₁ h₂ => h₂.2.2 h₁.2
  have h₁ : NSet.union ((G.cut b).mask E₁) (NSet.inter (Mask.names E₁) T) = G.mask E₁ :=
    NSet.ext fun k => ⟨fun h' => h'.elim (fun h' => ⟨h'.1, hb k h'.2⟩) fun h' => ⟨h'.1, h'.2.1⟩,
      fun h' => if hk : cut b k then .inl ⟨h'.1, hk⟩ else .inr ⟨h'.1, h'.2, hk⟩⟩
  have hsub : NSet.Subset (G.mask E₂)
      (NSet.union ((G.cut b).mask E₂) (NSet.inter (Mask.names E₁) T)) :=
    fun k h' => if hk : cut b k then .inl ⟨h'.1, hk⟩ else .inr ⟨h _ h'.1, h'.2, hk⟩
  refine (fupd_lift_eq (T := T) NSet.disjoint_diff_right hF h₁ rfl).trans ?_
  rw [NSet.union_diff_of_subset hb]
  exact (NoStepIndex.fupd_mono ((wand_intro_left sep_elim_right).trans
    (NoStepIndex.fupd_mask_intro hsub))).trans NoStepIndex.fupd_trans

/-- Lifting a cut through a bracket: an update over the cut at `b` that opens `E₁` to `∅`, runs
a middle `Mc` and closes back to `E₂ ⊆ E₁` in every branch is such an update over a domain that
contains the cut, with the middle lifted to `Mf`, which frames and is monotone. -/
theorem fupd_lift_cut_bracket (G : InvGS I B U) {b : I} (hb : NSet.Subset (cut b) G.dom)
    {A : Type _} (hE : E₂ ⊆ E₁) (Mc Mf : (A → IProp I B U) → IProp I B U)
    (hlift : ∀ Q, Mc Q ⊢ Mf Q) (hwand : ∀ Q Q', (∀ a, Q a -∗ Q' a) ⊢ Mf Q -∗ Mf Q')
    {Φ : A → IProp I B U} :
    (letI := G.cut b; iprop(|={E₁,∅}=> Mc fun a => letI := G.cut b; iprop(|={∅,E₂}=> Φ a))) ⊢
      letI := G; iprop(|={E₁,∅}=> Mf fun a => iprop(|={∅,E₂}=> Φ a)) := by
  classical
  let T := NSet.diff G.dom (cut b)
  let F := NSet.inter (Mask.names E₁) T
  have hF : NSet.Disjoint ((G.cut b).mask E₁) F := fun _ h₁ h₂ => h₂.2.2 h₁.2
  have h₁ : NSet.union ((G.cut b).mask E₁) F = G.mask E₁ :=
    NSet.ext fun k => ⟨fun h' => h'.elim (fun h' => ⟨h'.1, hb k h'.2⟩) fun h' => ⟨h'.1, h'.2.1⟩,
      fun h' => if hk : cut b k then .inl ⟨h'.1, hk⟩ else .inr ⟨h'.1, h'.2, hk⟩⟩
  have hsub : NSet.Subset (G.mask E₂) (NSet.union ((G.cut b).mask E₂) F) :=
    fun k h' => if hk : cut b k then .inl ⟨h'.1, hk⟩ else .inr ⟨hE _ h'.1, h'.2, hk⟩
  have hdom : NSet.union (cut b) T = G.dom := NSet.union_diff_of_subset hb
  change NoStepIndex.fupd (cut b) (dec G.interp) ((G.cut b).mask E₁) ((G.cut b).mask ∅)
      (Mc fun a => NoStepIndex.fupd (cut b) (dec G.interp) ((G.cut b).mask ∅)
        ((G.cut b).mask E₂) (Φ a)) ⊢
    NoStepIndex.fupd G.dom (dec G.interp) (G.mask E₁) (G.mask ∅)
      (Mf fun a => NoStepIndex.fupd G.dom (dec G.interp) (G.mask ∅) (G.mask E₂) (Φ a))
  rw [(G.cut b).mask_empty, G.mask_empty]
  have hclose : ∀ a, NoStepIndex.fupd (cut b) (dec G.interp) NSet.empty ((G.cut b).mask E₂) (Φ a)
      ⊢ NoStepIndex.fupd G.dom (dec G.interp) F (G.mask E₂) (Φ a) := fun a => by
    have h := fupd_lift_eq (d := dec G.interp) (P := Φ a) (S := cut b) (T := T)
      (E₂ := (G.cut b).mask E₂) NSet.disjoint_diff_right (NSet.disjoint_empty_left F)
      (NSet.empty_union F) rfl
    rw [hdom] at h
    exact h.trans <| (NoStepIndex.fupd_mono ((wand_intro_left sep_elim_right).trans
      (NoStepIndex.fupd_mask_intro hsub))).trans NoStepIndex.fupd_trans
  have hopen := fupd_lift_eq (d := dec G.interp) (P := Mc fun a => NoStepIndex.fupd (cut b)
      (dec G.interp) NSet.empty ((G.cut b).mask E₂) (Φ a)) (S := cut b) (T := T)
    (E₂ := NSet.empty) NSet.disjoint_diff_right hF h₁ (NSet.empty_union F)
  rw [hdom] at hopen
  refine hopen.trans <| (NoStepIndex.fupd_mono ?_).trans NoStepIndex.fupd_trans
  refine emp_sep.2.trans <| (sep_mono_left (fupd_mask_subseteq (NSet.empty_subset F))).trans <|
    NoStepIndex.fupd_frame_right.trans <| NoStepIndex.fupd_mono ?_
  refine (sep_mono ?_ (hlift _)).trans (wand_elim (hwand _ _))
  refine forall_intro fun a => wand_intro <| (sep_mono_right (hclose a)).trans <|
    NoStepIndex.fupd_frame_right.trans <| (NoStepIndex.fupd_mono emp_sep.1).trans
      NoStepIndex.fupd_trans

namespace Mask

/-- Soundness: a pure fact proved under a fancy update from the full mask, from ownership of a
valid base resource, is true. -/
theorem fupd_soundness [G : InvGS I B U] {b : B} (hb : ✓ b) {φ : Prop}
    (h : Pred.ownM (World.base b : World I B U) ⊢ |={⊤}=> ⌜φ⌝) : φ := by
  rw [fupd_eq, G.mask_top] at h
  exact NoStepIndex.fupd_soundness hb h

/-- Soundness of a fancy update that ends at any mask. -/
theorem fupd_soundness_mask [G : InvGS I B U] {b : B} (hb : ✓ b) {φ : Prop} {E : CoPset}
    (h : Pred.ownM (World.base b : World I B U) ⊢ |={⊤,E}=> ⌜φ⌝) : φ := by
  rw [fupd_eq, G.mask_top] at h
  exact NoStepIndex.fupd_soundness_mask hb h

end Mask

end

end NoStepIndex

end
