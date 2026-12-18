module

public import NoStepIndex.Model.Inv.WSat

/-! # Masked updates without a later

`fupd S d E₁ E₂ P`, the masked update over the domain `S` at the decoder `d`: from world
satisfaction and the enabled tokens of `E₁`, a basic update to world satisfaction, the enabled
tokens of `E₂` and `P` (`docs/two-foundations.md` §2). There is no except-zero modality, as there
is no later. Beside the laws of Iris's fancy update: the updates of the pure facts of a family are
one update of all of them, and a pure fact proved from a resource is proved with the resource kept
(`fupd_pure_forall`, `fupd_pure_keep`); the enabled tokens of a difference of masks leave the mask
and join it (`fupd_ownE_diff`, `ownE_diff_fupd`); an update over a domain is one over any disjoint
enlargement, with a disjoint mask framed (`fupd_lift`); and it reads its decoder only at the labels
admitted by the names of its domain (`fupd_congr_on`). -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]

/-- The masked update over the domain `S` at the decoder `d`, from the mask `E₁` to the mask
`E₂`. -/
def fupd (S : NSet Nm) (d : K → PROP) (E₁ E₂ : NSet Nm) (P : PROP) : PROP :=
  iprop(wsat S d ∗ ownE E₁ -∗ |==> (wsat S d ∗ ownE E₂ ∗ P))

omit [BIAffine PROP] in
theorem fupd_eq (S : NSet Nm) (d : K → PROP) (E₁ E₂ : NSet Nm) (P : PROP) :
    fupd S d E₁ E₂ P = iprop(wsat S d ∗ ownE E₁ -∗ |==> (wsat S d ∗ ownE E₂ ∗ P)) :=
  rfl

section ownE

omit [BIAffine PROP]

theorem ownE_diff_sep {E₁ E₂ : NSet Nm} (h : NSet.Subset E₂ E₁) :
    ownE (PROP := PROP) E₁ ⊣⊢ ownE (NSet.diff E₁ E₂) ∗ ownE E₂ := by
  conv => lhs; rw [← NSet.diff_union_of_subset h]
  exact ownE_union NSet.disjoint_diff_left

end ownE

variable {S : NSet Nm} {d : K → PROP}

section laws

variable {E E₁ E₂ E₃ : NSet Nm} {P Q R : PROP}

omit [BIAffine PROP]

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

theorem fupd_intro : P ⊢ fupd S d E E P :=
  BIUpdate.intro.trans bupd_fupd

theorem fupd_mono (h : P ⊢ Q) : fupd S d E₁ E₂ P ⊢ fupd S d E₁ E₂ Q :=
  wand_mono_right (bupd_mono (sep_mono_right (sep_mono_right h)))

theorem fupd_trans : fupd S d E₁ E₂ (fupd S d E₂ E₃ P) ⊢ fupd S d E₁ E₃ P := by
  unfold fupd
  iintro H Hw
  imod H $$ Hw with ⟨Hw, HE, H⟩
  iapply H
  isplitl [Hw]
  · iexact Hw
  · iexact HE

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

theorem fupd_frame_left : R ∗ fupd S d E₁ E₂ P ⊢ fupd S d E₁ E₂ iprop(R ∗ P) :=
  sep_comm.1.trans <| fupd_frame_right.trans <| fupd_mono sep_comm.1

theorem fupd_elim (h : Q ⊢ fupd S d E₂ E₃ P) : fupd S d E₁ E₂ Q ⊢ fupd S d E₁ E₃ P :=
  (fupd_mono h).trans fupd_trans

theorem fupd_sep : fupd S d E E P ∗ fupd S d E E Q ⊢ fupd S d E E iprop(P ∗ Q) :=
  fupd_frame_left.trans <| (fupd_mono fupd_frame_right).trans fupd_trans

theorem fupd_or : fupd S d E₁ E₂ P ∨ fupd S d E₁ E₂ Q ⊢ fupd S d E₁ E₂ iprop(P ∨ Q) :=
  or_elim (fupd_mono or_intro_l) (fupd_mono or_intro_r)

theorem fupd_exists {A : Sort _} {Φ : A → PROP} :
    (∃ a, fupd S d E₁ E₂ (Φ a)) ⊢ fupd S d E₁ E₂ iprop(∃ a, Φ a) :=
  exists_elim fun a => fupd_mono (exists_intro a)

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

theorem fupd_mask_subset (h : NSet.Subset E₂ E₁) : ⊢ fupd S d E₁ E₂ (fupd S d E₂ E₁ emp) :=
  fupd_mask_intro_subset h

/-- The mask goes from `E₁` to `E₂ ⊆ E₁`, with the enabled tokens of the difference. -/
theorem fupd_ownE_diff (h : NSet.Subset E₂ E₁) :
    ⊢ fupd S d E₁ E₂ (ownE (NSet.diff E₁ E₂)) := by
  unfold fupd
  iintro ⟨Hw, HE⟩
  icases (ownE_diff_sep h).1 $$ HE with ⟨HD, HE⟩
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE]
  · iexact HE
  · iexact HD

/-- The enabled tokens of the difference take the mask from `E₂ ⊆ E₁` to `E₁`. -/
theorem ownE_diff_fupd (h : NSet.Subset E₂ E₁) :
    ownE (NSet.diff E₁ E₂) ⊢ fupd S d E₂ E₁ emp := by
  unfold fupd
  iintro HD ⟨Hw, HE⟩
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HD HE]
  · iapply (ownE_diff_sep h).2
    isplitl [HD]
    · iexact HD
    · iexact HE
  · iempintro

end laws

/-! ## Pure facts -/

section pure

variable {E : NSet Nm} {R : PROP}

omit [BIAffine PROP] in
/-- Masked updates of each fact of a family are one masked update of all of them, by cases on
whether they all hold: an update of a false fact proves anything. -/
theorem fupd_pure_forall {α : Sort _} {φ : α → Prop} :
    (iprop(∀ a, fupd S d E E iprop(⌜φ a⌝)) : PROP) ⊢ fupd S d E E iprop(⌜∀ a, φ a⌝) := by
  by_cases hφ : ∀ a, φ a
  · exact (pure_intro hφ).trans fupd_intro
  · obtain ⟨a, ha⟩ := Classical.not_forall.mp hφ
    exact (forall_elim a).trans <| fupd_mono <| pure_elim' fun h => (ha h).elim

/-- A pure fact proved by a masked update from `R` is proved with `R` kept, by cases on the
fact. -/
theorem fupd_pure_keep {φ : Prop} :
    (R -∗ fupd S d E E iprop(⌜φ⌝)) ∗ R ⊢ fupd S d E E iprop(⌜φ⌝ ∗ R) := by
  by_cases hφ : φ
  · exact sep_elim_right.trans <|
      (emp_sep.2.trans (sep_mono_left (pure_intro hφ))).trans fupd_intro
  · exact wand_elim_left.trans <| fupd_mono <| pure_elim' fun h => (hφ h).elim

theorem fupd_pure_forall_keep {α : Sort _} {φ : α → Prop} :
    (∀ a, R -∗ fupd S d E E iprop(⌜φ a⌝)) ∗ R ⊢ fupd S d E E iprop(⌜∀ a, φ a⌝ ∗ R) := by
  by_cases hφ : ∀ a, φ a
  · exact sep_elim_right.trans <|
      (emp_sep.2.trans (sep_mono_left (pure_intro hφ))).trans fupd_intro
  · obtain ⟨a, ha⟩ := Classical.not_forall.mp hφ
    exact (sep_mono_left (forall_elim a)).trans <| wand_elim_left.trans <| fupd_mono <|
      pure_elim' fun h => (ha h).elim

end pure

section lift

variable {E₁ E₂ : NSet Nm} {P : PROP}

/-- Disjointness of `E₂` and `E'` is not assumed: it follows from the tokens. -/
theorem fupd_lift {S' E' : NSet Nm} (hSS' : NSet.Disjoint S S') (hE' : NSet.Disjoint E₁ E') :
    fupd S d E₁ E₂ P ⊢ fupd (NSet.union S S') d (NSet.union E₁ E') (NSet.union E₂ E') P := by
  unfold fupd
  iintro H ⟨Hw, HE⟩
  icases (wsat_union hSS').1 $$ Hw with ⟨HwS, HwS'⟩
  icases (ownE_union hE').1 $$ HE with ⟨HE, HE'⟩
  imod H $$ [$HwS $HE] with ⟨HwS, HE, HP⟩
  ihave %hE₂ := ownE_disjoint $$ [$HE $HE']
  imodintro
  isplitl [HwS HwS']
  · iapply (wsat_union hSS').2
    isplitl [HwS]
    · iexact HwS
    · iexact HwS'
  isplitl [HE HE']
  · iapply (ownE_union hE₂).2
    isplitl [HE]
    · iexact HE
    · iexact HE'
  · iexact HP

theorem fupd_lift_domain {S' : NSet Nm} (hSS' : NSet.Disjoint S S') :
    fupd S d E₁ E₂ P ⊢ fupd (NSet.union S S') d E₁ E₂ P := by
  have h := fupd_lift (d := d) (E₁ := E₁) (E₂ := E₂) (P := P) hSS' (NSet.disjoint_empty E₁)
  rwa [NSet.union_empty, NSet.union_empty] at h

variable {S' : NSet Nm} in
theorem fupd_mono_domain {E₁ E₂ : NSet Nm} {P : PROP} (h : NSet.Subset S S') :
    fupd S d E₁ E₂ P ⊢ fupd S' d E₁ E₂ P := by
  have := fupd_lift_domain (d := d) (E₁ := E₁) (E₂ := E₂) (P := P) (S' := NSet.diff S' S)
    NSet.disjoint_diff_right
  rwa [NSet.union_diff_of_subset h] at this

end lift

section locality

omit [BIAffine PROP]

variable {d' : K → PROP} {E₁ E₂ : NSet Nm} {P : PROP}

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

/-! ## A derived mask law -/

section derived

omit [BIAffine PROP]

variable {E₁ E₂ : NSet Nm} {P : PROP}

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
