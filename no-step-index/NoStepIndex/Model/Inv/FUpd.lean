module

public import NoStepIndex.Model.Inv.WSat

/-! # Masked updates without a later

`fupd β d E₁ E₂ P`, the masked update under the bound `β` at the decoder `d`, from the mask `E₁`
to the mask `E₂`: from world satisfaction over the cells under `β` and the enabled tokens of `E₁`,
a basic update to world satisfaction, the enabled tokens of `E₂` and `P`, as Iris-Lean's
`uPred_fupd` (`docs/two-foundations.md` §2). There is no except-zero modality, as there is no
later. The masks do not depend on the bound: the full mask is `NSet.univ` under every bound.
Beside the laws of Iris's fancy update: the updates of the pure facts of a family are one update
of all of them, and a pure fact proved from a resource is proved with the resource kept
(`fupd_pure_forall`, `fupd_pure_keep`); the enabled tokens of a difference of masks leave the mask
and join it (`fupd_ownE_diff`, `ownE_diff_fupd`); and an update under a bound is one under every
larger bound, with both masks kept (`fupd_mono_bound`), which `imod` applies
(`elimModal_fupd_bound`): world satisfaction over the cells under the larger bound is that over
the cells under the smaller one and over the rest (`wsat_union`), which is framed. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- The masked update under the bound `β` at the decoder `d`, from the mask `E₁` to the mask
`E₂`. -/
def fupd (β : Bound I) (d : Label I B GF U → IProp I B GF) (E₁ E₂ : NSet Name)
    (P : IProp I B GF) : IProp I B GF :=
  iprop(wsat (below β) d ∗ ownE E₁ -∗ |==> (wsat (below β) d ∗ ownE E₂ ∗ P))

theorem fupd_eq (β : Bound I) (d : Label I B GF U → IProp I B GF) (E₁ E₂ : NSet Name)
    (P : IProp I B GF) :
    fupd β d E₁ E₂ P = iprop(wsat (below β) d ∗ ownE E₁ -∗ |==> (wsat (below β) d ∗ ownE E₂ ∗ P)) :=
  rfl

variable {β : Bound I} {d : Label I B GF U → IProp I B GF}

section laws

variable {E E₁ E₂ E₃ : NSet Name} {P Q R : IProp I B GF}

theorem bupd_fupd : (|==> P) ⊢ fupd β d E E P := by
  unfold fupd
  iintro HP ⟨Hw, HE⟩
  imod HP
  imodintro
  iframe

theorem fupd_intro : P ⊢ fupd β d E E P :=
  BIUpdate.intro.trans bupd_fupd

theorem fupd_mono (h : P ⊢ Q) : fupd β d E₁ E₂ P ⊢ fupd β d E₁ E₂ Q :=
  wand_mono_right (bupd_mono (sep_mono_right (sep_mono_right h)))

theorem fupd_trans : fupd β d E₁ E₂ (fupd β d E₂ E₃ P) ⊢ fupd β d E₁ E₃ P := by
  unfold fupd
  iintro H Hw
  imod H $$ Hw with ⟨Hw, HE, H⟩
  iapply H $$ [$Hw $HE]

theorem fupd_frame_right : fupd β d E₁ E₂ P ∗ R ⊢ fupd β d E₁ E₂ iprop(P ∗ R) := by
  unfold fupd
  iintro ⟨H, HR⟩ Hw
  imod H $$ Hw with ⟨Hw, HE, HP⟩
  imodintro
  iframe

theorem fupd_frame_left : R ∗ fupd β d E₁ E₂ P ⊢ fupd β d E₁ E₂ iprop(R ∗ P) :=
  sep_comm.1.trans <| fupd_frame_right.trans <| fupd_mono sep_comm.1

theorem fupd_elim (h : Q ⊢ fupd β d E₂ E₃ P) : fupd β d E₁ E₂ Q ⊢ fupd β d E₁ E₃ P :=
  (fupd_mono h).trans fupd_trans

theorem fupd_sep : fupd β d E E P ∗ fupd β d E E Q ⊢ fupd β d E E iprop(P ∗ Q) :=
  fupd_frame_left.trans <| (fupd_mono fupd_frame_right).trans fupd_trans

theorem fupd_or : fupd β d E₁ E₂ P ∨ fupd β d E₁ E₂ Q ⊢ fupd β d E₁ E₂ iprop(P ∨ Q) :=
  or_elim (fupd_mono or_intro_l) (fupd_mono or_intro_r)

theorem fupd_exists {A : Sort _} {Φ : A → IProp I B GF} :
    (∃ a, fupd β d E₁ E₂ (Φ a)) ⊢ fupd β d E₁ E₂ iprop(∃ a, Φ a) :=
  exists_elim fun a => fupd_mono (exists_intro a)

theorem fupd_mask_intro_subset (h : E₂ ⊆ E₁) : P ⊢ fupd β d E₁ E₂ (fupd β d E₂ E₁ P) := by
  unfold fupd
  iintro HP ⟨Hw, HE⟩
  icases (ownE_diff_sep h).1 $$ HE with ⟨HF, HE⟩
  imodintro
  iframe Hw HE
  iintro ⟨Hw, HE⟩
  ihave HE := (ownE_diff_sep h).2 $$ [$HF $HE]
  imodintro
  iframe

theorem fupd_mask_subset (h : E₂ ⊆ E₁) : ⊢ fupd β d E₁ E₂ (fupd β d E₂ E₁ emp) :=
  fupd_mask_intro_subset h

/-- The mask goes from `E₁` to `E₂ ⊆ E₁`, with the enabled tokens of the difference. -/
theorem fupd_ownE_diff (h : E₂ ⊆ E₁) : ⊢ fupd β d E₁ E₂ (ownE (E₁ \ E₂)) := by
  unfold fupd
  iintro ⟨Hw, HE⟩
  icases (ownE_diff_sep h).1 $$ HE with ⟨HD, HE⟩
  imodintro
  iframe

/-- The enabled tokens of the difference take the mask from `E₂ ⊆ E₁` to `E₁`. -/
theorem ownE_diff_fupd (h : E₂ ⊆ E₁) : ownE (E₁ \ E₂) ⊢ fupd β d E₂ E₁ emp := by
  unfold fupd
  iintro HD ⟨Hw, HE⟩
  ihave HE := (ownE_diff_sep h).2 $$ [$HD $HE]
  imodintro
  iframe

end laws

/-! ## Pure facts -/

section pure

variable {E : NSet Name} {R : IProp I B GF}

/-- Masked updates of each fact of a family are one masked update of all of them, by cases on
whether they all hold: an update of a false fact proves anything. -/
theorem fupd_pure_forall {α : Sort _} {φ : α → Prop} :
    (iprop(∀ a, fupd β d E E iprop(⌜φ a⌝)) : IProp I B GF) ⊢ fupd β d E E iprop(⌜∀ a, φ a⌝) := by
  by_cases hφ : ∀ a, φ a
  · exact (pure_intro hφ).trans fupd_intro
  · obtain ⟨a, ha⟩ := Classical.not_forall.mp hφ
    exact (forall_elim a).trans <| fupd_mono <| pure_elim' fun h => (ha h).elim

/-- A pure fact proved by a masked update from `R` is proved with `R` kept, by cases on the
fact. -/
theorem fupd_pure_keep {φ : Prop} :
    (R -∗ fupd β d E E iprop(⌜φ⌝)) ∗ R ⊢ fupd β d E E iprop(⌜φ⌝ ∗ R) := by
  by_cases hφ : φ
  · exact sep_elim_right.trans <|
      (emp_sep.2.trans (sep_mono_left (pure_intro hφ))).trans fupd_intro
  · exact wand_elim_left.trans <| fupd_mono <| pure_elim' fun h => (hφ h).elim

theorem fupd_pure_forall_keep {α : Sort _} {φ : α → Prop} :
    (∀ a, R -∗ fupd β d E E iprop(⌜φ a⌝)) ∗ R ⊢ fupd β d E E iprop(⌜∀ a, φ a⌝ ∗ R) := by
  by_cases hφ : ∀ a, φ a
  · exact sep_elim_right.trans <|
      (emp_sep.2.trans (sep_mono_left (pure_intro hφ))).trans fupd_intro
  · obtain ⟨a, ha⟩ := Classical.not_forall.mp hφ
    exact (sep_mono_left (forall_elim a)).trans <| wand_elim_left.trans <| fupd_mono <|
      pure_elim' fun h => (ha h).elim

end pure

/-! ## Under a larger bound -/

section MonoBound

variable {β' : Bound I} {E₁ E₂ : NSet Name} {P : IProp I B GF}

/-- A masked update under a bound is one under every larger bound, with both masks kept: world
satisfaction over the cells under `β'` and not under `β` is framed. -/
theorem fupd_mono_bound [h : BoundLe β β'] : fupd β d E₁ E₂ P ⊢ fupd β' d E₁ E₂ P := by
  have hw : wsat (below β') d ⊣⊢ wsat (below β) d ∗ wsat (below β' \ below β) d := by
    have := wsat_union (d := d) (disjoint_diff_right (s₁ := below β) (s₂ := below β'))
    rwa [subset_union_diff h.subset] at this
  unfold fupd
  iintro H ⟨Hw, HE⟩
  icases hw.1 $$ Hw with ⟨Hw, Hw'⟩
  imod H $$ [$Hw $HE] with ⟨Hw, HE, HP⟩
  ihave Hw := hw.2 $$ [$Hw $Hw']
  imodintro
  iframe

end MonoBound

/-! ## Proof-mode instances -/

section ProofMode

variable {E E₁ E₂ E₃ : NSet Name}

/-- `imod` on a masked update in a masked-update goal under the same bound and decoder: the goal's
starting mask must be the hypothesis's starting mask, and becomes its final mask. -/
instance (priority := high) elimModal_fupd_fupd (p : Bool) (io : InOut) (P Q : IProp I B GF) :
    ElimModal True p io false (fupd β d E₁ E₂ P) P (fupd β d E₁ E₃ Q) (fupd β d E₂ E₃ Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

/-- `imod` on a masked update stated under a smaller bound, in a masked-update goal under a larger
one: the comparison of the bounds is the side condition, found by instance search. The instance
of one bound (`elimModal_fupd_fupd`) takes the case of equal bounds. -/
instance elimModal_fupd_bound {β' : Bound I} (p : Bool) (io : InOut) (P Q : IProp I B GF) :
    ElimModal (BoundLe β β') p io false (fupd β d E₁ E₂ P) P
      (fupd β' d E₁ E₃ Q) (fupd β' d E₂ E₃ Q) where
  elim_modal h := (sep_mono_left (intuitionisticallyIf_elim.trans
    (haveI := h; fupd_mono_bound))).trans <|
      fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

/-- `imod` on a basic update in a masked-update goal. -/
instance elimModal_bupd_fupd (p : Bool) (io : InOut) (P Q : IProp I B GF) :
    ElimModal True p io false iprop(|==> P) P (fupd β d E₁ E₂ Q) (fupd β d E₁ E₂ Q) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

/-- `imodintro` on a masked update with an unchanged mask. -/
instance fromModal_fupd (io : InOut) (P : IProp I B GF) :
    FromModal io modality_id True (fupd β d E E P) (fupd β d E E P) P where
  from_modal _ := by simp [modality_id]; exact fupd_intro

/-- `ihave`/`ispecialize` with a `>` pattern in a masked-update goal. -/
instance addModal_fupd (P Q : IProp I B GF) :
    AddModal (fupd β d E₁ E₁ P) P (fupd β d E₁ E₂ Q) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

/-- `iexact`/`iassumption` into a masked-update goal with an unchanged mask. -/
instance fromAssumption_fupd (p : Bool) (ioP : InOut) (P Q : IProp I B GF)
    [h : FromAssumption p ioP P iprop(|==> Q)] : FromAssumption p ioP P (fupd β d E E Q) where
  from_assumption := h.from_assumption.trans bupd_fupd

/-- `ipureintro` in a masked-update goal with an unchanged mask. -/
instance fromPure_fupd (a : Bool) (io : InOut) (P : IProp I B GF) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a (fupd β d E₁ E₁ P) io φ where
  from_pure := h.from_pure.trans fupd_intro

/-- `isplit` in a masked-update goal with an unchanged mask (the updates run in turn). -/
instance fromSep_fupd (P Q₁ Q₂ : IProp I B GF) [h : FromSep P Q₁ Q₂] :
    FromSep (fupd β d E E P) (fupd β d E E Q₁) (fupd β d E E Q₂) where
  from_sep := fupd_sep.trans (fupd_mono h.from_sep)

/-- `ileft`/`iright` in a masked-update goal. -/
instance fromOr_fupd (P Q₁ Q₂ : IProp I B GF) [h : FromOr P Q₁ Q₂] :
    FromOr (fupd β d E₁ E₂ P) (fupd β d E₁ E₂ Q₁) (fupd β d E₁ E₂ Q₂) where
  from_or := fupd_or.trans (fupd_mono h.from_or)

/-- `iexists` in a masked-update goal. -/
instance fromExists_fupd {A : Sort _} (P : IProp I B GF) (Φ : A → IProp I B GF)
    [h : FromExists P Φ] :
    FromExists (fupd β d E₁ E₂ P) (fun a => fupd β d E₁ E₂ (Φ a)) where
  from_exists := fupd_exists.trans (fupd_mono h.from_exists)

end ProofMode

/-! ## A derived mask law -/

section derived

variable {E₁ E₂ : NSet Name} {P : IProp I B GF}

theorem fupd_mask_mono (h : E₁ ⊆ E₂) : fupd β d E₁ E₁ P ⊢ fupd β d E₂ E₂ P := by
  iintro H
  imod fupd_mask_subset (β := β) (d := d) h with Hclose
  imod H
  imod Hclose
  imodintro
  iexact H

end derived

end NoStepIndex

end
