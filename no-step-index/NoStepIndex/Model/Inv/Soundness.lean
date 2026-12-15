import NoStepIndex.Model.Inv.FUpd
import NoStepIndex.Model.Logic.Own

/-! # Soundness of masked updates

The model half of adequacy, which does not depend on the model of the registry. In a logic where
a basic update of a pure fact proves the fact (`BUpdPure`, every `Pred M`), a pure fact proved
under a masked update over `S` from the full mask is true, from a premise `Initial S P`: `P`
holds in some world together with the registry at its start over `S`
(`fupd_soundness_of_holds`). Each model proves the premise for the ownership of a valid base
(`initial_ownBase`, `Flat.initial_ownB`). -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry

/-- A basic update of a pure fact proves the fact. -/
class BUpdPure (PROP : Type _) [BI PROP] [BIUpdate PROP] : Prop where
  /-- A basic update of a pure fact proves the fact. -/
  bupd_pure (φ : Prop) : (iprop(|==> ⌜φ⌝) : PROP) ⊢ ⌜φ⌝

export BUpdPure (bupd_pure)

instance Pred.bupdPure {M : Type _} [UORA M] : BUpdPure (Pred M) where
  bupd_pure _ x hx := by
    obtain ⟨hv, hf⟩ := Pred.bupd_holds.mp hx
    obtain ⟨_, _, hφ, _⟩ := hf ORA.unit (by rw [ORA.unit_right_id]; exact hv)
    exact ⟨hφ, hv⟩

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [BUpdPure PROP]
  {Nm K : Type _} [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP} {E : NSet Nm}

omit [BIAffine PROP] in
theorem fupd_pure_elim {φ : Prop} :
    fupd S d E E iprop(⌜φ⌝) ∗ wsat S d ∗ ownE E ⊢ (iprop(⌜φ⌝) : PROP) :=
  wand_elim_left.trans <| (bupd_mono (sep_elim_right.trans sep_elim_right)).trans (bupd_pure φ)

theorem fupd_pure_forall {α : Sort _} {φ : α → Prop} :
    (iprop(∀ a, fupd S d E E iprop(⌜φ a⌝)) : PROP) ⊢ fupd S d E E iprop(⌜∀ a, φ a⌝) := by
  have h : iprop((∀ a, fupd S d E E iprop(⌜φ a⌝)) ∗ (wsat S d ∗ ownE E)) ⊢
      (iprop(⌜∀ a, φ a⌝) : PROP) :=
    (forall_intro fun a => (sep_mono_left (forall_elim a)).trans fupd_pure_elim).trans
      pure_forall.2
  unfold fupd at h ⊢
  iintro H HE
  ihave %hφ := h $$ [$H $HE]
  icases HE with ⟨HW, HE⟩
  imodintro
  isplitl [HW]
  · iexact HW
  isplitl [HE]
  · iexact HE
  · ipureintro; exact hφ

omit [BUpdPure PROP] in
/-- A pure fact proved by a masked update from `R` is proved with `R` kept: by cases on the
fact, since an update of a false fact proves anything. -/
theorem fupd_pure_keep {R : PROP} {φ : Prop} :
    (R -∗ fupd S d E E iprop(⌜φ⌝)) ∗ R ⊢ fupd S d E E iprop(⌜φ⌝ ∗ R) := by
  by_cases hφ : φ
  · exact sep_elim_right.trans <|
      (emp_sep.2.trans (sep_mono_left (pure_intro hφ))).trans fupd_intro
  · exact wand_elim_left.trans <| fupd_mono <| pure_elim' fun h => (hφ h).elim

omit [BUpdPure PROP] in
theorem fupd_pure_forall_keep {α : Sort _} {R : PROP} {φ : α → Prop} :
    (∀ a, R -∗ fupd S d E E iprop(⌜φ a⌝)) ∗ R ⊢ fupd S d E E iprop(⌜∀ a, φ a⌝ ∗ R) := by
  by_cases hφ : ∀ a, φ a
  · exact sep_elim_right.trans <|
      (emp_sep.2.trans (sep_mono_left (pure_intro hφ))).trans fupd_intro
  · obtain ⟨a, ha⟩ := Classical.not_forall.mp hφ
    exact (sep_mono_left (forall_elim a)).trans <| wand_elim_left.trans <| fupd_mono <|
      pure_elim' fun h => (ha h).elim

section Model
variable {M : Type _} [UCMRA M] {Nm K : Type _} [Registry (Pred M) Nm K]

/-- The premise of adequacy: `P` holds in some world together with the registry at its start, every
name of the domain `S` enabled and none allocated. -/
def Initial (S : NSet Nm) (P : Pred M) : Prop :=
  ∃ w, (iprop(P ∗ pend S NSet.empty ∗ ownE S) : Pred M).holds w

theorem fupd_soundness_of_holds {S E : NSet Nm} {d : K → Pred M} {P : Pred M} {φ : Prop}
    (hP : Initial S P) (h : P ⊢ fupd S d S E iprop(⌜φ⌝)) : φ := by
  obtain ⟨w, hw⟩ := hP
  have H : iprop(P ∗ pend S NSet.empty ∗ ownE S) ⊢ (iprop(⌜φ⌝) : Pred M) := by
    have h' := h
    unfold fupd at h'
    iintro ⟨HP, Hp, HE⟩
    ihave Hw := wsat_of_pend (d := d) $$ Hp
    ihave Hu := h' $$ HP
    iapply bupd_pure
    imod Hu $$ [$Hw $HE] with ⟨_, _, %hφ⟩
    imodintro
    ipureintro
    exact hφ
  exact (Pred.pure_holds.mp (H w hw)).1

end Model

end NoStepIndex
