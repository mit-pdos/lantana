import NoStepIndex.Inv.FUpd
import NoStepIndex.Logic.Own

/-! # Pure facts under updates

`BUpdPure PROP`: a basic update of a pure fact proves the fact (`bupd_pure`); it holds in every
`Pred M`, which evaluates propositions at valid elements. Under it, a masked update of a pure
fact can be run hypothetically, keeping the resources it was run from (`fupd_pure_keep`), and a
family of such updates gives the conjunction of the facts (`fupd_pure_forall`,
`fupd_pure_forall_keep`).

In a logic `Pred M` with a registry, a pure fact proved under a masked update over a domain `S`,
from the full mask `S`, from a premise that holds together with the pending cells and the enabled
tokens of all of `S`, is true (`fupd_soundness_of_holds`): the half of adequacy that does not
depend on the model of the registry. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry

/-- A basic update of a pure fact proves the fact. -/
class BUpdPure (PROP : Type _) [BI PROP] [BIUpdate PROP] : Prop where
  bupd_pure (φ : Prop) : (iprop(|==> ⌜φ⌝) : PROP) ⊢ ⌜φ⌝

instance Pred.bupdPure {M : Type _} [UORA M] : BUpdPure (Pred M) where
  bupd_pure _ x hx := by
    obtain ⟨hv, hf⟩ := Pred.bupd_holds.mp hx
    obtain ⟨_, _, hφ, _⟩ := hf ORA.unit (by rw [ORA.unit_right_id]; exact hv)
    exact ⟨hφ, hv⟩

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [BUpdPure PROP]
  {Nm K : Type _} [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP} {E : NSet Nm}

omit [BIAffine PROP] in
/-- A basic update of a pure fact proves the fact. -/
theorem bupd_pure (φ : Prop) : (iprop(|==> ⌜φ⌝) : PROP) ⊢ ⌜φ⌝ := BUpdPure.bupd_pure φ

omit [BIAffine PROP] in
/-- A pure fact proved by a masked update from world satisfaction and the tokens of `E`. -/
theorem fupd_pure_elim {φ : Prop} :
    fupd S d E E iprop(⌜φ⌝) ∗ wsat S d ∗ ownE E ⊢ (iprop(⌜φ⌝) : PROP) :=
  wand_elim_left.trans <| (bupd_mono (sep_elim_right.trans sep_elim_right)).trans (bupd_pure φ)

/-- The hypothetical run: a pure fact proved by a masked update from `R` holds, and `R` is
kept. -/
theorem fupd_pure_keep {R : PROP} {φ : Prop} :
    (R -∗ fupd S d E E iprop(⌜φ⌝)) ∗ R ⊢ fupd S d E E iprop(⌜φ⌝ ∗ R) := by
  have h : iprop((R -∗ fupd S d E E iprop(⌜φ⌝)) ∗ R ∗ (wsat S d ∗ ownE E)) ⊢ ⌜φ⌝ :=
    (sep_assoc.2.trans (sep_mono_left wand_elim_left)).trans fupd_pure_elim
  unfold fupd at h ⊢
  iintro ⟨Hw, HR⟩ HE
  ihave %hφ := h $$ [Hw HR HE]
  · isplitl [Hw]
    · iexact Hw
    isplitl [HR]
    · iexact HR
    · iexact HE
  icases HE with ⟨HW, HE⟩
  imodintro
  isplitl [HW]
  · iexact HW
  isplitl [HE]
  · iexact HE
  isplitr
  · ipureintro; exact hφ
  · iexact HR

/-- A family of masked updates of pure facts is a masked update of their conjunction. -/
theorem fupd_pure_forall {α : Sort _} {φ : α → Prop} :
    (iprop(∀ a, fupd S d E E iprop(⌜φ a⌝)) : PROP) ⊢ fupd S d E E iprop(⌜∀ a, φ a⌝) := by
  have h : iprop((∀ a, fupd S d E E iprop(⌜φ a⌝)) ∗ (wsat S d ∗ ownE E)) ⊢
      (iprop(⌜∀ a, φ a⌝) : PROP) :=
    (forall_intro fun a => (sep_mono_left (forall_elim a)).trans fupd_pure_elim).trans
      pure_forall.2
  unfold fupd at h ⊢
  iintro H HE
  ihave %hφ := h $$ [H HE]
  · isplitl [H]
    · iexact H
    · iexact HE
  icases HE with ⟨HW, HE⟩
  imodintro
  isplitl [HW]
  · iexact HW
  isplitl [HE]
  · iexact HE
  · ipureintro; exact hφ

/-- The hypothetical runs of a family, from one resource `R`, which is kept. -/
theorem fupd_pure_forall_keep {α : Sort _} {R : PROP} {φ : α → Prop} :
    (∀ a, R -∗ fupd S d E E iprop(⌜φ a⌝)) ∗ R ⊢ fupd S d E E iprop(⌜∀ a, φ a⌝ ∗ R) := by
  refine Entails.trans ?_ fupd_pure_keep
  iintro ⟨H, HR⟩
  isplitl [H]
  · iintro HR
    iapply fupd_pure_forall
    iintro %a
    iapply H $$ HR
  · iexact HR

/-- Adequacy of masked updates in any logic `Pred M` with a registry: a pure fact proved under a
masked update over the domain `S`, from the full mask `S` to any mask `E`, from a premise `P` that
holds together with the pending cells and the enabled tokens of all of `S`, is true. -/
theorem fupd_soundness_of_holds {M : Type _} [UCMRA M] {Nm K : Type _}
    [Registry (Pred M) Nm K] {S E : NSet Nm} {d : K → Pred M} {P : Pred M} {φ : Prop}
    (hP : ∃ w, (iprop(P ∗ pend S NSet.empty ∗ ownE S) : Pred M).holds w)
    (h : P ⊢ fupd S d S E iprop(⌜φ⌝)) : φ := by
  obtain ⟨w, hw⟩ := hP
  have H : iprop(P ∗ pend S NSet.empty ∗ ownE S) ⊢ (iprop(⌜φ⌝) : Pred M) := by
    have h' := h
    unfold fupd at h'
    iintro ⟨HP, Hp, HE⟩
    ihave Hw := wsat_of_pend (d := d) $$ Hp
    ihave Hu := h' $$ HP
    iapply bupd_pure
    imod Hu $$ [Hw HE] with ⟨_, _, %hφ⟩
    · isplitl [Hw]
      · iexact Hw
      · iexact HE
    imodintro
    ipureintro
    exact hφ
  exact (Pred.pure_holds.mp (H w hw)).1

end NoStepIndex
