import NoStepIndex.Model.Inv.FUpd
import NoStepIndex.Model.Logic.Own

/-! # Soundness of masked updates

The model half of adequacy. `BUpdPure PROP`: a basic update of a pure fact proves the fact
(`bupd_pure`); it holds in every `Pred M`, which evaluates propositions at valid elements. Under
it, a family of masked updates of pure facts gives the conjunction of the facts
(`fupd_pure_forall`).

In a logic `Pred M` with a registry, the premise of adequacy is `Initial S P`: `P` holds in some
world together with the registry at its start over the domain `S`. A pure fact proved under a
masked update over `S`, from the full mask `S`, from such a premise, is true
(`fupd_soundness_of_holds`): the half of adequacy that does not depend on the model of the
registry. Each model proves the premise for the ownership of a valid base at its initial world
(`initial_ownBase`, `Model/InvTower/Registry.lean`; `Flat.initial_ownB`, `Model/Inv/Flat.lean`). -/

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
/-- A pure fact proved by a masked update from world satisfaction and the tokens of `E`. -/
theorem fupd_pure_elim {φ : Prop} :
    fupd S d E E iprop(⌜φ⌝) ∗ wsat S d ∗ ownE E ⊢ (iprop(⌜φ⌝) : PROP) :=
  wand_elim_left.trans <| (bupd_mono (sep_elim_right.trans sep_elim_right)).trans (bupd_pure φ)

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

section Model
variable {M : Type _} [UCMRA M] {Nm K : Type _} [Registry (Pred M) Nm K]

/-- The premise of adequacy: `P` holds in some world together with the registry at its start, every
name of the domain `S` enabled and none allocated. -/
def Initial (S : NSet Nm) (P : Pred M) : Prop :=
  ∃ w, (iprop(P ∗ pend S NSet.empty ∗ ownE S) : Pred M).holds w

/-- Adequacy of masked updates in any logic `Pred M` with a registry: a pure fact proved under a
masked update over the domain `S`, from the full mask `S` to any mask `E`, from an initial premise
`P`, is true. -/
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
    imod Hu $$ [Hw HE] with ⟨_, _, %hφ⟩
    · isplitl [Hw]
      · iexact Hw
      · iexact HE
    imodintro
    ipureintro
    exact hφ
  exact (Pred.pure_holds.mp (H w hw)).1

end Model

end NoStepIndex
