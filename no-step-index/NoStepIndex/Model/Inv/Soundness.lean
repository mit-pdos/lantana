module

public import NoStepIndex.Model.Inv.FUpd
public import NoStepIndex.Model.Logic.Own

/-! # Soundness of masked updates

The model half of adequacy, which does not depend on the model of the registry. In a logic where
a basic update of a pure fact proves the fact (`BUpdPure`, every `Pred M`), a pure fact proved
under a masked update over `S` from the full mask is true, from a premise `Initial S P`: `P`
holds in some world together with the registry at its start over `S`
(`fupd_soundness_of_holds`). The decoder is chosen after a basic update, so that it may read the
ghost names allocated there. Each model proves the premise for the ownership of a valid base
(`initial_ownBase`; on the flat world of the examples, `Inv.Flat.initial_ownBase`). -/

@[expose] public section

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

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [BUpdPure PROP] {Nm K : Type _}
  [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP} {E : NSet Nm}

theorem fupd_pure_elim {φ : Prop} :
    fupd S d E E iprop(⌜φ⌝) ∗ wsat S d ∗ ownE E ⊢ (iprop(⌜φ⌝) : PROP) :=
  wand_elim_left.trans <| (bupd_mono (sep_elim_right.trans sep_elim_right)).trans (bupd_pure φ)

omit [BUpdPure PROP] in
/-- The hypothesis of soundness and adequacy, from a decoder fixed in advance. -/
theorem bupd_exists_intro_trans {α : Sort _} {P : PROP} {Ψ : α → PROP} (a : α) (h : P ⊢ Ψ a) :
    P ⊢ |==> ∃ a, Ψ a :=
  (exists_intro_trans a h).trans bupd_intro

section Model
variable {M : Type _} [UCMRA M] {Nm K : Type _} [Registry (Pred M) Nm K]

/-- The premise of adequacy: `P` holds in some world together with the registry at its start, every
name of the domain `S` enabled and none allocated. -/
def Initial (S : NSet Nm) (P : Pred M) : Prop :=
  ∃ w, (iprop(P ∗ pend S NSet.empty ∗ ownE S) : Pred M).holds w

theorem fupd_soundness_of_holds {S E : NSet Nm} {P : Pred M} {φ : Prop} (hP : Initial S P)
    (h : P ⊢ |==> ∃ d : K → Pred M, fupd S d S E iprop(⌜φ⌝)) : φ := by
  obtain ⟨w, hw⟩ := hP
  have H : iprop(P ∗ pend S NSet.empty ∗ ownE S) ⊢ (iprop(⌜φ⌝) : Pred M) := by
    have h' := h
    unfold fupd at h'
    iintro ⟨HP, Hp, HE⟩
    iapply bupd_pure
    imod h' $$ HP with ⟨%d, Hu⟩
    ihave Hw := wsat_of_pend (d := d) $$ Hp
    imod Hu $$ [$Hw $HE] with ⟨_, _, %hφ⟩
    imodintro
    ipureintro
    exact hφ
  exact (Pred.pure_holds.mp (H w hw)).1

end Model

end NoStepIndex

end
