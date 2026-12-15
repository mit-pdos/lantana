/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.ProofMode
public import NoStepIndex.Model.Tower.Floor
public import NoStepIndex.Model.Tower.HasRank

/-! # The floor of a proposition at a rank, in the proof mode

`floor s P` of `NoStepIndex` fits at `s` (`floor_hasRank`), and `FitsBelow s P` says that
instance search finds a rank `r ≤ s` for `P` (`FitsBelow.of_hasRank`). The floor commutes with
`∧`, `∨`, `∃` and `∗` (`floor_and`, `floor_or`, `floor_exists`, `floor_sep`). It is a modality
of the proof mode (`modalityFloor`): `imodintro` on a goal `floor s Q` asks that every hypothesis
fit below `s`, `imod` strips the floor of a hypothesis, and the connectives under a floor are
destructed and built under it (`intoSep_floor`, `fromSep_floor`, …). -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI ORA Iris.ProofMode NoStepIndex

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

instance floor_hasRank {s : I} {P : NoStepIndex.IProp I B GF} : HasRank (floor s P) s :=
  ⟨fits_floor⟩

/-- `P` fits at `s`, found by instance search: the condition of the introduction rule of the
floor modality on the hypotheses of the context. -/
class FitsBelow (s : I) (P : NoStepIndex.IProp I B GF) : Prop where
  /-- `P` fits at `s`. -/
  fits : Fits s P

/-- A proposition fits at every rank above the rank found for it. -/
instance FitsBelow.of_hasRank {r s : I} {P : NoStepIndex.IProp I B GF} [HasRank P r]
    [h : RankLe r s] : FitsBelow s P :=
  ⟨HasRank.fits_of_le h.le⟩

variable {s : I} {P Q : NoStepIndex.IProp I B GF}

instance floor_persistent [Persistent P] : Persistent (floor s P) where
  persistent w hw := by
    obtain ⟨hv, hP⟩ := floor_holds_sect.mp hw
    have hP' := (Pred.persistently_holds.mp (Persistent.persistent (P := P) _ hP)).2
    refine Pred.persistently_holds.mpr ⟨hv, floor_holds_sect.mpr ⟨valid_core hv, ?_⟩⟩
    rwa [proj_core, sect_core]

/-- A world below a truncation is below its own truncation: its ghost state from `s` on is below
the unit. -/
private theorem ord_sect_proj_of_ord_sect {a : World I B GF} {h : Hlt B GF s} (ha : a ≼ₒ sect s h) :
    a ≼ₒ sect s (proj s a) := by
  refine World.ord_iff.mpr ⟨ord_refl _, fun t => ?_⟩
  by_cases ht : t < s
  · rw [sect_eq_glue, glue_snd_of_lt _ _ ht]
    exact ord_refl _
  · have h' := (World.ord_iff.mp ha).2 t
    rw [sect_eq_glue, glue_snd_of_not_lt _ _ ht] at h' ⊢
    exact h'

theorem floor_and : floor s iprop(P ∧ Q) ⊣⊢ iprop(floor s P ∧ floor s Q) :=
  Pred.bientails_iff.mpr fun w => by
    simp only [floor_holds_sect, Pred.and_holds]
    exact ⟨fun ⟨hv, hP, hQ⟩ => ⟨⟨hv, hP⟩, hv, hQ⟩, fun ⟨⟨hv, hP⟩, _, hQ⟩ => ⟨hv, hP, hQ⟩⟩

theorem floor_or : floor s iprop(P ∨ Q) ⊣⊢ iprop(floor s P ∨ floor s Q) :=
  Pred.bientails_iff.mpr fun w => by
    simp only [floor_holds_sect, Pred.or_holds]
    exact ⟨fun ⟨hv, h⟩ => h.imp (⟨hv, ·⟩) (⟨hv, ·⟩),
      fun h => h.elim (fun ⟨hv, hP⟩ => ⟨hv, .inl hP⟩) (fun ⟨hv, hQ⟩ => ⟨hv, .inr hQ⟩)⟩

theorem floor_exists {α : Sort _} {Ψ : α → NoStepIndex.IProp I B GF} :
    floor s iprop(∃ a, Ψ a) ⊣⊢ iprop(∃ a, floor s (Ψ a)) :=
  Pred.bientails_iff.mpr fun w => by
    simp only [floor_holds_sect, Pred.exists_holds]
    exact ⟨fun ⟨hv, a, h⟩ => ⟨a, hv, h⟩, fun ⟨a, hv, h⟩ => ⟨hv, a, h⟩⟩

theorem floor_sep_intro : iprop(floor s P ∗ floor s Q) ⊢ floor s iprop(P ∗ Q) :=
  floor_intro (fits_floor.sep fits_floor) (sep_mono floor_elim floor_elim)

/-- A split of the truncated world is a split of the truncations of its pieces, the second one
with the upper ghost state of the world glued on. -/
theorem floor_sep_elim : floor s iprop(P ∗ Q) ⊢ iprop(floor s P ∗ floor s Q) := fun w hw => by
  obtain ⟨hv, hPQ⟩ := floor_holds_sect.mp hw
  obtain ⟨-, x₁, x₂, hle, hP, hQ⟩ := Pred.sep_holds.mp hPQ
  have hx₁ : ✓ x₁ := P.holds_valid hP
  have hx₂ : ✓ x₂ := Q.holds_valid hQ
  have h₁ : x₁ ≼ₒ sect s (proj s w) := ord_trans (IncOrd.inc_ord (inc_op_left x₁ x₂)) hle
  have h₂ : x₂ ≼ₒ sect s (proj s w) := ord_trans (IncOrd.inc_ord (inc_op_right x₁ x₂)) hle
  refine Pred.sep_holds.mpr ⟨hv, sect s (proj s x₁), glue s (proj s x₂) w, ?_, ?_, ?_⟩
  · rw [sect_eq_glue, ← glue_op, unit_left_id, ← proj_op]
    have h := glue_mono_ord (r := s) (proj_mono_ord (r := s) hle) (ord_refl w)
    rwa [proj_sect_proj, glue_proj] at h
  · refine floor_holds_sect.mpr ⟨sect_valid (proj_valid hx₁), ?_⟩
    rw [proj_sect]
    exact P.mono hP (ord_sect_proj_of_ord_sect h₁) (sect_valid (proj_valid hx₁))
  · refine floor_holds_sect.mpr ⟨glue_valid (proj_valid hx₂) hv, ?_⟩
    rw [proj_glue]
    exact Q.mono hQ (ord_sect_proj_of_ord_sect h₂) (sect_valid (proj_valid hx₂))

theorem floor_sep : floor s iprop(P ∗ Q) ⊣⊢ iprop(floor s P ∗ floor s Q) :=
  ⟨floor_sep_elim, floor_sep_intro⟩

theorem floor_of_fitsBelow [h : FitsBelow s P] : P ⊢ floor s P := floor_intro h.fits .rfl

/-! ## The modality -/

/-- The floor modality of the proof mode: introduced on a context whose hypotheses all fit below
`s`, found by instance search (`FitsBelow`), on both the spatial and the intuitionistic
context. -/
def modalityFloor (s : I) :
    Modality (NoStepIndex.IProp I B GF) (NoStepIndex.IProp I B GF) where
  M := floor s
  action _ := .forall (FitsBelow s)
  spec _ := fun _ hP => floor_intro hP.fits.intuitionisticallyIf .rfl
  emp := floor_intro (fits_emp s) .rfl
  mono := floor_mono
  sep := floor_sep_intro

/-- `imodintro` on the goal `floor s Q`. -/
instance fromModal_floor (io : InOut) (s : I) (P : NoStepIndex.IProp I B GF) :
    FromModal io (modalityFloor s) True (floor s P) (floor s P) P where
  from_modal _ := .rfl

/-- `imod H` strips the floor of a hypothesis, keeping it intuitionistic if it was. -/
instance elimModal_floor (p : Bool) (io : InOut) (s : I) (P Q : NoStepIndex.IProp I B GF) :
    ElimModal True p io p (floor s P) P Q Q where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_mono floor_elim)).trans wand_elim_right

set_option synthInstance.checkSynthOrder false in
/-- A hypothesis `floor s P` closes what `P` closes (`iexact`, `iassumption`). -/
instance fromAssumption_floor (p : Bool) (s : I) (P Q : NoStepIndex.IProp I B GF)
    [h : FromAssumption p .in P Q] : FromAssumption p .in (floor s P) Q where
  from_assumption := (intuitionisticallyIf_mono floor_elim).trans h.1

/-- A hypothesis `floor s P` is applied as `P` (`iapply`, `ispecialize`). -/
instance intoWand_floor (p q : Bool) (m : WandMode) (s : I) (R P Q : NoStepIndex.IProp I B GF)
    [h : IntoWand p q R m P Q] : IntoWand p q (floor s R) m P Q where
  into_wand := (intuitionisticallyIf_mono floor_elim).trans h.1

/-- A floor of `∗` is destructed under the floor. -/
instance intoSep_floor (s : I) (P Q₁ Q₂ : NoStepIndex.IProp I B GF) [h : IntoSep P Q₁ Q₂] :
    IntoSep (floor s P) (floor s Q₁) (floor s Q₂) where
  into_sep := (floor_mono h.1).trans floor_sep.1

/-- A floor of `∃` is destructed under the floor. -/
instance intoExists_floor (s : I) (P : NoStepIndex.IProp I B GF) {α : Sort _}
    (Φ : α → NoStepIndex.IProp I B GF) [h : IntoExists P Φ] :
    IntoExists (floor s P) (fun a => floor s (Φ a)) where
  into_exists := (floor_mono h.1).trans floor_exists.1

/-- A floor of `∨` is destructed under the floor. -/
instance intoOr_floor (s : I) (P Q₁ Q₂ : NoStepIndex.IProp I B GF) [h : IntoOr P Q₁ Q₂] :
    IntoOr (floor s P) (floor s Q₁) (floor s Q₂) where
  into_or := (floor_mono h.1).trans floor_or.1

/-- The pure content of a floor. -/
instance intoPure_floor (s : I) (P : NoStepIndex.IProp I B GF) (φ : Prop) [h : IntoPure P φ] :
    IntoPure (floor s P) φ where
  into_pure := floor_elim.trans h.1

/-- A goal `floor s P` is proved from the pure content of `P` (`ipureintro`, `itrivial`): a pure
proposition fits at every rank. -/
instance fromPure_floor (a : Bool) (io : InOut) (s : I) (P : NoStepIndex.IProp I B GF)
    (φ : Prop) [h : FromPure a P io φ] : FromPure a (floor s P) io φ where
  from_pure := by
    cases a
    · exact floor_intro (fits_pure s φ) h.1
    · exact floor_intro (fits_pure s φ).affinely h.1

/-- A goal `floor s P` for an existential `P` is built under the floor (`iexists`). -/
instance fromExists_floor (s : I) (P : NoStepIndex.IProp I B GF) {α : Sort _}
    (Φ : α → NoStepIndex.IProp I B GF) [h : FromExists P Φ] :
    FromExists (floor s P) (fun a => floor s (Φ a)) where
  from_exists := floor_exists.2.trans (floor_mono h.1)

/-- A goal `floor s P` for a `∗` is split under the floor (`isplitl`, `isplitr`). -/
instance fromSep_floor (s : I) (P Q₁ Q₂ : NoStepIndex.IProp I B GF) [h : FromSep P Q₁ Q₂] :
    FromSep (floor s P) (floor s Q₁) (floor s Q₂) where
  from_sep := floor_sep_intro.trans (floor_mono h.1)

/-- A goal `floor s P` for a `∧` is split under the floor (`isplit`). -/
instance fromAnd_floor (s : I) (P Q₁ Q₂ : NoStepIndex.IProp I B GF) [h : FromAnd P Q₁ Q₂] :
    FromAnd (floor s P) (floor s Q₁) (floor s Q₂) where
  from_and := floor_and.2.trans (floor_mono h.1)

/-- A goal `floor s P` for a `∨` chooses under the floor (`ileft`, `iright`). -/
instance fromOr_floor (s : I) (P Q₁ Q₂ : NoStepIndex.IProp I B GF) [h : FromOr P Q₁ Q₂] :
    FromOr (floor s P) (floor s Q₁) (floor s Q₂) where
  from_or := floor_or.2.trans (floor_mono h.1)

/-- A hypothesis that fits below `s` proves its own floor (`iexact`, `iassumption`). The rest of
the context is not involved, so it need not fit. -/
instance fromAssumption_into_floor (p : Bool) (s : I) (P : NoStepIndex.IProp I B GF)
    [h : FitsBelow s P] : FromAssumption p .in P (floor s P) where
  from_assumption := intuitionisticallyIf_elim.trans floor_of_fitsBelow

end

end Lantana
