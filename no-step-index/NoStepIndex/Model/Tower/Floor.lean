import Iris.ProofMode
import NoStepIndex.Model.Tower.HasRank

/-! # The floor of a proposition at a rank

`floor s P := lift s (repr s P)` is the greatest proposition below `P` that fits at `s`
(`docs/two-foundations.md` §2): it fits at `s` (`fits_floor`, and rank inference finds `s` for it,
`HasRank.floor`), entails `P` (`floor_elim`), and is entailed by every context that fits at `s`
and entails `P` (`floor_intro`). On what fits at `s` it is the identity, and the propositions
that fit at `s` are exactly its fixed points (`floor_of_fits`, `Fits.iff_floor_eq`). In the model
it is evaluation at the truncation of the world below `s` (`floor_holds_sect`).

The laws: the floor is monotone in the proposition and in the rank (`floor_mono`, `floor_le`), a
floor at a larger rank disappears under a floor at a smaller one (`floor_floor_of_le`), and it
commutes, as an equivalence, with `∧`, `∨`, `∀`, `∃`, `∗`, `<pers>` and `□` (`floor_and`, ...,
`floor_intuitionistically`); the floor of a persistent proposition is persistent.

In the proof mode `floor s` is a modality (`modalityFloor`): `imodintro` on a goal `floor s Q`
leaves the goal `Q` when every hypothesis fits below `s` (`FitsBelow s`, found by instance search
from `HasRank` and `RankLe`). A hypothesis `floor s P` is used as `P` and destructed under the
floor, a goal `floor s P` is built under the floor whatever the context, and a hypothesis that
fits below `s` proves its own floor. The tests are in
`Examples/Model/Ranks/FloorProofMode.lean`. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Iris.ProofMode

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The floor of `P` at `s`: the lift of its representative at `s`. -/
def floor (s : I) (P : IProp I B GF) : IProp I B GF := lift s (repr s P)

variable {s t : I} {P Q Γ : IProp I B GF}

/-- **The floor is evaluation at the truncation** of the world below `s`. -/
theorem floor_holds_sect {w : World I B GF} :
    (floor s P).holds w ↔ ✓ w ∧ P.holds (sect s (proj s w)) := by
  simp only [floor, lift_holds, toPred_repr]
  constructor
  · rintro ⟨hv, h, hh, hP⟩
    exact ⟨hv, P.mono hP (sect_mono_ord hh) (sect_valid (proj_valid hv))⟩
  · rintro ⟨hv, hP⟩
    exact ⟨hv, proj s w, ord_refl _, hP⟩

theorem fits_floor : Fits s (floor s P) := fits_lift s _

/-- Rank inference finds the rank of a floor. -/
instance HasRank.floor : HasRank (floor s P) s := ⟨fits_floor⟩

theorem floor_elim : floor s P ⊢ P := fun w hw => by
  obtain ⟨hv, hP⟩ := floor_holds_sect.mp hw
  exact P.mono hP (sect_proj_ord s w) hv

/-- The introduction rule: a context that fits at `s` and entails `P` entails its floor. -/
theorem floor_intro (hΓ : Fits s Γ) (h : Γ ⊢ P) : Γ ⊢ floor s P := fun w hw => by
  have hv := Γ.holds_valid hw
  refine floor_holds_sect.mpr ⟨hv, h _ ?_⟩
  exact hΓ _ _ hv (sect_valid (proj_valid hv)) (proj_sect_proj s w).symm hw

theorem floor_of_fits (hP : Fits s P) : floor s P = P := lift_repr hP

/-- A proposition fits at `s` exactly when it is its own floor at `s`: the propositions that fit
at `s` are the fixed points of the floor. -/
theorem Fits.iff_floor_eq : Fits s P ↔ floor s P = P :=
  ⟨floor_of_fits, fun h => h ▸ fits_floor⟩

/-! ## Laws -/

theorem floor_mono (h : P ⊢ Q) : floor s P ⊢ floor s Q :=
  floor_intro fits_floor (floor_elim.trans h)

/-- The floor is monotone in the rank. -/
theorem floor_le (h : s ≤ t) : floor s P ⊢ floor t P :=
  floor_intro (fits_floor.mono h) floor_elim

/-- Under a floor at `s`, a floor at a rank above `s` disappears. (Under a floor at `t`, a floor
at a rank `s ≤ t` stays: `floor_of_fits (fits_floor.mono h)`.) -/
theorem floor_floor_of_le (h : s ≤ t) : floor s (floor t P) = floor s P :=
  Pred.ext (Pred.bientails_iff.mp ⟨floor_mono floor_elim, floor_intro fits_floor (floor_le h)⟩)

/-- Conjunction (an equivalence). -/
theorem floor_and : floor s iprop(P ∧ Q) ⊣⊢ iprop(floor s P ∧ floor s Q) :=
  Pred.bientails_iff.mpr fun w => by
    simp only [floor_holds_sect, Pred.and_holds]
    exact ⟨fun ⟨hv, hP, hQ⟩ => ⟨⟨hv, hP⟩, hv, hQ⟩, fun ⟨⟨hv, hP⟩, _, hQ⟩ => ⟨hv, hP, hQ⟩⟩

/-- Disjunction (an equivalence). -/
theorem floor_or : floor s iprop(P ∨ Q) ⊣⊢ iprop(floor s P ∨ floor s Q) :=
  Pred.bientails_iff.mpr fun w => by
    simp only [floor_holds_sect, Pred.or_holds]
    exact ⟨fun ⟨hv, h⟩ => h.imp (⟨hv, ·⟩) (⟨hv, ·⟩),
      fun h => h.elim (fun ⟨hv, hP⟩ => ⟨hv, .inl hP⟩) (fun ⟨hv, hQ⟩ => ⟨hv, .inr hQ⟩)⟩

/-- Universal quantification (an equivalence). -/
theorem floor_forall {α : Sort _} {Ψ : α → IProp I B GF} :
    floor s iprop(∀ a, Ψ a) ⊣⊢ iprop(∀ a, floor s (Ψ a)) :=
  Pred.bientails_iff.mpr fun w => by
    simp only [floor_holds_sect, Pred.forall_holds]
    exact ⟨fun ⟨hv, _, h⟩ => ⟨hv, fun a => ⟨hv, h a⟩⟩,
      fun ⟨hv, h⟩ => ⟨hv, sect_valid (proj_valid hv), fun a => (h a).2⟩⟩

/-- Existential quantification (an equivalence). -/
theorem floor_exists {α : Sort _} {Ψ : α → IProp I B GF} :
    floor s iprop(∃ a, Ψ a) ⊣⊢ iprop(∃ a, floor s (Ψ a)) :=
  Pred.bientails_iff.mpr fun w => by
    simp only [floor_holds_sect, Pred.exists_holds]
    exact ⟨fun ⟨hv, a, h⟩ => ⟨a, hv, h⟩, fun ⟨a, hv, h⟩ => ⟨hv, a, h⟩⟩

/-- A world below a truncation is below its own truncation: its ghost state from `s` on is below
the unit. -/
theorem ord_sect_proj_of_ord_sect {a : World I B GF} {h : Hlt B GF s} (ha : a ≼ₒ sect s h) :
    a ≼ₒ sect s (proj s a) := by
  refine World.ord_iff.mpr ⟨ORA.ord_refl _, fun t => ?_⟩
  by_cases ht : t < s
  · rw [sect_eq_glue, glue_snd_of_lt _ _ ht]
    exact ORA.ord_refl _
  · have h' := (World.ord_iff.mp ha).2 t
    rw [sect_eq_glue, glue_snd_of_not_lt _ _ ht] at h' ⊢
    exact h'

/-- Separating conjunction (an equivalence). From right to left it holds for every interior
operator; from left to right a split of the truncated world is a split of the truncations of its
pieces, the second one with the upper ghost state of the world glued on. -/
theorem floor_sep : floor s iprop(P ∗ Q) ⊣⊢ iprop(floor s P ∗ floor s Q) := by
  refine ⟨fun w hw => ?_, floor_intro (fits_floor.sep fits_floor) (sep_mono floor_elim floor_elim)⟩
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

/-- The persistence modality (an equivalence): projection and truncation commute with the core. -/
theorem floor_persistently : floor s iprop(<pers> P) ⊣⊢ iprop(<pers> floor s P) :=
  Pred.bientails_iff.mpr fun w => by
    simp only [floor_holds_sect, Pred.persistently_holds, proj_core, sect_core]
    exact ⟨fun ⟨hv, _, hP⟩ => ⟨hv, valid_core hv, hP⟩,
      fun ⟨hv, _, hP⟩ => ⟨hv, sect_valid (proj_valid hv), hP⟩⟩

/-- The intuitionistic modality (an equivalence). -/
theorem floor_intuitionistically : floor s iprop(□ P) ⊣⊢ iprop(□ floor s P) :=
  Pred.bientails_iff.mpr fun w => by
    simp only [floor_holds_sect, Pred.intuitionistically_holds, proj_core, sect_core]
    exact ⟨fun ⟨hv, ⟨_, _, hP⟩⟩ => ⟨hv, World.unit_ord w, valid_core hv, hP⟩,
      fun ⟨hv, _, _, hP⟩ => ⟨hv, sect_valid (proj_valid hv), World.unit_ord _, hP⟩⟩

instance floor_persistent [Persistent P] : Persistent (floor s P) :=
  ⟨(floor_mono Persistent.persistent).trans floor_persistently.1⟩

/-! ## The modality -/

/-- `P` fits at `s`, found by instance search: the condition of the introduction rule of the
floor modality on the hypotheses of the context. -/
class FitsBelow (s : I) (P : IProp I B GF) : Prop where
  /-- `P` fits at `s`. -/
  fits : Fits s P

/-- A proposition fits at every rank above the rank found for it. -/
instance FitsBelow.of_hasRank {r s : I} {P : IProp I B GF} [HasRank P r] [h : RankLe r s] :
    FitsBelow s P :=
  ⟨HasRank.fits_of_le h.le⟩

/-- **The floor modality** of the proof mode: introduced on a context whose hypotheses all fit
below `s`, found by instance search (`FitsBelow`), on both the spatial and the intuitionistic
context. -/
def modalityFloor (s : I) : Modality (IProp I B GF) (IProp I B GF) where
  M := floor s
  action _ := .forall (FitsBelow s)
  spec _ := fun _ hP => floor_intro hP.fits.intuitionisticallyIf .rfl
  emp := floor_intro (fits_emp s) .rfl
  mono := floor_mono
  sep := floor_sep.2

/-- `imodintro` on the goal `floor s Q`. -/
instance fromModal_floor (io : InOut) (s : I) (P : IProp I B GF) :
    FromModal io (modalityFloor s) True (floor s P) (floor s P) P where
  from_modal _ := .rfl

/-- `imod H` strips the floor of a hypothesis, keeping it intuitionistic if it was. -/
instance elimModal_floor (p : Bool) (io : InOut) (s : I) (P Q : IProp I B GF) :
    ElimModal True p io p (floor s P) P Q Q where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_mono floor_elim)).trans wand_elim_right

-- The rank `s` occurs only in the semi-out-parameter `floor s P`, which the proof mode supplies.
set_option synthInstance.checkSynthOrder false in
/-- A hypothesis `floor s P` closes what `P` closes (`iexact`, `iassumption`). -/
instance fromAssumption_floor (p : Bool) (s : I) (P Q : IProp I B GF)
    [h : FromAssumption p .in P Q] : FromAssumption p .in (floor s P) Q where
  from_assumption := (intuitionisticallyIf_mono floor_elim).trans h.1

/-- A hypothesis that fits below `s` proves its own floor (`iexact`, `iassumption`). The rest of
the context is not involved, so it need not fit. -/
instance fromAssumption_into_floor (p : Bool) (s : I) (P : IProp I B GF) [h : FitsBelow s P] :
    FromAssumption p .in P (floor s P) where
  from_assumption := intuitionisticallyIf_elim.trans (floor_intro h.fits .rfl)

/-- A hypothesis `floor s P` is applied as `P` (`iapply`, `ispecialize`). -/
instance intoWand_floor (p q : Bool) (m : WandMode) (s : I) (R P Q : IProp I B GF)
    [h : IntoWand p q R m P Q] : IntoWand p q (floor s R) m P Q where
  into_wand := (intuitionisticallyIf_mono floor_elim).trans h.1

/-- The pure content of a floor. -/
instance intoPure_floor (s : I) (P : IProp I B GF) (φ : Prop) [h : IntoPure P φ] :
    IntoPure (floor s P) φ where
  into_pure := floor_elim.trans h.1

/-- A floor of `∗` is destructed under the floor. -/
instance intoSep_floor (s : I) (P Q₁ Q₂ : IProp I B GF) [h : IntoSep P Q₁ Q₂] :
    IntoSep (floor s P) (floor s Q₁) (floor s Q₂) where
  into_sep := (floor_mono h.1).trans floor_sep.1

/-- A floor of `∧` is destructed under the floor, in the intuitionistic context or keeping one
side. -/
instance intoAnd_floor (p : Bool) (s : I) (P Q₁ Q₂ : IProp I B GF) [h : IntoAnd p P Q₁ Q₂] :
    IntoAnd p (floor s P) (floor s Q₁) (floor s Q₂) where
  into_and := intuitionisticallyIf_intro_intuitionisticallyIf <| by
    refine Entails.trans ?_ ((floor_mono (h.1.trans intuitionisticallyIf_elim)).trans floor_and.1)
    cases p
    · exact .rfl
    · exact floor_intuitionistically.2

/-- A floor of `∨` is destructed under the floor. -/
instance intoOr_floor (s : I) (P Q₁ Q₂ : IProp I B GF) [h : IntoOr P Q₁ Q₂] :
    IntoOr (floor s P) (floor s Q₁) (floor s Q₂) where
  into_or := (floor_mono h.1).trans floor_or.1

/-- A floor of `∀` is specialized under the floor. -/
instance intoForall_floor (s : I) (P : IProp I B GF) {α : Sort _} (Φ : α → IProp I B GF)
    [h : IntoForall P Φ] : IntoForall (floor s P) (fun a => floor s (Φ a)) where
  into_forall := (floor_mono h.1).trans floor_forall.1

/-- A floor of `∃` is destructed under the floor. -/
instance intoExists_floor (s : I) (P : IProp I B GF) {α : Sort _} (Φ : α → IProp I B GF)
    [h : IntoExists P Φ] : IntoExists (floor s P) (fun a => floor s (Φ a)) where
  into_exists := (floor_mono h.1).trans floor_exists.1

/-- A goal `floor s P` is proved from the pure content of `P` (`ipureintro`, `itrivial`): a pure
proposition fits at every rank. -/
instance fromPure_floor (a : Bool) (io : InOut) (s : I) (P : IProp I B GF) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a (floor s P) io φ where
  from_pure := by
    cases a
    · exact floor_intro (fits_pure s φ) h.1
    · exact floor_intro (fits_pure s φ).affinely h.1

/-- A goal `floor s P` for a `∗` is split under the floor (`isplitl`, `isplitr`). -/
instance fromSep_floor (s : I) (P Q₁ Q₂ : IProp I B GF) [h : FromSep P Q₁ Q₂] :
    FromSep (floor s P) (floor s Q₁) (floor s Q₂) where
  from_sep := floor_sep.2.trans (floor_mono h.1)

/-- A goal `floor s P` for a `∧` is split under the floor (`isplit`). -/
instance fromAnd_floor (s : I) (P Q₁ Q₂ : IProp I B GF) [h : FromAnd P Q₁ Q₂] :
    FromAnd (floor s P) (floor s Q₁) (floor s Q₂) where
  from_and := floor_and.2.trans (floor_mono h.1)

/-- A goal `floor s P` for a `∨` chooses under the floor (`ileft`, `iright`). -/
instance fromOr_floor (s : I) (P Q₁ Q₂ : IProp I B GF) [h : FromOr P Q₁ Q₂] :
    FromOr (floor s P) (floor s Q₁) (floor s Q₂) where
  from_or := floor_or.2.trans (floor_mono h.1)

/-- A goal `floor s P` for a `∀` is introduced under the floor (`iintro`). -/
instance fromForall_floor (s : I) (P : IProp I B GF) {α : Sort _} (Φ : α → IProp I B GF)
    [h : FromForall P Φ] : FromForall (floor s P) (fun a => floor s (Φ a)) where
  from_forall := floor_forall.2.trans (floor_mono h.1)

/-- A goal `floor s P` for an existential `P` is built under the floor (`iexists`). -/
instance fromExists_floor (s : I) (P : IProp I B GF) {α : Sort _} (Φ : α → IProp I B GF)
    [h : FromExists P Φ] : FromExists (floor s P) (fun a => floor s (Φ a)) where
  from_exists := floor_exists.2.trans (floor_mono h.1)

end

end NoStepIndex

end
