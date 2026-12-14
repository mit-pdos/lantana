import Iris.ProofMode
import NoStepIndex.Model.Tower.RankLe

/-! # The floor of a proposition at a rank

`floor s P := lift s (repr s P)` is the greatest proposition below `P` that fits at `s`
(`docs/two-foundations.md`, §2): it fits at `s` (`HasRank.floor`), entails `P` (`floor_elim`),
and is entailed by every context that fits at `s` and entails `P` (`floor_intro`). A proposition
that fits at no rank, such as one that quantifies over all propositions, is stored at rank `s` as
its floor.

**In the model** the floor is evaluation at the truncation of the world below `s`
(`floor_holds_sect`): `floor s P` holds at a valid `w` exactly when `P` holds at
`sect s (proj s w)`, the world with the base and the ghost state of the ranks below `s` of `w`
and unit ghost state from `s` on. The floor is the identity on exactly what fits
(`floor_of_fits`, `Fits.iff_floor_eq`).

**Laws.** The floor commutes, as an equivalence, with `∧`, `∨`, `∃` and `∗` (`floor_and`,
`floor_or`, `floor_exists`, `floor_sep`).

**Proof mode.** `floor s` is a modality (`modalityFloor`) whose action on both contexts is
`.forall (FitsBelow s)`: `imodintro` on a goal `floor s Q` leaves the goal `Q` when every
hypothesis, spatial or intuitionistic, has a rank `≤ s` found by instance search (`HasRank` and
`RankLe`, `Model/Tower/RankLe.lean`), and fails otherwise; the user clears the others first. A
hypothesis `floor s P` is used as `P` (`imod H`, `iexact H`, `iapply H`), and it is destructed
under the floor (`icases H with ⟨H₁, H₂⟩` on a floor of `∗`, `∃`, `∨`). A goal `floor s P` is
built under the floor whatever the context (`iexists`, `isplitl`, `isplit`, `ileft`, `iright`,
`ipureintro`, `itrivial` on a floor of `∃`, `∗`, `∧`, `∨` or a pure proposition: the laws
above), and a hypothesis that fits below `s` closes it by `iexact`. So a floor of a proposition
built from hypotheses that fit is proved as the proposition is, with no `imodintro`. -/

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

theorem floor_holds {w : World I B GF} :
    (floor s P).holds w ↔ ✓ w ∧ ∃ h, h ≼ₒ proj s w ∧ P.holds (sect s h) := by
  simp only [floor, lift_holds, toPred_repr]

/-- **The floor is evaluation at the truncation** of the world below `s`. -/
theorem floor_holds_sect {w : World I B GF} :
    (floor s P).holds w ↔ ✓ w ∧ P.holds (sect s (proj s w)) := by
  rw [floor_holds]
  constructor
  · rintro ⟨hv, h, hh, hP⟩
    exact ⟨hv, P.mono hP (sect_mono_ord hh) (sect_valid (proj_valid hv))⟩
  · rintro ⟨hv, hP⟩
    exact ⟨hv, proj s w, ord_refl _, hP⟩

theorem fits_floor : Fits s (floor s P) := fits_lift s _

instance HasRank.floor : HasRank (floor s P) s := ⟨fits_floor⟩

theorem sect_proj_ord (s : I) (w : World I B GF) : sect s (proj s w) ≼ₒ w := by
  have h := glue_mono_ord (r := s) (ord_refl (proj s w)) (World.unit_ord w)
  rwa [glue_proj] at h

/-- A world below a truncation is below its own truncation: its ghost state from `s` on is below
the unit. -/
theorem ord_sect_proj_of_ord_sect {a : World I B GF} {h : Hlt B GF s} (ha : a ≼ₒ sect s h) :
    a ≼ₒ sect s (proj s a) := by
  refine World.ord_iff.mpr ⟨ord_refl _, fun t => ?_⟩
  by_cases ht : t < s
  · rw [sect_eq_glue, glue_snd_of_lt _ _ ht]
    exact ord_refl _
  · have h' := (World.ord_iff.mp ha).2 t
    rw [sect_eq_glue, glue_snd_of_not_lt _ _ ht] at h' ⊢
    exact h'

theorem floor_elim : floor s P ⊢ P := fun w hw => by
  obtain ⟨hv, hP⟩ := floor_holds_sect.mp hw
  exact P.mono hP (sect_proj_ord s w) hv

/-- The introduction rule: a context that fits at `s` and entails `P` entails its floor. -/
theorem floor_intro (hΓ : Fits s Γ) (h : Γ ⊢ P) : Γ ⊢ floor s P := fun w hw => by
  have hv := Γ.holds_valid hw
  have hs : ✓ sect s (proj s w) := sect_valid (proj_valid hv)
  refine floor_holds.mpr ⟨hv, proj s w, ord_refl _, h _ ?_⟩
  exact hΓ _ _ hv hs (proj_sect_proj s w).symm hw

theorem floor_of_fits (hP : Fits s P) : floor s P = P := lift_repr hP

/-- A proposition fits at `s` exactly when it is its own floor at `s`: the propositions that fit
at `s` are the fixed points of the floor. -/
theorem Fits.iff_floor_eq : Fits s P ↔ floor s P = P :=
  ⟨floor_of_fits, fun h => h ▸ fits_floor⟩

theorem floor_mono (h : P ⊢ Q) : floor s P ⊢ floor s Q :=
  floor_intro fits_floor (floor_elim.trans h)

theorem floor_congr (h : P ⊣⊢ Q) : floor s P ⊣⊢ floor s Q := ⟨floor_mono h.1, floor_mono h.2⟩

theorem floor_le (h : s ≤ t) : floor s P ⊢ floor t P :=
  floor_intro (fits_floor.mono h) floor_elim

instance floor_persistent [Persistent P] : Persistent (floor s P) where
  persistent w hw := by
    obtain ⟨hv, h, hh, hP⟩ := floor_holds.mp hw
    have hP' := (Pred.persistently_holds.mp (Persistent.persistent (P := P) _ hP)).2
    rw [← sect_core] at hP'
    refine Pred.persistently_holds.mpr ⟨hv, floor_holds.mpr ⟨valid_core hv, core h, ?_, hP'⟩⟩
    rw [proj_core]
    exact core_mono_ord hh

/-! ## Laws -/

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

/-- Existential quantification (an equivalence). -/
theorem floor_exists {α : Sort _} {Ψ : α → IProp I B GF} :
    floor s iprop(∃ a, Ψ a) ⊣⊢ iprop(∃ a, floor s (Ψ a)) :=
  Pred.bientails_iff.mpr fun w => by
    simp only [floor_holds_sect, Pred.exists_holds]
    exact ⟨fun ⟨hv, a, h⟩ => ⟨a, hv, h⟩, fun ⟨a, hv, h⟩ => ⟨hv, a, h⟩⟩

/-- Separating conjunction, the direction that holds for every interior operator. -/
theorem floor_sep_intro : iprop(floor s P ∗ floor s Q) ⊢ floor s iprop(P ∗ Q) :=
  floor_intro (fits_floor.sep fits_floor) (sep_mono floor_elim floor_elim)

/-- Separating conjunction, the converse: a split of the truncated world is a split of the
truncations of its pieces, the second one with the upper ghost state of the world glued on. -/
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

/-- Separating conjunction (an equivalence). -/
theorem floor_sep : floor s iprop(P ∗ Q) ⊣⊢ iprop(floor s P ∗ floor s Q) :=
  ⟨floor_sep_elim, floor_sep_intro⟩

/-! ## The modality -/

/-- `□?p P` fits where `P` fits. -/
theorem Fits.intuitionisticallyIf {p : Bool} (h : Fits s P) : Fits s iprop(□?p P) := by
  cases p
  · exact h
  · exact h.intuitionistically

/-- **The floor modality** of the proof mode: introduced on a context whose hypotheses all fit
below `s`, found by instance search (`FitsBelow`), on both the spatial and the intuitionistic
context. -/
def modalityFloor (s : I) : Modality (IProp I B GF) (IProp I B GF) where
  M := floor s
  action _ := .forall (FitsBelow s)
  spec _ := fun _ hP => floor_intro hP.fits.intuitionisticallyIf .rfl
  emp := floor_intro (fits_emp s) .rfl
  mono := floor_mono
  sep := floor_sep_intro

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

/-- A hypothesis `floor s P` is applied as `P` (`iapply`, `ispecialize`). -/
instance intoWand_floor (p q : Bool) (m : WandMode) (s : I) (R P Q : IProp I B GF)
    [h : IntoWand p q R m P Q] : IntoWand p q (floor s R) m P Q where
  into_wand := (intuitionisticallyIf_mono floor_elim).trans h.1

/-- A floor of `∗` is destructed under the floor. -/
instance intoSep_floor (s : I) (P Q₁ Q₂ : IProp I B GF) [h : IntoSep P Q₁ Q₂] :
    IntoSep (floor s P) (floor s Q₁) (floor s Q₂) where
  into_sep := (floor_mono h.1).trans floor_sep.1

/-- A floor of `∃` is destructed under the floor. -/
instance intoExists_floor (s : I) (P : IProp I B GF) {α : Sort _} (Φ : α → IProp I B GF)
    [h : IntoExists P Φ] : IntoExists (floor s P) (fun a => floor s (Φ a)) where
  into_exists := (floor_mono h.1).trans floor_exists.1

/-- A floor of `∨` is destructed under the floor. -/
instance intoOr_floor (s : I) (P Q₁ Q₂ : IProp I B GF) [h : IntoOr P Q₁ Q₂] :
    IntoOr (floor s P) (floor s Q₁) (floor s Q₂) where
  into_or := (floor_mono h.1).trans floor_or.1

/-- The pure content of a floor. -/
instance intoPure_floor (s : I) (P : IProp I B GF) (φ : Prop) [h : IntoPure P φ] :
    IntoPure (floor s P) φ where
  into_pure := floor_elim.trans h.1

/-- A goal `floor s P` is proved from the pure content of `P` (`ipureintro`, `itrivial`): a pure
proposition fits at every rank. -/
instance fromPure_floor (a : Bool) (io : InOut) (s : I) (P : IProp I B GF) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a (floor s P) io φ where
  from_pure := by
    cases a
    · exact floor_intro (fits_pure s φ) h.1
    · exact floor_intro (fits_pure s φ).affinely h.1

/-- A goal `floor s P` for an existential `P` is built under the floor (`iexists`). -/
instance fromExists_floor (s : I) (P : IProp I B GF) {α : Sort _} (Φ : α → IProp I B GF)
    [h : FromExists P Φ] : FromExists (floor s P) (fun a => floor s (Φ a)) where
  from_exists := floor_exists.2.trans (floor_mono h.1)

/-- A goal `floor s P` for a `∗` is split under the floor (`isplitl`, `isplitr`). -/
instance fromSep_floor (s : I) (P Q₁ Q₂ : IProp I B GF) [h : FromSep P Q₁ Q₂] :
    FromSep (floor s P) (floor s Q₁) (floor s Q₂) where
  from_sep := floor_sep_intro.trans (floor_mono h.1)

/-- A goal `floor s P` for a `∧` is split under the floor (`isplit`). -/
instance fromAnd_floor (s : I) (P Q₁ Q₂ : IProp I B GF) [h : FromAnd P Q₁ Q₂] :
    FromAnd (floor s P) (floor s Q₁) (floor s Q₂) where
  from_and := floor_and.2.trans (floor_mono h.1)

/-- A goal `floor s P` for a `∨` chooses under the floor (`ileft`, `iright`). -/
instance fromOr_floor (s : I) (P Q₁ Q₂ : IProp I B GF) [h : FromOr P Q₁ Q₂] :
    FromOr (floor s P) (floor s Q₁) (floor s Q₂) where
  from_or := floor_or.2.trans (floor_mono h.1)

/-- A proposition that fits below `s` entails its floor at `s`. -/
theorem floor_of_fitsBelow [h : FitsBelow s P] : P ⊢ floor s P := floor_intro h.fits .rfl

/-- A hypothesis that fits below `s` proves its own floor (`iexact`, `iassumption`). The rest of
the context is not involved, so it need not fit. -/
instance fromAssumption_into_floor (p : Bool) (s : I) (P : IProp I B GF) [h : FitsBelow s P] :
    FromAssumption p .in P (floor s P) where
  from_assumption := intuitionisticallyIf_elim.trans floor_of_fitsBelow

end

/-! ## Tests

The ghost state of a rank is any element of `GF` at the carrier of that rank: ownership of it is
`Pred.ownM (World.point r a)`, of rank `Rank.succ r`. -/

namespace FloorTest

variable {B : Type} {GF : Type → Type} [UCMRA B] [∀ X, UCMRA (GF X)]

/-- Introduction with hypotheses of rank below `3` (the base, rank `0`; ghost state of rank `1`,
rank `2`) and at `3` (ghost state of rank `2`); the hypothesis of rank `4` (ghost state of rank
`3`) is framed out first. -/
example (b : B) (x : GF (Carrier B GF 1)) (y : GF (Carrier B GF 2)) (z : GF (Carrier B GF 3)) :
    (iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 1 x) ∗
        Pred.ownM (World.point 2 y) ∗ Pred.ownM (World.point 3 z)) : IProp Nat B GF) ⊢
      floor 3 iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 1 x) ∗
        Pred.ownM (World.point 2 y)) ∗ Pred.ownM (World.point 3 z) := by
  iintro ⟨Hb, Hx, Hy, Hz⟩
  isplitl [Hb Hx Hy]
  · imodintro
    isplitl [Hb]
    · iexact Hb
    isplitl [Hx]
    · iexact Hx
    · iexact Hy
  · iexact Hz

/-- A hypothesis of rank `4` in the context: the introduction at `3` fails, and succeeds once it
is cleared. -/
example (b : B) (z : GF (Carrier B GF 3)) :
    (iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 3 z)) : IProp Nat B GF) ⊢
      floor 3 (Pred.ownM (World.base b)) := by
  iintro ⟨Hb, Hz⟩
  fail_if_success imodintro
  iclear Hz
  imodintro
  iexact Hb

/-- An intuitionistic hypothesis of rank `≤ s` stays across the introduction; a pure fact moved
to the Lean context is used after it. -/
example (b : B) (x : GF (Carrier B GF 1)) (φ : Prop) :
    ⊢ (iprop(□ Pred.ownM (World.point 1 x) -∗ ⌜φ⌝ -∗ Pred.ownM (World.base b) -∗
        floor 2 iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 1 x) ∗
          Pred.ownM (World.point 1 x) ∗ ⌜φ⌝)) : IProp Nat B GF) := by
  iintro #Hx %hφ Hb
  imodintro
  isplitl [Hb]
  · iexact Hb
  isplitl []
  · iexact Hx
  isplitl []
  · iexact Hx
  · ipureintro
    exact hφ

/-- At an abstract rank, with the comparison as a hypothesis: a hypothesis of the rank `t`
fits below `s` when `t ≤ s` is known to instance search. -/
example {I : Type} [Rank I] {s t : I} [RankLe t s] (p : Carrier B GF t) (b : B) :
    (iprop(lift t p ∗ Pred.ownM (World.base b)) : IProp I B GF) ⊢
      floor s iprop(lift t p ∗ Pred.ownM (World.base b)) := by
  iintro ⟨Hp, Hb⟩
  imodintro
  isplitl [Hp]
  · iexact Hp
  · iexact Hb

/-- A hypothesis `floor s P` is used as `P`: stripped by `imod`, closed by `iexact`, and
destructed under the floor. -/
example {I : Type} [Rank I] {s : I} (P Q : IProp I B GF) :
    (floor s iprop(P ∗ Q) : IProp I B GF) ⊢ iprop(Q ∗ floor s P) := by
  iintro H
  icases H with ⟨HP, HQ⟩
  imod HQ
  isplitl [HQ]
  · iexact HQ
  · iexact HP

/-- A floor of an existential is destructed under the floor, and a stored wand is applied. -/
example {I : Type} [Rank I] {s : I} (Ψ : Nat → IProp I B GF) (R : IProp I B GF) :
    (iprop(floor s iprop(∃ n, Ψ n) ∗ floor s iprop(∀ n, Ψ n -∗ R)) : IProp I B GF) ⊢ R := by
  iintro ⟨H, Hw⟩
  icases H with ⟨%n, HΨ⟩
  iapply Hw
  iexact HΨ

/-- A hypothesis that fits proves its own floor by `iexact`, whatever else is in the context
(here a hypothesis of rank `4`, above the floor's rank). -/
example (x : GF (Carrier B GF 1)) (z : GF (Carrier B GF 3)) :
    Pred.ownM (World.point (I := Nat) 1 x) ∗ Pred.ownM (World.point (I := Nat) 3 z) ⊢
      floor 3 (Pred.ownM (World.point (I := Nat) 1 x)) := by
  iintro ⟨Hx, -⟩
  iexact Hx

/-- A goal that is a floor of an existential, a `∗`, a `∨` and a pure fact is built under the
floor, from a hypothesis that fits, with a hypothesis of rank `4` in the context (so that
`imodintro` is not available). -/
example (x : GF (Carrier B GF 1)) (z : GF (Carrier B GF 3)) :
    Pred.ownM (World.point (I := Nat) 1 x) ∗ Pred.ownM (World.point (I := Nat) 3 z) ⊢
      floor 3 iprop(∃ n : Nat, ⌜n = 1⌝ ∗ (iprop(False) ∨
        Pred.ownM (World.point (I := Nat) 1 x))) ∗ floor 0 iprop(True) := by
  iintro ⟨Hx, Hz⟩
  isplitl [Hx]
  · iexists 1
    isplitr
    · ipureintro; rfl
    · iright
      iexact Hx
  · itrivial

end FloorTest

end NoStepIndex

end
