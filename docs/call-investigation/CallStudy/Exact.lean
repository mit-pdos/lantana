import CallStudy.Tail
import NoStepIndex.Model.Knowledge.Cut
import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! Separate exactness of a table from exactness of its observable interface.
The first section uses no properties of program logics. -/

noncomputable section
namespace NoStepIndex.CallStudy.Exact
open Iris BI Iris.ProofMode Iris.Std.LawfulSet Iris.ProgramLogic
open Ordinals (Ordinal)
open Std (le_trans le_of_eq le_refl le_antisymm)

section Abstract

variable {L : Type _} [Lattice.CompleteLattice L] {M : Type _}
  {V P : L → L} {x : L}

/-- Validity permits additional evidence at inconsistent proposals. -/
structure Extension (P V : L → L) : Prop where
  intro : ∀ x, P x ≤ V x
  close : ∀ x, x ≤ V x → V x ≤ P x

theorem Extension.postfixed (h : Extension P V) : x ≤ V x ↔ x ≤ P x :=
  ⟨fun hx => le_trans hx (h.close _ hx), fun hx => le_trans hx (h.intro _)⟩

theorem Extension.collapse (h : Extension P V) (hx : x ≤ V x) : V x = P x :=
  le_antisymm (h.close _ hx) (h.intro _)

theorem Extension.fixed (h : Extension P V) : x = V x ↔ x = P x := by
  constructor
  · intro e
    exact e.trans (h.collapse (le_of_eq e))
  · intro e
    exact e.trans (h.collapse (h.postfixed.mpr (le_of_eq e))).symm

/-- The exact reverse test at canonical knowledge. -/
theorem Extension.known_exact (h : Extension P V) :
    Lattice.known V = P (Lattice.known V) ↔
      ∀ y, Lattice.Generated V y → P (Lattice.known V) ≤ V y := by
  constructor
  · intro e y hy
    exact le_trans (le_of_eq e.symm) hy.known_le_apply
  · intro f
    exact le_antisymm (h.postfixed.mp Lattice.known_consistent) (Lattice.le_known f)

omit [Lattice.CompleteLattice L] in
/-- Self-consistency of the public interface can determine an exact table.
The observation need only determine the ordinary equation, not validity. -/
theorem complete_iff {observe : L → M}
    (factor : ∀ {x y}, observe x = observe y → P x = P y) (k : L) :
    (∃ x, x = P x ∧ observe x = observe k) ↔ observe (P k) = observe k := by
  constructor
  · rintro ⟨x, eq, keep⟩
    exact (congrArg observe (eq.trans (factor keep))).symm.trans keep
  · intro keep
    exact ⟨P k, (factor keep).symm, keep⟩

omit [Lattice.CompleteLattice L] in
theorem unique {observe : L → M}
    (factor : ∀ {x y}, observe x = observe y → P x = P y)
    {k : L} (eq : x = P x) (keep : observe x = observe k) : x = P k :=
  eq.trans (factor keep)

/-- The whole interval between the seed and its completion is consistent
provided the interface is monotone and unchanged at its endpoints. -/
theorem interval [LE M] [Std.IsPartialOrder M] {observe : L → M}
    (mono : Lattice.Monotone observe)
    (factor : ∀ {x y}, observe x = observe y → P x = P y)
    {k : L} (fold : observe (P k) ≤ observe k) (lo : k ≤ x) (hi : x ≤ P k) :
    observe x = observe k ∧ x ≤ P x := by
  have e := le_antisymm (le_trans (mono hi) fold) (mono lo)
  exact ⟨e, le_trans hi (le_of_eq (factor e).symm)⟩

theorem Extension.complete {observe : L → M} (h : Extension P V)
    (factor : ∀ {x y}, observe x = observe y → P x = P y)
    {k : L} (seed : k ≤ V k) (keep : observe (P k) = observe k) :
    k ≤ P k ∧ P k = V (P k) ∧ Lattice.knownAt (P k) V = P k := by
  have eq : P k = V (P k) := h.fixed.mpr (factor keep).symm
  exact ⟨h.postfixed.mp seed, eq, Lattice.knownAt_self (le_of_eq eq)⟩

end Abstract

section Claims

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs Val C : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  {β : Bound Ordinal.{0}} {J : CallSpec B GF Expr Val}
  {A : Claims B GF U Expr Val C} {G H : C → iProp B GF}

theorem licence : Extension (A.plain β J) (A.valid β J) where
  intro _ _ := Claims.valid_of_plain
  close _ h _ := Claims.valid_pwp.trans (wand_mono_right (Claims.Consistent.pwp_close h))

theorem general_guard : Extension (A.plain β J) (guarded A β J) where
  intro _ _ := wand_mono_right gwp_of_pwp_bot
  close G h := by
    have le : guarded A β J G ≤ A.valid β J G := fun _ => guarded_valid
    exact le_trans le (licence.close G (le_trans h le))

/-- Fixed points of plain triples, directly guarded triples and licensed
triples coincide even for returning languages and nonempty libraries. -/
theorem fixed :
    (G = A.valid β J G ↔ G = A.plain β J G) ∧
      (G = guarded A β J G ↔ G = A.plain β J G) :=
  ⟨licence.fixed, general_guard.fixed⟩

/-- One more validity application at K produces a fitting table of ordinary WPs. -/
theorem fits_next {b : Ordinal.{0}} [RankLe (Rank.succ Rank.zero) b]
    [J.PreservesFits b] (ranked : A.AtRank b) :
    FitsAll b (A.plain (.rank b) J (A.known (.rank b) J)) := by
  have e := (licence (A := A) (β := .rank b) (J := J)).collapse Lattice.known_consistent
  unfold Claims.known
  rw [← e]
  exact ranked.fits_valid ranked.fits_known

/-- A one-sided transport of updates and pre- and postconditions suffices. -/
theorem transport (updates : FUpdLe β (A.dec G) β (A.dec H))
    (pre : ∀ c, A.pre H c ⊢ A.pre G c)
    (post : ∀ c w, A.post G c w ⊢ A.post H c w) :
    A.plain β J G ≤ A.plain β J H :=
  fun c => wand_mono (pre c) ((pwp_mono (post c)).trans
    (pwp_mono_fupdLe updates (CallSpec.le_refl _) subset_refl))

theorem factor (dec : DecAgree β (A.dec G) (A.dec H))
    (pre : A.pre G = A.pre H) (post : A.post G = A.post H) :
    A.plain β J G = A.plain β J H := by
  have rev : DecAgree β (A.dec H) (A.dec G) := fun c h => (dec c h).symm
  exact le_antisymm
    (transport (.of_decAgree dec) (fun c => by rw [pre]) (fun c w => by rw [post]))
    (transport (.of_decAgree rev) (fun c => by rw [pre]) (fun c w => by rw [post]))

end Claims
end NoStepIndex.CallStudy.Exact
