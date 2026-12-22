import CallStudy.Exact
import CallStudy.Switch
import CallStudy.Paired

/-! The fold test for a complete record, including the cells and stack.
A continuation may be opaque. Only the record itself is observed. -/

noncomputable section
namespace NoStepIndex.CallStudy.Record
open Iris BI Iris.ProofMode Iris.ProgramLogic Switch
open Ordinals (Ordinal)
open Std (le_trans le_of_eq le_antisymm le_refl)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {I M H : Type _} (S : Convention B GF I M H)
  {G G' : I × M × H → iProp B GF} {X : I → iProp B GF}

theorem mono : Lattice.Monotone (record S) :=
  fun _ _ sub _ => exists_mono fun _ => sep_mono_right <| sep_mono_right <|
    sep_mono_right <| forall_mono fun _ => wand_mono_right (sub _)

/-- Quantify over every possible live save, with all resources owned
at the fold. The existential may be repacked at another image. -/
def Accepts (G : I × M × H → iProp B GF) (X : I → iProp B GF) : Prop :=
  ∀ i m, S.good i m → S.cells i m ∗ S.stack i m ∗ ticket S G i m ⊢ X i

theorem accepts_iff : Accepts S G X ↔ record S G ≤ X := by
  constructor
  · intro h i
    iintro ⟨%m, %ok, Hs⟩
    iapply h i m ok $$ Hs
  · exact fun h i _ ok => (pack S ok).trans (h i)

/-- One sufficient way to retain the old image. This implication has no
cancellation premise for the cells or stack. -/
theorem keep_image
    (h : ∀ i m, S.good i m → S.cells i m ∗ S.stack i m ∗ ticket S G i m ⊢
        S.cells i m ∗ S.stack i m ∗ ticket S G' i m) :
    Accepts S G (record S G') :=
  fun i m good => (h i m good).trans (pack S good)

variable {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs : Type _} [Language Expr State Obs Empty] [ProgramG B GF State Empty]
  (β : Bound Ordinal.{0})
  (d : (I → iProp B GF) → Label Ordinal.{0} B GF U → iProp B GF) (e : H → Expr)

abbrev A := chain S (fun G => d (record S G)) e
abbrev K := (A S d e).known β ∅
abbrev N := (A S d e).plain β ∅ (K S β d e)

abbrev answer (R : I → iProp B GF) (q : I × M × H) :=
  iprop(input S R q -∗ pwp β (d R) ∅ ⊥ ⊤ (e q.2.2) (fun w => nomatch w))

/-- Eliminate all internal tickets. The record equation recomputes the
decoder from its candidate at the same rank. -/
theorem reduce :
    G = (A S d e).valid β ∅ G ↔
      G = answer S β d e (record S G) :=
  Exact.licence.fixed

theorem factor (same : record S G = record S G') :
    (A S d e).plain β ∅ G = (A S d e).plain β ∅ G' :=
  congrArg (answer S β d e) same

theorem equations (R : I → iProp B GF) :
    (∃ G, G = (A S d e).valid β ∅ G ∧ record S G = R) ↔
      R = record S (answer S β d e R) := by
  constructor
  · rintro ⟨G, eq, rfl⟩
    exact congrArg (record S) ((reduce S β d e).mp eq)
  · intro hr
    refine ⟨answer S β d e R, (reduce S β d e).mpr ?_, hr.symm⟩
    rw [← hr]

theorem order : K S β d e ≤ N S β d e := fun _ => Claims.known_plain

/-- Necessary and sufficient for an exact completion preserving the current
records. It is enough to give one fold rule for live callers. -/
theorem completion_iff :
    (∃ G, G = (A S d e).valid β ∅ G ∧ record S G = record S (K S β d e)) ↔
      Accepts S (N S β d e) (record S (K S β d e)) := by
  rw [equations, accepts_iff]
  exact ⟨fun h => le_of_eq h.symm, fun h => le_antisymm (mono S (order S β d e)) h⟩

theorem exact_record (ok : Accepts S (N S β d e) (record S (K S β d e))) :
    record S (K S β d e) = record S (N S β d e) :=
  le_antisymm (mono S (order S β d e)) ((accepts_iff S).mp ok)

/-- The exact solution is uniquely determined by the records and certified
at its own cut. It may strictly extend the canonical tickets. -/
theorem complete (ok : Accepts S (N S β d e) (record S (K S β d e))) :
    let P := (A S d e).plain β ∅
    let V := (A S d e).valid β ∅
    let x := N S β d e
    x = P x ∧ x = V x ∧ Lattice.knownAt x V = x ∧
      ∀ y, y = V y → record S y = record S (K S β d e) → y = x := by
  have e' := (exact_record S β d e ok).symm
  have a : N S β d e = (A S d e).plain β ∅ (N S β d e) := (factor S β d e e').symm
  have b := Exact.licence.fixed.mpr a
  refine ⟨a, b, Lattice.knownAt_self (le_of_eq b), ?_⟩
  intro y eq same
  exact (Exact.licence.fixed.mp eq).trans (factor S β d e same)

end NoStepIndex.CallStudy.Record
