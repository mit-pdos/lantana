import CallStudy.Record

/-! What the switch and its locks actually observe. A slot site may include
tag fragments, guards and other resources. A live crossing includes the
parking token and the entire payload. A raw crossing needs no conversion. -/

noncomputable section
namespace NoStepIndex.CallStudy.Sites
open Iris BI Iris.ProofMode Iris.ProgramLogic Switch
open Std (le_of_eq le_trans le_antisymm)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {I M H L : Type _} (S : Convention B GF I M H)
  (owner : L → I) (frame : L → iProp B GF)

abbrev memory (G : I × M × H → iProp B GF) (l : L) :=
  iprop(frame l ∗ record S G (owner l))

abbrev crossing (G : I × M × H → iProp B GF) (i : I) (a : H) (j : I) :=
  iprop(offer S (record S G) i j true ∗ S.payload i a j true)

def see (G : I × M × H → iProp B GF) : L ⊕ (I × H × I) → iProp B GF
  | .inl l => memory S owner frame G l
  | .inr (i, a, j) => crossing S G i a j

theorem monotone : Lattice.Monotone (see S owner frame) := by
  rintro G G' sub (l | ⟨i, a, j⟩)
  · exact sep_mono_right (Record.mono S sub _)
  · exact sep_mono_left (sep_mono_right (Record.mono S sub _))

variable {G G' : I × M × H → iProp B GF}

theorem le_iff :
    see S owner frame G ≤ see S owner frame G' ↔
      (∀ l, memory S owner frame G l ⊢ memory S owner frame G' l) ∧
      (∀ i a j, crossing S G i a j ⊢ crossing S G' i a j) := by
  constructor
  · intro h
    exact ⟨fun l => h (.inl l), fun i a j => h (.inr (i, a, j))⟩
  · rintro ⟨f, g⟩ (l | ⟨i, a, j⟩)
    · exact f l
    · exact g i a j

theorem inputs (h : see S owner frame G ≤ see S owner frame G') (q : I × M × H) :
    input S (record S G) q ⊢ input S (record S G') q := by
  refine sep_mono_right <| sep_mono_right <| exists_mono fun j => exists_mono fun b => ?_
  cases b
  · exact .rfl
  · exact h (.inr (q.1, q.2.2, j))

/-- This is the obligation with a concrete caller wand and one particular
saved image. The surrounding resources remain linear throughout. -/
theorem at_switch {i j : I} {m : M} {a : H} (good : S.good j m)
    (fold : crossing S G i a j ⊢ crossing S G' i a j) :
    (S.park i j ∗ S.cells j m ∗ S.stack j m ∗ ticket S G j m) ∗ S.payload i a j true ⊢
      crossing S G' i a j :=
  (sep_mono_left (park_caller S S good)).trans fold

/-- In testing all images this stronger-looking premise costs nothing. -/
theorem live_iff {i j : I} {a : H} :
    (crossing S G i a j ⊢ crossing S G' i a j) ↔
    ∀ m, S.good j m →
      (S.park i j ∗ S.cells j m ∗ S.stack j m ∗ ticket S G j m) ∗ S.payload i a j true ⊢
        crossing S G' i a j := by
  refine ⟨fun h _ ok => at_switch S ok h, ?_⟩
  intro every
  change (S.park i j ∗ record S G j) ∗ S.payload i a j true ⊢ _
  iintro ⟨⟨Ht, %m, %ok, Hrec⟩, Hp⟩
  iapply every m ok
  iframe Ht Hrec Hp

variable {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs : Type _} [Language Expr State Obs Empty] [ProgramG B GF State Empty]
  (β : Bound Ordinal.{0})
  (d : (L → iProp B GF) → Label Ordinal.{0} B GF U → iProp B GF) (e : H → Expr)

abbrev family := chain S (fun G => d (memory S owner frame G)) e

theorem determines (h : see S owner frame G = see S owner frame G') :
    (family S owner frame d e).plain β ∅ G = (family S owner frame d e).plain β ∅ G' := by
  have hm : memory S owner frame G = memory S owner frame G' :=
    funext fun l => congrFun h (.inl l)
  refine Exact.factor ?_ ?_ rfl
  · change DecAgree β (d (memory S owner frame G)) (d (memory S owner frame G'))
    rw [hm]
    exact fun _ _ => .rfl
  · exact le_antisymm (inputs S owner frame (le_of_eq h))
      (inputs S owner frame (le_of_eq h.symm))

/-- For an arbitrary consistent seed, preserving both sets of observations
has one necessary and sufficient directional test. -/
theorem iff_fold (ok : (family S owner frame d e).Consistent β ∅ G) :
    let A := family S owner frame d e
    let O := see S owner frame
    (∃ X, X = A.valid β ∅ X ∧ O X = O G) ↔ O (A.plain β ∅ G) ≤ O G := by
  let A := family S owner frame d e
  let O := see S owner frame
  have fac : ∀ {x y}, O x = O y → A.plain β ∅ x = A.plain β ∅ y :=
    fun h => determines S owner frame β d e h
  have lo : O G ≤ O (A.plain β ∅ G) := monotone S owner frame (ok.plain)
  constructor
  · rintro ⟨x, eq, same⟩
    exact le_of_eq ((Exact.complete_iff (P := A.plain β ∅) (observe := O) @fac G).mp
      ⟨x, Exact.licence.fixed.mp eq, same⟩)
  · intro h
    obtain ⟨x, eq, same⟩ :=
      (Exact.complete_iff (P := A.plain β ∅) (observe := O) @fac G).mpr (le_antisymm h lo)
    exact ⟨x, Exact.licence.fixed.mpr eq, same⟩

theorem complete (ok : (family S owner frame d e).Consistent β ∅ G)
    (fold : see S owner frame ((family S owner frame d e).plain β ∅ G) ≤ see S owner frame G) :
    let A := family S owner frame d e
    let X := A.plain β ∅ G
    G ≤ X ∧ X = A.valid β ∅ X ∧ Lattice.knownAt X (A.valid β ∅) = X :=
  Exact.licence.complete (observe := see S owner frame)
    (fun h => determines S owner frame β d e h) ok
    (le_antisymm fold (monotone S owner frame ok.plain))

end NoStepIndex.CallStudy.Sites
