module

public import NoStepIndex.Examples.Model.Inv.Flat
public import NoStepIndex.Model.Inv.Invariants

/-! # What a decoder fixed in advance reads on the flat world

On the flat world (`Examples/Model/Inv/Flat.lean`) the decoder is fixed before a client chooses
what it stores. With the labels `Pred B`, one decoder reads every flat proposition that does not
depend on the cells, so a client may choose such a proposition afterwards and allocate its
invariant (`base_image`, `alloc_of_base`). No decoder reads every proposition of its own flat
world: the diagonal over the worlds that hold exactly one tag is the reading of no label
(`ne_diagonal`). This is the limit that the first foundation removes: in the tower a label of a
rank may mean every proposition that fits at the rank above it, ghost state included
(`docs/two-foundations.md` §2, and §3, "What it cannot do").

Main statements: `alloc_of_base`, `ne_diagonal`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Limits.FlatDecoder
open Iris Iris.BI ORA Inv.Flat
variable {B K : Type _} [UCMRA B]

/-- The decoder of the labels `Pred B`: a label reads as itself on the base. -/
def fromBase (p : Pred B) : FlatProp B (Pred B) where
  holds w := ✓ w ∧ p.holds w.1
  holds_valid h := h.1
  mono h hxy hy := ⟨hy, p.mono h.2 hxy.1 hy.1⟩

/-- The base part of a flat proposition: it at the empty cells. -/
def restrictBase (P : FlatProp B (Pred B)) : Pred B where
  holds b := P.holds (b, unit)
  holds_valid h := (P.holds_valid h).1
  mono h hxy hy := P.mono h ⟨hxy, ord_refl _⟩ ⟨hy, unit_valid⟩

/-- A flat proposition that does not depend on the cells is the reading of its base part. -/
theorem base_image (P : FlatProp B (Pred B))
    (h : ∀ w w', ✓ w → ✓ w' → w.1 = w'.1 → (P.holds w ↔ P.holds w')) :
    fromBase (restrictBase P) = P := by
  refine Pred.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
  · exact (h (w.1, unit) w ⟨hw.1.1, unit_valid⟩ hw.1 rfl).mp hw.2
  · have hv := P.holds_valid hw
    exact ⟨hv, (h w (w.1, unit) hv ⟨hv.1, unit_valid⟩ rfl).mp hw⟩

/-- A client allocates the invariant of a flat proposition that does not depend on the cells,
chosen after the decoder. -/
theorem alloc_of_base (P : FlatProp B (Pred B))
    (h : ∀ w w', ✓ w → ✓ w' → w.1 = w'.1 → (P.holds w ↔ P.holds w')) :
    P ⊢ fupd NSet.univ fromBase NSet.univ NSet.univ (inv NSet.univ (restrictBase P)) := by
  have halloc : fromBase (restrictBase P) ⊢
      fupd NSet.univ fromBase NSet.univ NSet.univ (inv NSet.univ (restrictBase P)) :=
    inv_alloc fun l =>
      have ⟨i, _, hi⟩ := PredInfinite.true l
      ⟨i, ⟨NSet.mem_univ i, NSet.mem_univ i, trivial⟩, hi⟩
  rwa [base_image P h] at halloc

/-- The world with the tag `c` at the cell `0` and nothing else. -/
def point (c : K) : FlatWorld B K := (unit, Cells.single 0 (Cell.tag c))

/-- The diagonal of the decoder `d`: some label `c` whose tag is in the world does not hold at the
world of its tag alone. -/
def diagonal (d : K → FlatProp B K) : FlatProp B K where
  holds w := ✓ w ∧ ∃ c, point c ≼ₒ w ∧ ¬(d c).holds (point c)
  holds_valid h := h.1
  mono h hxy hy := by
    obtain ⟨_, c, hc, hn⟩ := h
    exact ⟨hy, c, ord_trans hc hxy, hn⟩

/-- No decoder reads every proposition of its flat world: the diagonal is the reading of no
label. -/
theorem ne_diagonal (d : K → FlatProp B K) (c : K) : d c ≠ diagonal d := by
  intro e
  have no : ¬(d c).holds (point c) := by
    intro hc
    obtain ⟨_, c', hc', hn⟩ := (e ▸ hc : (diagonal d).holds (point c))
    have ht : Cells.single 0 (Cell.tag c') 0 ≼ₒ Cells.single 0 (Cell.tag c) 0 := hc'.2 0
    simp only [discreteFunSingleton_self] at ht
    obtain rfl := Cell.eq_of_tag_inc_tag (OrdInc.ord_inc ht)
    exact hn hc
  apply no
  rw [e]
  exact ⟨⟨unit_valid, (discreteFunSingleton_valid_iff _).2 (Cell.tag_valid c)⟩, c, ord_refl _,
    no⟩

end Limits.FlatDecoder
end NoStepIndex

end
