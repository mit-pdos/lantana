module

public import NoStepIndex.Model.Inv.Limits

/-! # The diagonal of a decoder

A decoder reads the labels of invariants as propositions of the world, and the tags that register
the labels are in that world too. At every rank `r`, the diagonal is the proposition "some label
`x` of rank `r` is registered at the name `0` (`tagAt r 0 x`), and its reading fails at the world
of that tag alone". It is a proposition of the logic, and no decoder reads a label of rank `r` as
it (`ne_diagonal`): what a decoder reads at the labels of a rank is not every proposition of its
own world. The tower stores at a rank what fits there: an interpretation that reads the native
labels reads every proposition that fits at `r` from a native label of rank `r`
(`ReadsNative.read_repr`), so the diagonal of its decoder at the rank `r` does not fit at `r`
(`not_fits_diagonal`; `docs/two-foundations.md` §2).

Main statements: `ne_diagonal`, `not_fits_diagonal`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Limits.Model.Diagonal
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- The diagonal of the decoder `d` at the rank `r`: some label `x` of rank `r` is registered at
the name `0`, and its reading by `d` does not hold at the world of that tag alone. -/
def diagonal (d : Label I B GF U → IProp I B GF) (r : I) : IProp I B GF :=
  iprop(∃ x : LabelAt B GF U r, tagAt r 0 x ∧ ⌜¬(d ⟨r, x⟩).holds (World.tagPoint r 0 x)⌝)

/-- No decoder reads a label of rank `r` as the diagonal at `r`. -/
theorem ne_diagonal (d : Label I B GF U → IProp I B GF) (r : I) (x : LabelAt B GF U r) :
    d ⟨r, x⟩ ≠ diagonal d r := by
  intro e
  have no : ¬(d ⟨r, x⟩).holds (World.tagPoint r 0 x) := fun hx => by
    have hdiag : (diagonal d r).holds (World.tagPoint r 0 x) := e ▸ hx
    obtain ⟨x', hx'⟩ := Pred.exists_holds.mp hdiag
    obtain ⟨ht, hn⟩ := Pred.and_holds.mp hx'
    obtain ⟨-, rfl⟩ := eq_of_tagAt_holds_point ht
    exact (Pred.pure_holds.mp hn).1 hx
  apply no
  rw [e]
  exact Pred.exists_holds.mpr ⟨x, Pred.and_holds.mpr ⟨tagAt_holds_point,
    Pred.pure_holds.mpr ⟨no, (tagAt r 0 x).holds_valid tagAt_holds_point⟩⟩⟩

/-- At an interpretation that reads the native labels, the diagonal of its decoder at the rank `r`
does not fit at `r`: if it did, a native label of rank `r` would read as it. -/
theorem not_fits_diagonal [NativeLabel U] {D : (r : I) → LabelAt B GF U r → IProp I B GF}
    [ReadsNative D] (r : I) : ¬Fits r (diagonal (dec D) r) := fun h =>
  ne_diagonal (dec D) r (NativeLabel.native (repr r (diagonal (dec D) r)))
    (ReadsNative.read_repr h)

end Limits.Model.Diagonal
end NoStepIndex

end
