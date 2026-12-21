module

public import NoStepIndex.Model.Inv.Limits

/-! # The diagonal of a decoder

No decoder reads a label of rank `r` as its diagonal at `r` (`ne_diagonal`): that label would hold
at the world of its tag exactly when it fails there. So at an interpretation that reads the native
labels the diagonal does not fit at `r` (`not_fits_diagonal`; `docs/two-foundations.md` §2). -/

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

theorem not_fits_diagonal [NativeLabel U] {D : (r : I) → LabelAt B GF U r → IProp I B GF}
    [ReadsNative D] (r : I) : ¬Fits r (diagonal (dec D) r) := fun h =>
  ne_diagonal (dec D) r (NativeLabel.native (repr r (diagonal (dec D) r)))
    (ReadsNative.read_repr h)

end Limits.Model.Diagonal
end NoStepIndex

end
