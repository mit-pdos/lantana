module

public import NoStepIndex.Model.Inv.Limits
public import NoStepIndex.Model.Tower.Floor

/-! # The floor of a handle at the rank of its label

The floor at `r` of a proposition that owns a tag of rank `r` (`tagAt r i x`) is `False`
(`floor_of_entails_exists_tag`), since the world below `r` holds no tag of rank `r`; so is the
floor at `r` of the handle of an invariant at a label of rank `r` (`floor_invAt`). The handle
does not fit at `r` (`not_fits_invAt`), and the greatest proposition below it that fits there
holds nowhere: native storage at `r`, with or without the floor, holds no body that owns a handle
of rank `r`. Such a body is held by a label that is not native, which the interpretation reads;
this is why a family of labels is chosen beside the native labels, and why a claim that opens the
invariants of its rank is stored there through what is known (`docs/two-foundations.md` §2,
"The floor").

Main statements: `floor_of_entails_exists_tag`, `floor_invAt`. -/

@[expose] public section

namespace NoStepIndex
namespace Limits.Model.FloorHandle
open Iris Iris.BI Iris.ProofMode ORA

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- The floor at `r` of a proposition that owns a tag of rank `r` is `False`. -/
theorem floor_of_entails_exists_tag {r : I} {P : IProp I B GF}
    (hP : P ⊢ ∃ (i : Name) (x : LabelAt B GF U r), tagAt r i x) :
    floor r P ⊢ iprop(False) := fun w hw => by
  obtain ⟨-, hP'⟩ := floor_holds_sect.mp hw
  obtain ⟨i, hi⟩ := Pred.exists_holds.mp (hP _ hP')
  obtain ⟨x, ht⟩ := Pred.exists_holds.mp hi
  exact (tagAt_not_holds_sect ht).elim

/-- The floor at `r` of the handle of an invariant at a label of rank `r` is `False`. -/
theorem floor_invAt {N : NSet Name} {r : I} {x : LabelAt B GF U r} :
    floor r (invAt N r x) ⊢ iprop(False) := by
  refine floor_of_entails_exists_tag ?_
  unfold invAt
  iintro ⟨%i, -, #Ht⟩
  iexists i, x
  iexact Ht

end Limits.Model.FloorHandle
end NoStepIndex

end
