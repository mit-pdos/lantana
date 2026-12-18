module

public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Model.Tower.Floor

/-! # The floor of a handle at the rank of its label

The floor at `r` of a proposition that owns the tag of a cell of rank `r` is `False`
(`floor_of_entails_exists_tag`), since the world below `r` holds no cell of rank `r`; so is the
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
namespace Limits.FloorHandle
open Iris Iris.BI ORA Registry

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- The floor at `r` of a proposition that owns a tag of a cell of rank `r` is `False`. -/
theorem floor_of_entails_exists_tag {r : I} {P : IProp I B GF}
    (hP : P ⊢ ∃ (k : IName I) (c : Label I B GF U), ⌜k.1 = r⌝ ∧ Registry.tag k c) :
    floor r P ⊢ iprop(False) := fun w hw => by
  obtain ⟨-, hP'⟩ := floor_holds_sect.mp hw
  obtain ⟨k, hk⟩ := Pred.exists_holds.mp (hP _ hP')
  obtain ⟨⟨s, x⟩, hc⟩ := Pred.exists_holds.mp hk
  obtain ⟨hkr, ht⟩ := Pred.and_holds.mp hc
  obtain ⟨hkr, -⟩ := Pred.pure_holds.mp hkr
  subst hkr
  rw [tag_eq] at ht
  obtain ⟨he, ho⟩ := Pred.and_holds.mp ht
  obtain ⟨e, -⟩ := Pred.pure_holds.mp he
  subst e
  exact (tagAt_not_holds_sect ho).elim

/-- The floor at `r` of the handle of an invariant at a label of rank `r` is `False`. -/
theorem floor_invAt {N : NSet Name} {r : I} {x : LabelAt B GF U r} :
    floor r (invAt N r x) ⊢ iprop(False) := by
  refine floor_of_entails_exists_tag ?_
  rw [invAt, inv_eq]
  iintro ⟨%k, -, #Ht⟩
  ihave %hr := tag_admits $$ Ht
  iexists k, _
  iframe Ht
  ipureintro; exact (admits_iff.1 hr).symm

end Limits.FloorHandle
end NoStepIndex

end
