module

public import NoStepIndex.Model.Formula.Syntax

/-! # Mask maps

A mask map (`MaskMap`) reads the mask codes of a library as sets of names below `Rank.succ r`.
It is a parameter of the validities that need masks, so two libraries share a map or not, and the
mask codes do not depend on the rank; the libraries whose claims carry masks use it, as the calls
do (`ProgramLogic/Formula/Calls.lean`), and so does the import above a level. The masks of a rank
(`MaskAt`, `MaskAt.full`) are mask codes read as themselves (`MaskMap.ground`). An import asks
that one map read every mask code as a larger set than another (`MaskMap.Le`): the map lifted to
a higher rank reads every mask code as below (`MaskMap.lift`), and the map above adds the names
of the ranks from `Rank.succ r` to the rank above, so a full mask stays full (`MaskMap.above`,
`MaskMap.above_read_eq`). See `docs/two-foundations.md` §5. -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u m

variable {I : Type u} [Rank I] {r r' : I}

/-- The meaning of the mask codes `M` at the rank `r`: each mask code reads as a set of names below
`Rank.succ r`. -/
structure MaskMap (r : I) (M : Type m) where
  /-- The set of names of a mask code. -/
  read : M → NSet (IName I)
  /-- A mask code reads as a set of names below `Rank.succ r`. -/
  subset : ∀ E, NSet.Subset (read E) (below (Rank.succ r))

/-- The masks of the rank `r`: the sets of names below `Rank.succ r`. -/
abbrev MaskAt (r : I) : Type u := {E : NSet (IName I) // NSet.Subset E (below (Rank.succ r))}

/-- The full mask of the rank `r`: every name below `Rank.succ r`. -/
abbrev MaskAt.full (r : I) : MaskAt r := ⟨below (Rank.succ r), NSet.Subset.refl _⟩

/-- The masks of the rank `r` as mask codes, each read as itself. -/
abbrev MaskMap.ground (r : I) : MaskMap r (MaskAt r) :=
  ⟨fun E => E.val, fun E => E.property⟩

/-! ## The masks above -/

section Above
variable {M : Type m}

/-- Every mask code reads under `masks'` as a larger set of names than under `masks`. -/
def MaskMap.Le (masks : MaskMap r M) (masks' : MaskMap r' M) : Prop :=
  ∀ E, NSet.Subset (masks.read E) (masks'.read E)

variable (masks : MaskMap r M) (hr : r ≤ r')

/-- The mask map of the rank `r'` that reads every mask code as `masks` does. -/
abbrev MaskMap.lift : MaskMap r' M :=
  ⟨masks.read, fun E => (masks.subset E).trans (below_mono (Rank.succ_le_succ_iff.2 hr))⟩

theorem MaskMap.le_lift : masks.Le (masks.lift hr) := fun _ =>
  NSet.Subset.refl _

/-- The mask map of the rank `r'` above `masks`: a mask code reads as the names that `masks` reads
and those of the ranks from `Rank.succ r` to `r'`. So no mask code reads above as a mask that
leaves out the names of such a rank. -/
abbrev MaskMap.above : MaskMap r' M where
  read E := NSet.union (masks.read E) (NSet.diff (below (Rank.succ r')) (below (Rank.succ r)))
  subset E k hk := hk.elim
    (fun hk => below_mono (Rank.succ_le_succ_iff.2 hr) k (masks.subset E k hk))
    (fun hk => hk.1)

theorem MaskMap.le_above : masks.Le (masks.above hr) := fun _ =>
  NSet.subset_union_left _ _

/-- A mask code that reads below as every name below `Rank.succ r` reads above as every name below
`Rank.succ r'`. -/
theorem MaskMap.above_read_eq {E : M} (hE : masks.read E = below (Rank.succ r)) :
    (masks.above hr).read E = below (Rank.succ r') :=
  (congrArg (fun X => NSet.union X _) hE).trans
    (NSet.union_diff_of_subset (below_mono (Rank.succ_le_succ_iff.2 hr)))

end Above

end Formula
end NoStepIndex

end
