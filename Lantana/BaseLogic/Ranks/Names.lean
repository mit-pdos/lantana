/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.IProp

/-! # The labels of a world

The words of a world signature `GF` for the labels of its registry of invariants:
`GF.LabelAt r`, the labels of rank `r` (the family `GF.U` over the raw predicates of rank `r`);
`GF.Labels`, the labels of the world (a rank, and a label of that rank); and `GF.label r u`, the
label `u` of rank `r`. -/

@[expose] public section

namespace Lantana
open Iris NoStepIndex

universe u

namespace WorldSig

variable (GF : WorldSig.{u})

/-- The labels of rank `r`: the family of labels of the world over the raw predicates of rank
`r`. -/
abbrev LabelAt (r : GF.I) : Type (u + 1) := GF.U (Carrier (GRes GF.G) GF.F r)

/-- The labels of the world: a rank, and a label of that rank. -/
abbrev Labels : Type (u + 1) := Label GF.I (GRes GF.G) GF.F GF.U

/-- The label `u` of rank `r`. -/
abbrev label (r : GF.I) (u : GF.LabelAt r) : GF.Labels := ⟨r, u⟩

end WorldSig

end Lantana
