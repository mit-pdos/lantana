/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.IProp

/-! # The names and labels of a world

The words of a world signature `GF` for the labels of its registry of invariants:
`GF.NameAt r`, the names of rank `r` (the application labels over the propositions that fit at
`r`); `GF.Labels`, the labels of the world (a rank, and at it a native label or a name); and
`GF.label r u`, the label of the name `u` of rank `r`. -/

@[expose] public section

namespace Lantana
open Iris NoStepIndex

universe u

namespace WorldSig

variable (GF : WorldSig.{u})

/-- The names of rank `r`: the application labels over the propositions that fit at `r`. -/
abbrev NameAt (r : GF.I) : Type (u + 1) := GF.U (Carrier (GRes GF.G) GF.F r)

/-- The labels of the world: a rank, and at it a native label or a name. -/
abbrev Labels : Type (u + 1) := Label GF.I (GRes GF.G) GF.F (WithNative GF.U)

/-- The label of the name `u` of rank `r`. -/
abbrev label (r : GF.I) (u : GF.NameAt r) : GF.Labels := ⟨r, .inr u⟩

end WorldSig

end Lantana
