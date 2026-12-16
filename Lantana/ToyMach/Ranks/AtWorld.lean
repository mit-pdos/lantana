/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources
public import Lantana.Trace.Ranks.AtWorld

/-! # ToyMach's ghost state at a world

`ToyGpreS GF` and `ToyGS GF`, the toy's cameras and ghost state at a world, the forms at a world
of `ToyGpreS_gen` and `ToyGS_gen`; the toy's cameras are found at a closed world. -/

@[expose] public section

namespace Lantana.ToyMach

open NoStepIndex

universe u

/-- The toy's cameras, before allocation, at a world. -/
abbrev ToyGpreS (GF : WorldSig.{u}) := ToyGpreS_gen GF.G

/-- The toy's ghost state, at a world. -/
abbrev ToyGS (GF : WorldSig.{u}) := ToyGS_gen GF.G

end Lantana.ToyMach

namespace Lantana.WorldSig.withLabels

universe u

instance toyGpreS {G : Ghost.GSig.{u + 1}} {U : Type (u + 1) → Type (u + 1)}
    [NoStepIndex.NativeLabel U] [h : ToyMach.ToyGpreS_gen G] :
    ToyMach.ToyGpreS_gen (withLabels G U).G := h

end Lantana.WorldSig.withLabels
