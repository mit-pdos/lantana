/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.EraRegistry
public import Lantana.Trace.Ranks.AtWorld

/-! # ToyMach's ghost state at a world

`ToyGpreS GF` and `ToyGS GF`, the toy's cameras and ghost state at a world, and `EraLabels GF`,
the labels of the eras' groups at a world, exported beside the common classes; the toy's cameras
are found at a closed world. -/

@[expose] public section

namespace Lantana.World

open NoStepIndex

universe u

/-- The toy's cameras, before allocation, at a world. -/
abbrev ToyGpreS (GF : WorldSig.{u}) := ToyMach.ToyGpreS GF.G

/-- The toy's ghost state, at a world. -/
abbrev ToyGS (GF : WorldSig.{u}) := ToyMach.ToyGS GF.G

/-- The labels of the eras' groups, at a world. -/
abbrev EraLabels (GF : WorldSig.{u}) [DecGS (IProp GF) (Label GF.I (GRes GF.G) GF.F GF.U)]
    [ModelGS ToyMach.Idx GF] [TemporalGS ToyMach.Expr ToyMach.State ToyMach.Event GF] :=
  ToyMach.EraLabels (IProp GF)

end Lantana.World

namespace Lantana.ToyMach

export Lantana.World (ToyGpreS ToyGS EraLabels)

end Lantana.ToyMach

namespace Lantana.WorldSig.closedWith

universe u v

instance toyGpreS {G : Ghost.GSig.{max (u + 1) (v + 1)}} {N : Type v} [h : ToyMach.ToyGpreS G] :
    ToyMach.ToyGpreS (closedWith.{u, v} G N).G := h

end Lantana.WorldSig.closedWith
