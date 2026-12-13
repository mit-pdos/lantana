/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.EraRegistry
public import Lantana.Trace.Ranks.AtWorld

/-! # ToyMach's ghost state at a world

`ToyGpreS GF` and `ToyGS GF`, the toy's cameras and ghost state at a world, and `EraLabels GF`,
the labels of the eras' groups at a world, the forms at a world of `ToyGpreS_gen`, `ToyGS_gen`
and `EraLabels_gen`; the toy's cameras are found at a closed world. -/

@[expose] public section

namespace Lantana.ToyMach

open NoStepIndex

universe u

/-- The toy's cameras, before allocation, at a world. -/
abbrev ToyGpreS (GF : WorldSig.{u}) := ToyGpreS_gen GF.G

/-- The toy's ghost state, at a world. -/
abbrev ToyGS (GF : WorldSig.{u}) := ToyGS_gen GF.G

/-- The labels of the eras' groups, at a world. -/
abbrev EraLabels (GF : WorldSig.{u})
    [DecGS (IProp GF) (NoStepIndex.Label GF.I (GRes GF.G) GF.F GF.U)]
    [ModelGS ToyMach.Idx GF] [TemporalGS ToyMach.Expr ToyMach.State ToyMach.Event GF] :=
  EraLabels_gen (IProp GF)

end Lantana.ToyMach

namespace Lantana.WorldSig.closedWith

universe u v

instance toyGpreS {G : Ghost.GSig.{max (u + 1) (v + 1)}} {N : Type v} [h : ToyMach.ToyGpreS_gen G] :
    ToyMach.ToyGpreS_gen (closedWith.{u, v} G N).G := h

end Lantana.WorldSig.closedWith
