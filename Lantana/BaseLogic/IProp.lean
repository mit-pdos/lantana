/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Ghost.Own

/-! # The propositions of Lantana

A world signature `GF` fixes the rank order of the invariants, the cameras of the ghost state and
the application labels. `IProp GF` is the type of propositions of the tower of worlds at that
signature (`no-step-index/README.md`); `ElemG GF A` places the camera `A` in the ghost state, so
that `iOwn γ a : IProp GF` owns `a : A` at the ghost name `γ`. -/

@[expose] public section

namespace Lantana
open Iris NoStepIndex

universe u v

/-- A world signature: the rank order, the cameras of the ghost state, the application labels. -/
structure WorldSig where
  /-- The rank order of the invariants. -/
  I : Type u
  [rank : Rank I]
  /-- The cameras of the ghost state. -/
  G : GSig.{u}
  /-- The application labels, over the raw predicates of a rank. -/
  U : Type u → Type u

attribute [instance] WorldSig.rank

/-- The propositions at a world signature. -/
abbrev IProp (GF : WorldSig.{u}) : Type u := NoStepIndex.IProp GF.I (GRes GF.G) GF.U

/-- The camera `A` is in the ghost state of `GF`. -/
abbrev ElemG (GF : WorldSig.{u}) (A : Type v) [ORA A] :=
  NoStepIndex.ElemG GF.G A

end Lantana
