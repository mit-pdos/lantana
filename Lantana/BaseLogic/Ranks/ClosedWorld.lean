/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.Mask.FUpd
public import Lantana.BaseLogic.Ranks.Names

/-! # Closed worlds

`WorldSig.closedWith G N`, the world signature of the cameras `G` with the names `N` at every rank
(a name `n : N` is one of the world by coercion), `WorldSig.closed G`, the closed world with no
names and the empty interpretation `WorldSig.closed.invGS`, and `WorldSig.withLabels G U`, the
world of the cameras `G` whose names are the labels `U` over the carrier of their rank. -/

@[expose] public noncomputable section

namespace Lantana

open Iris NoStepIndex

universe u v

/-! ## The world signatures -/

/-- The closed world signature of the cameras `G` with the names `N` at every rank, lifted to the
universe of the cameras: the registry of invariants over the native labels and the names. A
`def`, so that the instances stated over a world signature are found at it. -/
def WorldSig.closedWith (G : GSig.{max u v + 1}) (N : Type v) : WorldSig.{max u v} where
  G := G
  F := Over (WithNative fun _ => ULift.{max u v + 1} N) RegF
  U := fun _ => ULift.{max u v + 1} N

/-- The closed world signature of the cameras `G`: the closed world with no names. -/
abbrev WorldSig.closed (G : GSig.{u + 1}) : WorldSig.{u} :=
  WorldSig.closedWith.{u, 0} G PEmpty

/-- The closed world signature of the cameras `G` whose names over a carrier are the labels
`U` (as formulas over the propositions of a rank): the registry of invariants over the native
labels and `U`. A `def`, as `closedWith`. -/
def WorldSig.withLabels (G : GSig.{u + 1}) (U : Type (u + 1) → Type (u + 1)) : WorldSig.{u} where
  G := G
  F := Over (WithNative U) RegF
  U := U

namespace WorldSig.closedWith

variable {G : GSig.{max u v + 1}} {N : Type v} {r : (closedWith.{u, v} G N).I}

/-! ## The names -/

/-- The name `n`, at the rank `r`. -/
@[coe] def name (n : N) : (closedWith.{u, v} G N).NameAt r := ULift.up n

/-- The element of `N` that the name `u` is. -/
@[coe] def ofName (u : (closedWith.{u, v} G N).NameAt r) : N := ULift.down u

instance : CoeTail N ((closedWith.{u, v} G N).NameAt r) := ⟨name⟩

instance : CoeOut ((closedWith.{u, v} G N).NameAt r) N := ⟨ofName⟩

end WorldSig.closedWith

/-! ## The interpretation of the closed world with no names -/

namespace WorldSig.closed

variable {G : GSig.{u + 1}}

/-- No names: the empty interpretation. -/
def interp : (r : (closed G).I) → (closed G).NameAt r → IProp (closed G) :=
  fun _ u => nomatch u.down

instance : Stratified (interp (G := G)) := ⟨fun _ u => nomatch u.down⟩

/-- The interpretation of the names: there are none. -/
instance invGS : InvGS (closed G) := ⟨interp⟩

end WorldSig.closed

end Lantana
