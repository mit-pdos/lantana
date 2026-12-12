/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.IProp
public import Lantana.BaseLogic.Mask.FUpd

/-! # The invariant state of a world signature

`InvGS GF` is the invariant state of the world signature `GF`: a stratified interpretation of
the application labels, over the registry of invariants of the world (`InvIn GF.F GF.U`). It
gives the decoder of the development (`InvGS.toLabelGS`, `InvGS.toDecGS`), so the fancy update
`|={E₁,E₂}=> P` of `IProp GF` is `DecGS.fupd` at `dec InvGS.interp`. -/

@[expose] public noncomputable section

namespace Lantana
open Iris NoStepIndex

universe u

export NoStepIndex (Carrier Stratified)

/-- The invariant state of a world signature: a stratified interpretation of the application
labels. -/
class InvGS (GF : WorldSig.{u}) where
  /-- The interpretation of the application labels. -/
  interp : (r : GF.I) → GF.U (Carrier (GRes GF.G) GF.F r) → IProp GF
  /-- The interpretation is stratified. -/
  [stratified : Stratified interp]

attribute [instance] InvGS.stratified

variable {GF : WorldSig.{u}}

/-- The decoder of the development: the interpretation of the application labels. -/
instance InvGS.toLabelGS [G : InvGS GF] : LabelGS GF.I (GRes GF.G) GF.F GF.U := ⟨G.interp⟩

/-- The decoder of the development, as the decoder of the logic. -/
instance InvGS.toDecGS [G : InvGS GF] :
    DecGS (IProp GF) (Label GF.I (GRes GF.G) GF.F GF.U) :=
  ⟨dec G.interp⟩

end Lantana
