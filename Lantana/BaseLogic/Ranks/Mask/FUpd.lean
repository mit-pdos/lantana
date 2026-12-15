/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.Names
public import Lantana.BaseLogic.Mask.FUpd

/-! # The invariant state of a world signature

`InvGS GF` is the invariant state of the world signature `GF`: a stratified interpretation of
the labels of the registry of invariants of the world (`InvIn GF.F GF.U`), which reads a native
label as its lift (`ReadsNative`). It gives the decoder of the development (`InvGS.toDecGS`), so
the fancy update `|={E₁,E₂}=> P` of `IProp GF` is `DecGS.fupd` at `dec InvGS.interp`. -/

@[expose] public noncomputable section

namespace Lantana
open Iris NoStepIndex

universe u

export NoStepIndex (Carrier Stratified ReadsNative)

/-- The invariant state of a world signature: a stratified interpretation of the labels that
reads a native label as its lift. -/
class InvGS (GF : WorldSig.{u}) where
  /-- The interpretation of the labels. -/
  interp : (r : GF.I) → GF.U (Carrier (GRes GF.G) GF.F r) → IProp GF
  /-- The interpretation is stratified. -/
  [stratified : Stratified interp]
  /-- The interpretation reads a native label as its lift. -/
  [readsNative : ReadsNative interp]

attribute [instance] InvGS.stratified InvGS.readsNative

variable {GF : WorldSig.{u}}

/-- The decoder of the development, as the decoder of the logic. -/
instance InvGS.toDecGS [G : InvGS GF] : DecGS (IProp GF) GF.Labels :=
  ⟨dec G.interp⟩

end Lantana
