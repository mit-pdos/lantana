/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.GenHeap
public import Lantana.BaseLogic.Ghost.Lib.GhostVar
public import Lantana.BaseLogic.Ghost.Lib.MonoList
public import Lantana.BaseLogic.Ghost.Lib.MonoNat
public import Lantana.BaseLogic.Ghost.Lib.MonoZ
public import Lantana.BaseLogic.CInvariants
public import Lantana.BaseLogic.FUpd
public import Lantana.BaseLogic.InvHeap
public import Lantana.BaseLogic.LockLevel
public import Lantana.BaseLogic.Model.MUpd
public import Lantana.BaseLogic.Model.OFair
public import Lantana.BaseLogic.Model.OForest
public import Lantana.BaseLogic.Model.ModelHistory
public import Lantana.BaseLogic.Ranks.ClosedWorld

/-! # The classes of the base logic at a world

For a class `C_gen` of the base logic over a ghost signature, `C` is its form at a world `GF`, in
the same namespace (`ModelGS Idx GF := ModelGS_gen Idx GF.G`, `GhostVarG GF A`,
`GhostMapG GF K V H`, …), and `ModelGS.ofNames γ` the model's ghost state at names;
`fupd_soundness_emp GF` is soundness at a world and `InvGS.fupd` the fancy update at its
invariant state. -/

@[expose] public section

namespace Lantana

open Iris Iris.Std

universe u w

/-! ## The ghost libraries -/

/-- The camera of ghost maps from `K` to `V` over `H`, at a world. -/
abbrev GhostMapG (GF : WorldSig.{u}) (K V : Type _) (H : Type _ → Type _)
    [LawfulFiniteMap H K] :=
  GhostMapG_gen GF.G K V H

/-- The camera of ghost variables of `A`, at a world. -/
abbrev GhostVarG (GF : WorldSig.{u}) (A : Type w) := GhostVarG_gen GF.G A

/-- The camera of monotone lists of `α`, at a world. -/
abbrev MonoListG (GF : WorldSig.{u}) (α : Type _) := MonoListG_gen GF.G α

/-- The camera of monotone naturals, at a world. -/
abbrev MonoNatG (GF : WorldSig.{u}) := MonoNatG_gen GF.G

/-- The camera of monotone integers, at a world. -/
abbrev MonoZG (GF : WorldSig.{u}) := MonoZG_gen GF.G

/-- The cameras of a heap from `L` to `V`, before allocation, at a world. -/
abbrev genHeapPreS (L V : Type _) (GF : WorldSig.{u}) (H : Type _ → Type _)
    [LawfulFiniteMap H L] :=
  genHeapPreS_gen L V GF.G H

/-- The ghost state of a heap from `L` to `V`, at a world. -/
abbrev genHeapGS (L V : Type _) (GF : WorldSig.{u}) (H : Type _ → Type _)
    [LawfulFiniteMap H L] :=
  genHeapGS_gen L V GF.G H

/-- The camera of lock levels, at a world. -/
abbrev LockLevelG (GF : WorldSig.{u}) := LockLevelG_gen GF.G

/-- The camera of the tokens of cancelable invariants, at a world. -/
abbrev CInvG (GF : WorldSig.{u}) := CInvG_gen GF.G

/-- The camera of the invariant heap, before allocation, at a world. -/
abbrev InvHeapGpreS (L V : Type _) (GF : WorldSig.{u}) (H : Type _ → Type _)
    [LawfulFiniteMap H L] :=
  InvHeapGpreS_gen L V GF.G H

/-- The ghost state of the invariant heap, at a world. -/
abbrev InvHeapGS (L V : Type _) (GF : WorldSig.{u}) (H : Type _ → Type _)
    [LawfulFiniteMap H L] :=
  InvHeapGS_gen L V GF.G H

/-! ## The model of obligations -/

/-- The cameras of the model, before allocation, at a world. -/
abbrev ModelGpreS (Idx : Type) (GF : WorldSig.{u}) := ModelGpreS_gen Idx GF.G

/-- The ghost state of the model, at a world. -/
abbrev ModelGS (Idx : Type) (GF : WorldSig.{u}) := ModelGS_gen Idx GF.G

/-- The ghost state of the model at the names `γ`, at a world. -/
abbrev ModelGS.ofNames {Idx : Type} {GF : WorldSig.{u}} [ModelGpreS Idx GF] (γ : ModelNames) :
    ModelGS Idx GF :=
  ModelGS_gen.ofNames γ

namespace Model

/-- The cameras of the obligation state, at a world. -/
abbrev OSatGpreS (GF : WorldSig.{u}) := OSatGpreS_gen GF.G

/-- The ghost state of the obligation state, at a world. -/
abbrev OSatGS (GF : WorldSig.{u}) := OSatGS_gen GF.G

/-- The cameras of the witnesses, at a world. -/
abbrev OWitGpreS (GF : WorldSig.{u}) := OWitGpreS_gen GF.G

/-- The ghost state of the witnesses, at a world. -/
abbrev OWitGS (GF : WorldSig.{u}) := OWitGS_gen GF.G

/-- The cameras of the forest, at a world. -/
abbrev OForestGpreS (GF : WorldSig.{u}) := OForestGpreS_gen GF.G

/-- The ghost state of the forest, at a world. -/
abbrev OForestGS (GF : WorldSig.{u}) := OForestGS_gen GF.G

/-- The cameras of the fairness witnesses, at a world. -/
abbrev OFairGpreS (Idx : Type) (GF : WorldSig.{u}) := OFairGpreS_gen Idx GF.G

/-- The ghost state of the fairness witnesses, at a world. -/
abbrev OFairGS (Idx : Type) (GF : WorldSig.{u}) := OFairGS_gen Idx GF.G

/-- The camera of the model history, at a world. -/
abbrev MHistGpreS (GF : WorldSig.{u}) := MHistGpreS_gen GF.G

/-- The ghost state of the model history, at a world. -/
abbrev MHistGS (GF : WorldSig.{u}) := MHistGS_gen GF.G

end Model

/-! ## Soundness at a world -/

/-- `fupd_soundness_emp_gen` at a world. -/
theorem fupd_soundness_emp (GF : WorldSig.{u}) [InvGS GF] {φ : Prop}
    (h : ⊢@{IProp GF} |={⊤}=> ⌜φ⌝) : φ :=
  fupd_soundness_emp_gen (IProp GF) h

/-- The fancy update at the invariant state of a world. -/
noncomputable abbrev InvGS.fupd {GF : WorldSig} [G : InvGS GF] (E₁ E₂ : CoPset) (P : IProp GF) :
    IProp GF :=
  DecGS.fupd E₁ E₂ P

end Lantana
