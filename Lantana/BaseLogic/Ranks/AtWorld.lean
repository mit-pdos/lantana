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
public import Lantana.BaseLogic.GhostMapP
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
invariant state. At a closed world (`WorldSig.closedWith G N`,
`WorldSig.closed G`, `WorldSig.withLabels G U`) the cameras of `G` are found: an instance at `G`
is one at `(WorldSig.closedWith G N).G` and at `(WorldSig.withLabels G U).G`. -/

@[expose] public section

namespace Lantana

open Iris Iris.Std

universe u v w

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

/-- The camera of persistent ghost maps, at a world. -/
abbrev GhostMapPG (GF : WorldSig.{u}) (K V : Type _) (H : Type _ → Type _)
    [LawfulFiniteMap H K] :=
  GhostMapPG_gen GF.G K V H

/-- The camera of lock levels, at a world. -/
abbrev LockLevelG (GF : WorldSig.{u}) := LockLevelG_gen GF.G

/-- The camera of persistent monotone lists, at a world. -/
abbrev MonoListPG (GF : WorldSig.{u}) (α : Type v) := MonoListPG_gen GF.G α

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

/-! ## The cameras of a closed world

Each instance of a class at a ghost signature `G` is one at every closed world of `G`. -/

namespace Lantana.WorldSig.closedWith

open Iris Iris.Std Lantana.Model

universe u v

variable {G : Ghost.GSig.{max u v + 1}} {N : Type v}

instance elemG {A : Type _} [ORA A] [h : Ghost.ElemG G A] :
    Ghost.ElemG (closedWith.{u, v} G N).G A := h

instance ghostMapG {K V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H K]
    [h : Lantana.GhostMapG_gen G K V H] :
    Lantana.GhostMapG_gen (closedWith.{u, v} G N).G K V H := h

instance ghostVarG {A : Type _} [h : Lantana.GhostVarG_gen G A] :
    Lantana.GhostVarG_gen (closedWith.{u, v} G N).G A := h

instance monoListG {α : Type _} [h : Lantana.MonoListG_gen G α] :
    Lantana.MonoListG_gen (closedWith.{u, v} G N).G α := h

instance monoNatG [h : Lantana.MonoNatG_gen G] : Lantana.MonoNatG_gen (closedWith.{u, v} G N).G := h

instance monoZG [h : Lantana.MonoZG_gen G] : Lantana.MonoZG_gen (closedWith.{u, v} G N).G := h

instance genHeapPreS {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]
    [h : Lantana.genHeapPreS_gen L V G H] :
    Lantana.genHeapPreS_gen L V (closedWith.{u, v} G N).G H := h

instance ghostMapPG {K V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H K]
    [h : Lantana.GhostMapPG_gen G K V H] :
    Lantana.GhostMapPG_gen (closedWith.{u, v} G N).G K V H := h

instance lockLevelG [h : Lantana.LockLevelG_gen G] :
    Lantana.LockLevelG_gen (closedWith.{u, v} G N).G := h

instance monoListPG {α : Type _} [h : Lantana.MonoListPG_gen G α] :
    Lantana.MonoListPG_gen (closedWith.{u, v} G N).G α := h

instance cInvG [h : Lantana.CInvG_gen G] : Lantana.CInvG_gen (closedWith.{u, v} G N).G := h

instance invHeapGpreS {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]
    [h : Lantana.InvHeapGpreS_gen L V G H] :
    Lantana.InvHeapGpreS_gen L V (closedWith.{u, v} G N).G H := h

instance modelGpreS {Idx : Type} [h : Lantana.ModelGpreS_gen Idx G] :
    Lantana.ModelGpreS_gen Idx (closedWith.{u, v} G N).G := h

instance oSatGpreS [h : Model.OSatGpreS_gen G] : Model.OSatGpreS_gen (closedWith.{u, v} G N).G := h

instance oWitGpreS [h : Model.OWitGpreS_gen G] : Model.OWitGpreS_gen (closedWith.{u, v} G N).G := h

instance oForestGpreS [h : Model.OForestGpreS_gen G] :
    Model.OForestGpreS_gen (closedWith.{u, v} G N).G := h

instance oFairGpreS {Idx : Type} [h : Model.OFairGpreS_gen Idx G] :
    Model.OFairGpreS_gen Idx (closedWith.{u, v} G N).G := h

end Lantana.WorldSig.closedWith

/-! ## The cameras of a world with labels

Each instance of a class at a ghost signature `G` is one at every world `WorldSig.withLabels G U`. -/

namespace Lantana.WorldSig.withLabels

open Iris Iris.Std Lantana.Model

universe u

variable {G : Ghost.GSig.{u + 1}} {U : Type (u + 1) → Type (u + 1)}

instance elemG {A : Type _} [ORA A] [h : Ghost.ElemG G A] :
    Ghost.ElemG (withLabels G U).G A := h

instance ghostMapG {K V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H K]
    [h : Lantana.GhostMapG_gen G K V H] :
    Lantana.GhostMapG_gen (withLabels G U).G K V H := h

instance ghostVarG {A : Type _} [h : Lantana.GhostVarG_gen G A] :
    Lantana.GhostVarG_gen (withLabels G U).G A := h

instance monoListG {α : Type _} [h : Lantana.MonoListG_gen G α] :
    Lantana.MonoListG_gen (withLabels G U).G α := h

instance monoNatG [h : Lantana.MonoNatG_gen G] : Lantana.MonoNatG_gen (withLabels G U).G := h

instance monoZG [h : Lantana.MonoZG_gen G] : Lantana.MonoZG_gen (withLabels G U).G := h

instance genHeapPreS {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]
    [h : Lantana.genHeapPreS_gen L V G H] :
    Lantana.genHeapPreS_gen L V (withLabels G U).G H := h

instance ghostMapPG {K V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H K]
    [h : Lantana.GhostMapPG_gen G K V H] :
    Lantana.GhostMapPG_gen (withLabels G U).G K V H := h

instance lockLevelG [h : Lantana.LockLevelG_gen G] :
    Lantana.LockLevelG_gen (withLabels G U).G := h

instance monoListPG {α : Type _} [h : Lantana.MonoListPG_gen G α] :
    Lantana.MonoListPG_gen (withLabels G U).G α := h

instance cInvG [h : Lantana.CInvG_gen G] : Lantana.CInvG_gen (withLabels G U).G := h

instance invHeapGpreS {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]
    [h : Lantana.InvHeapGpreS_gen L V G H] :
    Lantana.InvHeapGpreS_gen L V (withLabels G U).G H := h

instance modelGpreS {Idx : Type} [h : Lantana.ModelGpreS_gen Idx G] :
    Lantana.ModelGpreS_gen Idx (withLabels G U).G := h

instance oSatGpreS [h : Model.OSatGpreS_gen G] : Model.OSatGpreS_gen (withLabels G U).G := h

instance oWitGpreS [h : Model.OWitGpreS_gen G] : Model.OWitGpreS_gen (withLabels G U).G := h

instance oForestGpreS [h : Model.OForestGpreS_gen G] :
    Model.OForestGpreS_gen (withLabels G U).G := h

instance oFairGpreS {Idx : Type} [h : Model.OFairGpreS_gen Idx G] :
    Model.OFairGpreS_gen Idx (withLabels G U).G := h

end Lantana.WorldSig.withLabels
