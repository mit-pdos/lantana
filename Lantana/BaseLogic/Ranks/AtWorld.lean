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

For a class `C` of the base logic over a ghost signature, `Lantana.World.C` takes a world `GF` in
its place (`ModelGS Idx GF := Lantana.ModelGS Idx GF.G`, `GhostVarG GF A`, `GhostMapG GF K V H`,
…) and is exported beside `C`, so that `C` reads at a world or at a ghost signature by the type
of its argument; `fupd_soundness_emp GF` is soundness at a world and `InvGS.fupd` the fancy
update at its invariant state. At a closed world (`WorldSig.closedWith G N`, `WorldSig.closed G`)
the cameras of `G` are found: an instance at `G` is one at `(WorldSig.closedWith G N).G`. -/

@[expose] public section

namespace Lantana.World

open Iris Iris.Std

universe u v w

/-! ## The ghost libraries -/

/-- The camera of ghost maps from `K` to `V` over `H`, at a world. -/
abbrev GhostMapG (GF : WorldSig.{u}) (K V : Type _) (H : Type _ → Type _)
    [LawfulFiniteMap H K] :=
  Lantana.GhostMapG GF.G K V H

/-- The camera of ghost variables of `A`, at a world. -/
abbrev GhostVarG (GF : WorldSig.{u}) (A : Type w) := Lantana.GhostVarG GF.G A

/-- The camera of monotone lists of `α`, at a world. -/
abbrev MonoListG (GF : WorldSig.{u}) (α : Type _) := Lantana.MonoListG GF.G α

/-- The camera of monotone naturals, at a world. -/
abbrev MonoNatG (GF : WorldSig.{u}) := Lantana.MonoNatG GF.G

/-- The camera of monotone integers, at a world. -/
abbrev MonoZG (GF : WorldSig.{u}) := Lantana.MonoZG GF.G

/-- The cameras of a heap from `L` to `V`, before allocation, at a world. -/
abbrev genHeapPreS (L V : Type _) (GF : WorldSig.{u}) (H : Type _ → Type _)
    [LawfulFiniteMap H L] :=
  Lantana.genHeapPreS L V GF.G H

/-- The ghost state of a heap from `L` to `V`, at a world. -/
abbrev genHeapGS (L V : Type _) (GF : WorldSig.{u}) (H : Type _ → Type _)
    [LawfulFiniteMap H L] :=
  Lantana.genHeapGS L V GF.G H

/-- The camera of persistent ghost maps, at a world. -/
abbrev GhostMapPG (GF : WorldSig.{u}) (K V : Type _) (H : Type _ → Type _)
    [LawfulFiniteMap H K] :=
  Lantana.GhostMapPG GF.G K V H

/-- The camera of lock levels, at a world. -/
abbrev LockLevelG (GF : WorldSig.{u}) := Lantana.LockLevelG GF.G

/-- The camera of persistent monotone lists, at a world. -/
abbrev MonoListPG (GF : WorldSig.{u}) (α : Type v) := Lantana.MonoListPG GF.G α

/-- The camera of the tokens of cancelable invariants, at a world. -/
abbrev CInvG (GF : WorldSig.{u}) := Lantana.CInvG GF.G

/-- The camera of the invariant heap, before allocation, at a world. -/
abbrev InvHeapGpreS (L V : Type _) (GF : WorldSig.{u}) (H : Type _ → Type _)
    [LawfulFiniteMap H L] :=
  Lantana.InvHeapGpreS L V GF.G H

/-- The ghost state of the invariant heap, at a world. -/
abbrev InvHeapGS (L V : Type _) (GF : WorldSig.{u}) (H : Type _ → Type _)
    [LawfulFiniteMap H L] :=
  Lantana.InvHeapGS L V GF.G H

/-! ## The model of obligations -/

/-- The cameras of the model, before allocation, at a world. -/
abbrev ModelGpreS (Idx : Type) (GF : WorldSig.{u}) := Lantana.ModelGpreS Idx GF.G

/-- The ghost state of the model, at a world. -/
abbrev ModelGS (Idx : Type) (GF : WorldSig.{u}) := Lantana.ModelGS Idx GF.G

/-- The cameras of the obligation state, at a world. -/
abbrev OSatGpreS (GF : WorldSig.{u}) := Model.OSatGpreS GF.G

/-- The ghost state of the obligation state, at a world. -/
abbrev OSatGS (GF : WorldSig.{u}) := Model.OSatGS GF.G

/-- The cameras of the witnesses, at a world. -/
abbrev OWitGpreS (GF : WorldSig.{u}) := Model.OWitGpreS GF.G

/-- The ghost state of the witnesses, at a world. -/
abbrev OWitGS (GF : WorldSig.{u}) := Model.OWitGS GF.G

/-- The cameras of the forest, at a world. -/
abbrev OForestGpreS (GF : WorldSig.{u}) := Model.OForestGpreS GF.G

/-- The ghost state of the forest, at a world. -/
abbrev OForestGS (GF : WorldSig.{u}) := Model.OForestGS GF.G

/-- The cameras of the fairness witnesses, at a world. -/
abbrev OFairGpreS (Idx : Type) (GF : WorldSig.{u}) := Model.OFairGpreS Idx GF.G

/-- The ghost state of the fairness witnesses, at a world. -/
abbrev OFairGS (Idx : Type) (GF : WorldSig.{u}) := Model.OFairGS Idx GF.G

/-- The camera of the model history, at a world. -/
abbrev MHistGpreS (GF : WorldSig.{u}) := Model.MHistGpreS GF.G

/-- The ghost state of the model history, at a world. -/
abbrev MHistGS (GF : WorldSig.{u}) := Model.MHistGS GF.G

/-! ## Soundness at a world -/

/-- `Lantana.fupd_soundness_emp` at a world. -/
theorem fupd_soundness_emp (GF : WorldSig.{u}) [InvGS GF] {φ : Prop}
    (h : ⊢@{IProp GF} |={⊤}=> ⌜φ⌝) : φ :=
  Lantana.fupd_soundness_emp (IProp GF) h

end Lantana.World

namespace Lantana

open Iris.Std

/-- The fancy update at the invariant state of a world. -/
noncomputable abbrev InvGS.fupd {GF : WorldSig} [G : InvGS GF] (E₁ E₂ : CoPset) (P : IProp GF) :
    IProp GF :=
  DecGS.fupd E₁ E₂ P

export Lantana.World (fupd_soundness_emp)

export Lantana.World (GhostMapG GhostVarG MonoListG MonoNatG MonoZG genHeapPreS genHeapGS
  GhostMapPG LockLevelG MonoListPG CInvG InvHeapGpreS InvHeapGS ModelGpreS ModelGS)

end Lantana

namespace Lantana.Model

export Lantana.World (OSatGpreS OSatGS OWitGpreS OWitGS OForestGpreS OForestGS OFairGpreS OFairGS
  MHistGpreS MHistGS)

end Lantana.Model

/-! ## The cameras of a closed world

Each instance of a class at a ghost signature `G` is one at every closed world of `G`. -/

namespace Lantana.WorldSig.closedWith

open Iris Iris.Std Lantana.Model

universe u v

variable {G : Ghost.GSig.{max (u + 1) (v + 1)}} {N : Type v}

instance elemG {A : Type _} [ORA A] [h : Ghost.ElemG G A] :
    Ghost.ElemG (closedWith.{u, v} G N).G A := h

instance ghostMapG {K V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H K]
    [h : Lantana.GhostMapG G K V H] : Lantana.GhostMapG (closedWith.{u, v} G N).G K V H := h

instance ghostVarG {A : Type _} [h : Lantana.GhostVarG G A] :
    Lantana.GhostVarG (closedWith.{u, v} G N).G A := h

instance monoListG {α : Type _} [h : Lantana.MonoListG G α] :
    Lantana.MonoListG (closedWith.{u, v} G N).G α := h

instance monoNatG [h : Lantana.MonoNatG G] : Lantana.MonoNatG (closedWith.{u, v} G N).G := h

instance monoZG [h : Lantana.MonoZG G] : Lantana.MonoZG (closedWith.{u, v} G N).G := h

instance genHeapPreS {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]
    [h : Lantana.genHeapPreS L V G H] : Lantana.genHeapPreS L V (closedWith.{u, v} G N).G H := h

instance ghostMapPG {K V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H K]
    [h : Lantana.GhostMapPG G K V H] : Lantana.GhostMapPG (closedWith.{u, v} G N).G K V H := h

instance lockLevelG [h : Lantana.LockLevelG G] : Lantana.LockLevelG (closedWith.{u, v} G N).G := h

instance monoListPG {α : Type _} [h : Lantana.MonoListPG G α] :
    Lantana.MonoListPG (closedWith.{u, v} G N).G α := h

instance cInvG [h : Lantana.CInvG G] : Lantana.CInvG (closedWith.{u, v} G N).G := h

instance invHeapGpreS {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]
    [h : Lantana.InvHeapGpreS L V G H] : Lantana.InvHeapGpreS L V (closedWith.{u, v} G N).G H := h

instance modelGpreS {Idx : Type} [h : Lantana.ModelGpreS Idx G] :
    Lantana.ModelGpreS Idx (closedWith.{u, v} G N).G := h

instance oSatGpreS [h : Model.OSatGpreS G] : Model.OSatGpreS (closedWith.{u, v} G N).G := h

instance oWitGpreS [h : Model.OWitGpreS G] : Model.OWitGpreS (closedWith.{u, v} G N).G := h

instance oForestGpreS [h : Model.OForestGpreS G] : Model.OForestGpreS (closedWith.{u, v} G N).G := h

instance oFairGpreS {Idx : Type} [h : Model.OFairGpreS Idx G] :
    Model.OFairGpreS Idx (closedWith.{u, v} G N).G := h

end Lantana.WorldSig.closedWith
