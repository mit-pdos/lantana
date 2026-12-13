/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Call
public import Lantana.ProgramLogic.TemporalClass
public import Lantana.BaseLogic.Ranks.AtWorld

/-! # The classes of the program logic at a world

The classes of the history, the registry, the temporal layer and the judgment at a world `GF`
(`TemporalGS Expr State Event GF`, `StateInterp Expr State Event GF`,
`LantanaGS Expr State Event Val GF`, …), and the coinduction hypotheses, interfaces and call
specifications at a world (`lwp.Hyp Expr Val GF`, `lwp.Iface`, `lwp.CallSpec`), each exported
beside the common one; the registry's cameras are found at a closed world. -/

@[expose] public section

namespace Lantana.World

open Iris Iris.ProgramLogic

universe u v

/-- The ghost state of the history, at a world. -/
abbrev HistGS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  Lantana.HistGS Expr State Event GF.G

/-- The state interpretation, at a world. -/
abbrev StateInterp (Expr State Event : Type) (GF : WorldSig.{u}) :=
  Lantana.StateInterp Expr State Event (IProp GF)

/-- The cameras of the registry, before allocation, at a world. -/
abbrev RegGpreS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  Lantana.RegGpreS Expr State Event GF.I GF.G

/-- The ghost state of the registry, at a world. -/
abbrev RegGS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  Lantana.RegGS Expr State Event GF.I GF.G

/-- The ghost state of the temporal layer, at a world. -/
abbrev TemporalGS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  Lantana.TemporalGS Expr State Event GF.I GF.G

/-- The interpretation of the temporal layer, at a world. -/
abbrev TemporalInterp (Expr State Event : Type) (GF : WorldSig.{u}) {Idx : Type}
    [ModelGS Idx GF] [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF] :=
  Lantana.TemporalInterp Expr State Event (IProp GF)

/-- The ghost state of the judgment, at a world. -/
abbrev LantanaGS (Expr State Event Val : Type) (GF : WorldSig.{u})
    [Language Expr State Event Val] [Crash Expr State Event Val] :=
  Lantana.LantanaGS Expr State Event Val GF.I (IProp GF)

/-- Coinduction hypotheses, at a world. -/
abbrev lwp.Hyp (Expr Val : Type) (GF : WorldSig.{u}) := Lantana.lwp.Hyp Expr Val (IProp GF)

/-- Interfaces, at a world. -/
abbrev lwp.Iface (Expr Val : Type) (GF : WorldSig.{u}) := Lantana.lwp.Iface Expr Val (IProp GF)

/-- Call specifications, at a world. -/
abbrev lwp.CallSpec (Expr Val : Type) (GF : WorldSig.{u}) [ToVal Expr Val] :=
  Lantana.lwp.CallSpec.{v} Expr Val (IProp GF)

end Lantana.World

namespace Lantana

export Lantana.World (HistGS StateInterp RegGpreS RegGS TemporalGS TemporalInterp LantanaGS)

end Lantana

namespace Lantana.lwp

export Lantana.World.lwp (Hyp Iface CallSpec)

end Lantana.lwp

namespace Lantana.WorldSig.closedWith

universe u v

variable {G : Ghost.GSig.{max (u + 1) (v + 1)}} {N : Type v}

instance regGpreS {Expr State Event : Type}
    [h : Lantana.RegGpreS Expr State Event Ordinals.Ordinal.{max u v} G] :
    Lantana.RegGpreS Expr State Event (closedWith.{u, v} G N).I (closedWith.{u, v} G N).G := h

end Lantana.WorldSig.closedWith
