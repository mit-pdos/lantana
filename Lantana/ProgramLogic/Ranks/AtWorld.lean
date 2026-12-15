/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Closing
public import Lantana.ProgramLogic.TemporalClass
public import Lantana.BaseLogic.Ranks.AtWorld

/-! # The classes of the program logic at a world

The classes of the history, the registry, the temporal layer and the judgment at a world `GF`
(`TemporalGS Expr State Event GF`, `StateInterp Expr State Event GF`,
`LantanaGS Expr State Event Val GF`, …), and the coinduction hypotheses and call specifications
at a world (`lwp.Hyp Expr Val GF`, `lwp.CallSpec`), each the form at a world of the general one
(`TemporalGS_gen`, `lwp.Hyp_gen`, …), with the rules of calls and closing under `lwp.CallSpec`
(`lwp.CallSpec.lwp_call_triples`, …); the registry's cameras are found at a closed world and at
a world with labels. -/

@[expose] public section

namespace Lantana

open Iris Iris.ProgramLogic

universe u v

/-- The ghost state of the history, at a world. -/
abbrev HistGS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  HistGS_gen Expr State Event GF.G

/-- The state interpretation, at a world. -/
abbrev StateInterp (Expr State Event : Type) (GF : WorldSig.{u}) :=
  StateInterp_gen Expr State Event (IProp GF)

/-- The cameras of the registry, before allocation, at a world. -/
abbrev RegGpreS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  RegGpreS_gen Expr State Event GF.I GF.G

/-- The ghost state of the registry, at a world. -/
abbrev RegGS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  RegGS_gen Expr State Event GF.I GF.G

/-- The ghost state of the temporal layer, at a world. -/
abbrev TemporalGS (Expr State Event : Type) (GF : WorldSig.{u}) :=
  TemporalGS_gen Expr State Event GF.I GF.G

/-- The interpretation of the temporal layer, at a world. -/
abbrev TemporalInterp (Expr State Event : Type) (GF : WorldSig.{u}) {Idx : Type}
    [ModelGS Idx GF] [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF] :=
  TemporalInterp_gen Expr State Event (IProp GF)

/-- The ghost state of the judgment, at a world. -/
abbrev LantanaGS (Expr State Event Val : Type) (GF : WorldSig.{u})
    [Language Expr State Event Val] [Crash Expr State Event Val] :=
  LantanaGS_gen Expr State Event Val GF.I (IProp GF)

/-- Coinduction hypotheses, at a world. -/
abbrev lwp.Hyp (Expr Val : Type) (GF : WorldSig.{u}) := lwp.Hyp_gen Expr Val (IProp GF)

/-- Call specifications, at a world. -/
abbrev lwp.CallSpec (Expr Val : Type) (GF : WorldSig.{u}) [ToVal Expr Val] :=
  lwp.CallSpec_gen Expr Val (IProp GF)

namespace lwp.CallSpec

export lwp.CallSpec_gen (triples le_refl le_trans empty_le le_union_left le_union_right union_le
  lwp_call_le lwp_call_of_sub lwp_call_triples lwp_close lwp_close_guarded lwp_close_union
  lwp_close_frame lwp_close_triples lwp_close_triples_frame)

end lwp.CallSpec

end Lantana

namespace Lantana.WorldSig.closedWith

universe u v

variable {G : Ghost.GSig.{max u v + 1}} {N : Type v}

instance regGpreS {Expr State Event : Type}
    [h : Lantana.RegGpreS_gen Expr State Event Ordinals.Ordinal.{max u v} G] :
    Lantana.RegGpreS_gen Expr State Event (closedWith.{u, v} G N).I (closedWith.{u, v} G N).G := h

end Lantana.WorldSig.closedWith

namespace Lantana.WorldSig.withLabels

universe u

variable {G : Ghost.GSig.{u + 1}} {U : Type (u + 1) → Type (u + 1)}

instance regGpreS {Expr State Event : Type}
    [h : Lantana.RegGpreS_gen Expr State Event Ordinals.Ordinal.{u} G] :
    Lantana.RegGpreS_gen Expr State Event (withLabels G U).I (withLabels G U).G := h

end Lantana.WorldSig.withLabels
