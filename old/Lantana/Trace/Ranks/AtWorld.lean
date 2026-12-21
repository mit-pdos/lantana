/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Adequacy.Temporal
public import Lantana.Trace.CrashRegistry.Basic
public import Lantana.ProgramLogic.Ranks

/-! # The classes of the trace layer at a world

The classes of the trace layer at a world `GF` (`TemporalGpreS Idx Expr State Event GF`,
`CrashRegistryG GF Tag`, `TemporalRegister Expr State Event GF`) and the specification of a
crash group (`CrashRegistry.Spec Expr State Event GF Tag s`), each the form at a world of the
general one (`TemporalGpreS_gen`, `CrashRegistry.Spec_gen`, …); their cameras are found at a
closed world and at a world with labels. The files of `Lantana.Trace.Ranks` are stated with them.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

universe u

/-- The cameras of the model, the registry and the history, before allocation, at a world. -/
abbrev TemporalGpreS (Idx : Type) (Expr State Event : Type) (GF : WorldSig.{u}) :=
  TemporalGpreS_gen Idx Expr State Event GF.I GF.G

/-- The cameras of a crash registry with tags `Tag`, at a world. -/
abbrev CrashRegistryG (GF : WorldSig.{u}) (Tag : Type) := CrashRegistryG_gen GF.G Tag

/-- The registry of temporal formulas is kept by the interpretation, at a world. -/
abbrev TemporalRegister (Expr State Event : Type) (GF : WorldSig.{u}) {Val Idx : Type}
    [Language Expr State Event Val] [Crash Expr State Event Val]
    [DecGS (IProp GF) GF.Labels] [ModelGS Idx GF]
    [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
    [Fairness.Assumptions Idx Expr State] [TemporalInterp Expr State Event GF] : Prop :=
  TemporalRegister_gen Expr State Event (IProp GF)

/-- What a crash group fixes, at a world. -/
abbrev CrashRegistry.Spec (Expr State Event : Type) {Val : Type} (GF : WorldSig.{u})
    [Language Expr State Event Val] [Crash Expr State Event Val] {Idx : Type}
    [DecGS (IProp GF) GF.Labels] [ModelGS Idx GF]
    [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
    [Fairness.Assumptions Idx Expr State] (Tag : Type) (s : GF.I) :=
  CrashRegistry.Spec_gen Expr State Event (IProp GF) Tag s

end Lantana

namespace Lantana.WorldSig.withLabels

universe u

variable {G : Ghost.GSig.{u + 1}} {U : Type (u + 1) → Type (u + 1)} [NoStepIndex.NativeLabel U]

instance temporalGpreS {Idx Expr State Event : Type}
    [h : Lantana.TemporalGpreS_gen Idx Expr State Event Ordinals.Ordinal.{u} G] :
    TemporalGpreS_gen Idx Expr State Event (withLabels G U).I (withLabels G U).G := h

instance crashRegistryG {Tag : Type} [h : Lantana.CrashRegistryG_gen G Tag] :
    Lantana.CrashRegistryG_gen (withLabels G U).G Tag := h

end Lantana.WorldSig.withLabels
