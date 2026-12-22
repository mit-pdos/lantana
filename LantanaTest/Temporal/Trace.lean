/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Configuration

/-! # Tests of trace properties

Existentials elaborate over small types and over larger universes.
See `Lantana/Temporal/Trace.lean`. -/

namespace LantanaTest.Temporal.Trace

open Lantana
open scoped Lantana.TrProp

variable {Expr State Event : Type}

/-- Existentials over small types elaborate directly. -/
example (T : Nat → TrProp (EventCfg Expr State Event)) : TrProp (EventCfg Expr State Event) :=
  ∃ₜ n, T n

/-- Over a larger universe (`Fuel : Type 2`) as well. -/
example (T : Fuel → TrProp (EventCfg Expr State Event)) : TrProp (EventCfg Expr State Event) :=
  ∃ₜ a, T a

end LantanaTest.Temporal.Trace
