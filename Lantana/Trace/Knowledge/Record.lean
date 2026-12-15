/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Guarantee
public import NoStepIndex.Model.Knowledge.Strata

/-! # The records as stratified knowledge

The records of a fact after a step (`record`), defined by well-founded recursion on the level, are
the stratified knowledge of their body with a constant validity (`record_eq_knownStrat`): the body
at a level reads only the records below it, so the recursion has one solution
(`Lattice.eq_knownStrat_of_const`). -/

@[expose] public noncomputable section

namespace Lantana

open NoStepIndex
open Iris.ProgramLogic (Language)

variable {Expr State Event Val : Type} {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig}
  {Nm K : Type _} [LogicG PROP GS Nm K]
variable {Idx : Type} [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS]
  [Language Expr State Event Val] [Crash Expr State Event Val]
  [StateInterp_gen Expr State Event PROP]
  [Fairness.Assumptions Idx Expr State]

/-- The records at a level are the stratified knowledge of `recordBody`, every candidate valid. -/
theorem record_eq_knownStrat (s : Lv) :
    record (Expr := Expr) (State := State) (Event := Event) (PROP := PROP) s =
      Lattice.knownStrat (C := fun _ => TrProp (EventCfg Expr State Event) → Nat → PROP)
        Level.lt_wf (fun _ _ _ => True) (fun r below _ => recordBody r below) s :=
  Lattice.eq_knownStrat_of_const record_eq s

end Lantana
