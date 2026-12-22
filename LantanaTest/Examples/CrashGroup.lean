/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashGroup

/-! # Tests of the group of workers crashed together

At the closed world the parts of the standard core, the list of the facts and the four cells of
the registry are found by instance search; a crashed worker is not stuck; the end-to-end theorem
holds with the standard axioms only. See `Lantana/Examples/CrashGroup/`. -/

@[expose] public noncomputable section

namespace LantanaTest.Examples.CrashGroup

open Iris Iris.Std NoStepIndex NoStepIndex.Formula Lantana Lantana.Model Lantana.CrashGroup
open Lantana.CrashRegistry
open Iris.ProgramLogic (PrimStep)

example : Handles level := inferInstance

example : Connectives level Standard.El := inferInstance

example : theory.PreservesFits := inferInstance

example : FactsIn (Standard.BaseOf Core Res) := inferInstance

example : Component (GenMap (GhostVarR (List Member))) (Standard.BaseOf Core Res) := inferInstance

example : GhostMapIn Parent OblIds ParentMap (Standard.BaseOf Core Res) := inferInstance

example : GhostMapIn OblId (Tag × Parent) OblMap (Standard.BaseOf Core Res) := inferInstance

example : Component (GenMap (MonoList (DiscreteO (OblId × Tag)))) (Standard.BaseOf Core Res) :=
  inferInstance

/-- A crashed worker steps (to itself), so it is not stuck. -/
example (n : Nat) : PrimStep.Reducible (Exp.work n, false) :=
  ⟨[], .work n, false, [], .idle n, rfl⟩

/--
info: 'Lantana.CrashGroup.adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

end LantanaTest.Examples.CrashGroup
