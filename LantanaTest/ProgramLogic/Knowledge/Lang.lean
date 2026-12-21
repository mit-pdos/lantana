/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.PureSteps
public import Lantana.ProgramLogic.WeakestPre.Fits

/-! # The language and the base of the tests of claims

A loop: `loop` steps to itself by a pure step, and `ret` is the value; the state is trivial, no
step forks or emits an event, no thread is ever crashed, and the language declares no fairness
assumption, as in the language of workers of `LantanaTest/ProgramLogic/WeakestPre/Lang.lean`. Its
evaluation contexts are trivial, and its base is closed as there. The state interpretation is
`True`, so that a thread holds its bill itself and pays its steps from it; a pure step has the
trivial token. A thread with the empty bill pays every step: the fuel of the empty bill is free,
so the loop runs forever. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Knowledge.Lang

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.Language (PurePrimStep PureExec)

/-! ## The language -/

/-- The expressions: the loop, the value. -/
inductive Exp where
  | loop
  | ret
  deriving DecidableEq

/-- The state: nothing. -/
abbrev St := Unit

/-- The steps of a thread, with their events and forked threads. -/
inductive Step : Exp → St → List Unit → Exp → St → List Exp → Prop where
  /-- The loop steps to itself. -/
  | loop : Step .loop () [] .loop () []

/-- The value of an expression: `ret` is the only one. -/
def Exp.toVal : Exp → Option Unit
  | .ret => some ()
  | _ => none

/-- The language of a loop. -/
instance instLanguage : Language Exp St Unit Unit where
  primStep | (e, σ), es, (e', σ', efs) => Step e σ es e' σ' efs
  toVal := Exp.toVal
  ofVal _ := .ret
  coe_of_toVal_eq_some {e _} h := by cases e <;> first | rfl | cases h
  toVal_coe _ := rfl
  val_stuck h := by cases h; rfl

/-- The trivial evaluation contexts. -/
instance instEvContext : EvContext Exp Unit where
  empty := ()
  comp _ _ := ()
  fill _ e := e
  fill_empty _ := rfl
  fill_comp _ _ _ := rfl
  fill_inj h := h

/-- No thread is ever crashed. -/
instance instCrash : Crash Exp St Unit Unit where
  crashed _ _ := False
  crashed_not_val h := h.elim

/-- The language declares no fairness assumption. -/
instance instAssumptions : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

/-- The step of the loop is pure. -/
theorem purePrimStep_loop : PurePrimStep (State := St) Exp.loop Exp.loop where
  safe _ := ⟨.loop, (), [], .loop⟩
  deterministic h := by cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- One pure step of the loop, for `glwp_pure_step`. -/
instance pureExec_loop : PureExec (State := St) True 1 Exp.loop Exp.loop :=
  ⟨fun _ => Relation.Iterate.once purePrimStep_loop⟩

/-- No step of the loop changes which threads are crashed. -/
theorem keepsCrashed (i : ThreadId) (e : Exp) : KeepsCrashed (Ectx := Unit) i e :=
  KeepsCrashed.of_never (fun _ _ h => h) i e

/-- No step grants an attempt: the language declares no fairness assumption. -/
theorem neverGranted (i : ThreadId) (e : Exp) : NeverGranted (Ectx := Unit) (Idx := Empty) i e :=
  NeverGranted.of_empty i e

/-! ## The base -/

/-- The base of the tests: the cells of the model, with no fairness assumption, and those of the
trace layer of the language. -/
def Base : Type 2 := ModelR Empty × TraceR Exp St Unit

/-- Found in one step. -/
instance Base.instUCMRA : UCMRA Base := by unfold Base; infer_instance

/-- The cells of the model in the base. -/
instance Base.modelIn : ModelIn Empty Base := by unfold Base; infer_instance

/-- The cells of the trace layer in the base. -/
instance Base.traceIn : TraceIn Exp St Unit Base := by unfold Base; infer_instance

/-! ## The program parameters -/

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The parameters of a program of loops: the state interpretation and the postcondition of
forked threads are `True`. -/
instance instLProgramG : LProgramG Base GF Exp St Unit Unit where
  stateInterp _ _ _ := iprop(True)
  forkPost _ _ := iprop(True)

/-- The program parameters have the rank zero. -/
instance programRank : LProgramRank Base GF Exp St Unit Unit Rank.zero where
  fits_stateInterp _ _ _ := fits_true _
  fits_forkPost _ _ := fits_true _

/-- The token of a pure step: nothing. -/
abbrev token : ThreadId → Exp → iProp Base GF := fun _ _ => iprop(True)

/-- A pure step keeps the trivial token and the trivial state interpretation. -/
instance pureExecSI (i : ThreadId) : PureExecSI (Ectx := Unit) (token (GF := GF)) i where
  pureExecSI _ _ _ := BIUpdate.intro

end LantanaTest.ProgramLogic.Knowledge.Lang
