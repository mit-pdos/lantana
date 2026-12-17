/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace
public import Lantana.Trace.Cameras
public import Lantana.BaseLogic.Ranks.ClosedWorld

/-! # A language whose steps emit events: the language, its world, its state interpretation

One thread, the counter `count`, over a natural-number state `n`: a step moves the state to
`n + 1` and emits the event `n`, except every third step (from `n % 3 = 2`), which emits none
(`stepEvents`). No value, no crash, no declared fairness assumption. The events emitted from
the state `0` up to the state `n` are `eventsUpTo n`. The closed world `EventsGF` and the state
interpretation `countInterp`, which says that the events so far are those the state determines.
See `docs/adequacy.md`, §2.1.
-/

@[expose] public noncomputable section

namespace Lantana.Events

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)

/-! ## The language -/

/-- The expressions: the counter. -/
inductive Exp where
  | count
  deriving DecidableEq

/-- The state: the value of the counter. -/
abbrev St := Nat

/-- The events of the step from the state `n`: `[n]`, or none when `n % 3 = 2`. -/
def stepEvents (n : Nat) : List Nat := if n % 3 = 2 then [] else [n]

/-- The events of the steps from the states `0` to `n - 1`, in order: the numbers below `n` that
are not `2` modulo `3`. -/
def eventsUpTo (n : Nat) : List Nat := (List.range n).filter fun k => k % 3 ≠ 2

@[simp] theorem eventsUpTo_zero : eventsUpTo 0 = [] := rfl

/-- One more step emits the events of the step from `n`. -/
theorem eventsUpTo_succ (n : Nat) : eventsUpTo (n + 1) = eventsUpTo n ++ stepEvents n := by
  unfold eventsUpTo stepEvents
  rw [List.range_succ, List.filter_append]
  by_cases h : n % 3 = 2 <;> simp [h]

/-- The steps of a thread, with the events they emit. -/
inductive Step : Exp → St → List Nat → Exp → St → Prop where
  /-- The counter counts. -/
  | count (n : Nat) : Step .count n (stepEvents n) .count (n + 1)

instance instLanguage : Language Exp St Nat Empty where
  primStep | (e, σ), es, (e', σ', efs) => Step e σ es e' σ' ∧ efs = []
  toVal _ := none
  ofVal := nofun
  coe_of_toVal_eq_some h := nomatch h
  toVal_coe := nofun
  val_stuck _ := rfl

/-- The trivial evaluation contexts. -/
instance instEvContext : EvContext Exp Unit where
  empty := ()
  comp _ _ := ()
  fill _ e := e
  fill_empty _ := rfl
  fill_comp _ _ _ := rfl
  fill_inj h := h

/-- No thread is ever crashed. -/
instance instCrash : Crash Exp St Nat Empty where
  crashed _ _ := False
  crashed_not_val := False.elim

/-- The language declares no fairness assumption. -/
instance : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

/-- A step of the language. -/
theorem primStep_iff {e e' : Exp} {σ σ' : St} {es : List Nat} {efs : List Exp} :
    PrimStep.primStep (e, σ) es (e', σ', efs) ↔ Step e σ es e' σ' ∧ efs = [] :=
  .rfl

/-- The counter always steps. -/
theorem reducible_count (n : St) : PrimStep.Reducible (Exp.count, n) :=
  ⟨stepEvents n, .count, n + 1, [], .count n, rfl⟩

/-! ## The closed world -/

/-- The world: the closed world of the cameras of the temporal layer (`temporalG`) alone. -/
abbrev EventsGF : WorldSig.{1} :=
  WorldSig.closed (temporalG Empty Exp St Nat fun _ => ⟨ULift.{2} Unit⟩)

/-! ## The state interpretation -/

section
variable {GF : WorldSig}

/-- The state interpretation: the events so far are those of the steps from the state `0` to
the state `n`. -/
def countInterp (n : St) (es : List Nat) (_tp : ThreadPool Exp) : IProp GF :=
  iprop(⌜es = eventsUpTo n⌝)

instance instStateInterp : StateInterp Exp St Nat GF := ⟨countInterp⟩

/-- The program logic of the language: forked threads have the postcondition `True`. -/
instance instLantanaGS [TemporalGS Exp St Nat GF] : LantanaGS Exp St Nat Empty GF where
  toTemporalGS := inferInstance
  toStateInterp := instStateInterp
  forkPost _ _ := iprop(True)

theorem stateInterp_eq (n : St) (es : List Nat) (tp : ThreadPool Exp) :
    (stateInterp n es tp : IProp GF) = iprop(⌜es = eventsUpTo n⌝) :=
  rfl

end

end Lantana.Events
