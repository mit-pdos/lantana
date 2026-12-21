/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.Program
public import Lantana.ProgramLogic.Fairness

/-! # A language whose steps emit events: the language and its state interpretation

One thread, the counter `count`, over a natural-number state `n`: a step moves the state to
`n + 1` and emits the event `n`, except every third step (from `n % 3 = 2`), which emits none
(`stepEvents`). No value, no crash, no declared fairness assumption. The events emitted from
the state `0` up to the state `n` are `eventsUpTo n`. The state interpretation, at any base, says
that the events so far are those the state determines; it fits at the rank zero.
See `docs/adequacy.md`, §2.1.

## Main statements
`Exp`, `Step`, `stepEvents`, `eventsUpTo`, `eventsUpTo_succ`, `instLProgramG`,
`instLProgramRank` -/

@[expose] public noncomputable section

namespace Lantana.Events

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language PrimStep EvContext)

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

theorem eventsUpTo_succ (n : Nat) : eventsUpTo (n + 1) = eventsUpTo n ++ stepEvents n := by
  unfold eventsUpTo stepEvents
  rw [List.range_succ, List.filter_append]
  by_cases h : n % 3 = 2 <;> simp [h]

/-- The steps of a thread, with the events they emit. -/
inductive Step : Exp → St → List Nat → Exp → St → Prop where
  /-- The counter counts. -/
  | count (n : Nat) : Step .count n (stepEvents n) .count (n + 1)

/-- The language of the counter: no value, no fork. -/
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
instance instAssumptions : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

theorem primStep_iff {e e' : Exp} {σ σ' : St} {es : List Nat} {efs : List Exp} :
    PrimStep.primStep (e, σ) es (e', σ', efs) ↔ Step e σ es e' σ' ∧ efs = [] :=
  .rfl

theorem reducible_count (n : St) : PrimStep.Reducible (Exp.count, n) :=
  ⟨stepEvents n, .count, n + 1, [], .count n, rfl⟩

/-! ## The state interpretation -/

section StateInterp
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The parameters of a program of the counter: the events so far are those of the steps from
the state `0` to the state `n`, and forked threads have the postcondition `True`. -/
instance instLProgramG : LProgramG B GF Exp St Nat Empty where
  stateInterp n es _ := iprop(⌜es = eventsUpTo n⌝)
  forkPost _ _ := iprop(True)

theorem stateInterp_eq (n : St) (es : List Nat) (tp : ThreadPool Exp) :
    (stateInterp n es tp : iProp B GF) = iprop(⌜es = eventsUpTo n⌝) :=
  rfl

/-- The program parameters are pure: they fit at the rank zero. -/
instance instLProgramRank : LProgramRank B GF Exp St Nat Empty Rank.zero where
  fits_stateInterp _ _ _ := fits_pure _ _
  fits_forkPost _ _ := fits_true _

end StateInterp

end Lantana.Events
