/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace

/-! # A language whose steps emit events: the language, its world, its state interpretation

One thread, the counter `count`, over a natural-number state `n`: a step moves the state to
`n + 1` and emits the event `n`, except every third step (from `n % 3 = 2`), which emits none
(`stepEvents`). No value, no crash, no declared fairness assumption. The events emitted from
the state `0` up to the state `n` are `eventsUpTo n`. The closed world `EventsGF` and the state
interpretation `countInterp`, which says that the events so far are those the state determines.
See `docs/adequacy.md`, §2.1.
-/

@[expose] public noncomputable section

namespace LantanaTest.Events

open Iris Iris.BI Iris.ProofMode Iris.Std
open Ordinals Ordinal Lantana Lantana.Model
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

/-- The functor of saved trace predicates of the language. -/
abbrev TrPredF : COFE.OFunctorPre :=
  DiscreteFunOF fun _ : Trace (EventCfg Exp St Nat) => LaterOF IdOF

/-- The world: the temporal layer only. -/
def EventsGF : BundledGFunctors.{0} := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨ULiftOF (constOF CoPsetDisjL)⟩
  | 2 => ⟨ULiftOF (constOF (DisjointLeibnizSet PosSet))⟩
  | 3 => ⟨ULiftOF.{4} (CreditF Ordinal.{1})⟩
  | 4 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO Bool)) OblMap))⟩
  | 5 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO OblNames)) OblMap))⟩
  | 6 => ⟨ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel)))⟩
  | 7 => ⟨ULiftOF.{4} (constOFP (Bank Fuel))⟩
  | 8 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO GName)) OblMap))⟩
  | 9 => ⟨ULiftOF.{4} (constOFP (BCred Fuel))⟩
  | 10 => ⟨ULiftOF (constOF (HeapView Parent (Agree (DiscreteO OblIds)) ParentMap))⟩
  | 11 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO ThreadStatus)) ThreadMap))⟩
  | 12 => ⟨ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent)))⟩
  | 13 => ⟨ULiftOF (constOF (MonoList (DiscreteO (Nat × RegEntry))))⟩
  | 14 => ⟨DFracAgree.DFracAgreeRF TrPredF⟩
  | 15 => ⟨ULiftOF (constOF (MonoList (DiscreteO (HistEntry Exp St Nat))))⟩
  | 16 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO OblIds)) ThreadMap))⟩
  | 17 => ⟨ULiftOF (constOF (HeapView FairWitId (Agree (DiscreteO (Empty × Nat)))
      FairWitMap))⟩
  | 18 => ⟨ULiftOF (constOF (Empty → MonoNat))⟩
  | _ => ⟨constOFU Unit⟩

instance : WsatGpreS EventsGF where
  inv := ElemG.ofEq 0 (by unfold EventsGF; rfl)
  enabled := ElemG.ofEqLift 1 (by unfold EventsGF; rfl)
  disabled := ElemG.ofEqLift 2 (by unfold EventsGF; rfl)

instance : TlcGpreS EventsGF where
  elem := (ElemG.ofEq 3 (by unfold EventsGF; rfl)).ofLift

instance : InvGpreS EventsGF where
  toWsatGpreS := inferInstance
  toTlcGpreS := inferInstance

instance : OSatGpreS EventsGF where
  stateG := ⟨ElemG.ofEqLift 4 (by unfold EventsGF; rfl)⟩
  namesG := ⟨ElemG.ofEqLift 5 (by unfold EventsGF; rfl)⟩
  boundG := (ElemG.ofEq 6 (by unfold EventsGF; rfl) :
    ElemG EventsGF (ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel))))).ofLift
  bankG := (ElemG.ofEq 7 (by unfold EventsGF; rfl) :
    ElemG EventsGF (ULiftOF.{4} (constOFP (Bank Fuel)))).ofLift

instance : OWitGpreS EventsGF where
  namesG := ⟨ElemG.ofEqLift 8 (by unfold EventsGF; rfl)⟩
  credG := (ElemG.ofEq 9 (by unfold EventsGF; rfl) :
    ElemG EventsGF (ULiftOF.{4} (constOFP (BCred Fuel)))).ofLift

instance : OForestGpreS EventsGF where
  kidsG := ⟨ElemG.ofEqLift 10 (by unfold EventsGF; rfl)⟩
  statusG := ⟨ElemG.ofEqLift 11 (by unfold EventsGF; rfl)⟩
  billG := ⟨ElemG.ofEqLift 16 (by unfold EventsGF; rfl)⟩

instance : MHistGpreS EventsGF where
  elem := (ElemG.ofEq 12 (by unfold EventsGF; rfl) :
    ElemG EventsGF (ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent))))).ofLift

instance : OFairGpreS Empty EventsGF where
  witG := inferInstance
  recordG := ⟨ElemG.ofEqLift 17 (by unfold EventsGF; rfl)⟩
  countsG := ElemG.ofEqLift 18 (by unfold EventsGF; rfl)

instance : ModelGpreS Empty EventsGF where

instance : RegGpreS Exp St Nat EventsGF where
  listG := ⟨ElemG.ofEqLift 13 (by unfold EventsGF; rfl)⟩
  predG := { elemG := ElemG.ofEq 14 (by unfold EventsGF; rfl) }

instance : MonoListG EventsGF (HistEntry Exp St Nat) :=
  ⟨ElemG.ofEqLift 15 (by unfold EventsGF; rfl)⟩

instance : TemporalGpreS Empty Exp St Nat EventsGF where

/-! ## The state interpretation -/

section
variable {GF : BundledGFunctors}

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
    stateInterp (GF := GF) n es tp = iprop(⌜es = eventsUpTo n⌝) :=
  rfl

end

/-! ## Checks -/

example : TemporalGpreS Empty Exp St Nat EventsGF := inferInstance

example : stepEvents 2 = [] := rfl

example : eventsUpTo 7 = [0, 1, 3, 4, 6] := by decide

end LantanaTest.Events
