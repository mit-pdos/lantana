/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace
public import Lantana.BaseLogic.ClosedWorld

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

section World
open NoStepIndex

/-- The ghost map from `K` to `V` over the finite maps `H`, as a camera. -/
abbrev MapR (K V : Type) (H : Type → Type) [Std.LawfulFiniteMap H K] :=
  HeapView K (Agree (DiscreteO V)) H

/-- The cameras of the world: the temporal layer only. The cameras in `Type` and `Type 1` are
lifted to `Type 2`, the universe of fuel. -/
def eventsG : GSig.{2} := fun
  | 0 => ⟨ULift.{2} (MapR OblId Bool OblMap)⟩
  | 1 => ⟨ULift.{2} (MapR OblId OblNames OblMap)⟩
  | 2 => ⟨Agree (DiscreteO Fuel)⟩
  | 3 => ⟨Bank Fuel⟩
  | 4 => ⟨ULift.{2} (MapR OblId GName OblMap)⟩
  | 5 => ⟨BCred Fuel⟩
  | 6 => ⟨ULift.{2} (MapR Parent OblIds ParentMap)⟩
  | 7 => ⟨ULift.{2} (MapR ThreadId ThreadStatus ThreadMap)⟩
  | 8 => ⟨ULift.{2} (MapR ThreadId OblIds ThreadMap)⟩
  | 9 => ⟨MonoList (DiscreteO MEvent)⟩
  | 10 => ⟨ULift.{2} (MapR FairWitId (Empty × Nat) FairWitMap)⟩
  | 11 => ⟨ULift.{2} (Empty → MonoNat)⟩
  | 12 => ⟨MonoList (DiscreteO (Nat × RegEntry Ordinals.Ordinal.{1} (EventCfg Exp St Nat)))⟩
  | 13 => ⟨ULift.{2} (MonoList (DiscreteO (HistEntry Exp St Nat)))⟩
  | _ => ⟨ULift.{2} Unit⟩

/-- The world: the closed world of `eventsG`. -/
abbrev EventsGF : WorldSig.{2} := WorldSig.closed eventsG

instance : GhostMapG EventsGF.G OblId Bool OblMap := ⟨ElemG.ofEqLift 0 rfl⟩
instance : GhostMapG EventsGF.G OblId OblNames OblMap := ⟨ElemG.ofEqLift 1 rfl⟩
instance : ElemG EventsGF (Agree (DiscreteO Fuel)) := ElemG.ofEq 2 rfl
instance : ElemG EventsGF (Bank Fuel) := ElemG.ofEq 3 rfl
instance : GhostMapG EventsGF.G OblId GName OblMap := ⟨ElemG.ofEqLift 4 rfl⟩
instance : ElemG EventsGF (BCred Fuel) := ElemG.ofEq 5 rfl
instance : GhostMapG EventsGF.G Parent OblIds ParentMap := ⟨ElemG.ofEqLift 6 rfl⟩
instance : GhostMapG EventsGF.G ThreadId ThreadStatus ThreadMap := ⟨ElemG.ofEqLift 7 rfl⟩
instance : GhostMapG EventsGF.G ThreadId OblIds ThreadMap := ⟨ElemG.ofEqLift 8 rfl⟩
instance : MonoListPG EventsGF MEvent := ⟨ElemG.ofEq 9 rfl⟩
instance : GhostMapG EventsGF.G FairWitId (Empty × Nat) FairWitMap := ⟨ElemG.ofEqLift 10 rfl⟩
instance : ElemG EventsGF (Empty → MonoNat) := ElemG.ofEqLift 11 rfl
instance : MonoListG EventsGF.G (Nat × RegEntry EventsGF.I (EventCfg Exp St Nat)) :=
  ⟨ElemG.ofEq 12 rfl⟩
instance : MonoListG EventsGF.G (HistEntry Exp St Nat) := ⟨ElemG.ofEqLift 13 rfl⟩

instance : OSatGpreS EventsGF where
  boundG := inferInstance
  bankG := inferInstance

instance : OWitGpreS EventsGF where
  credG := inferInstance

instance : OForestGpreS EventsGF := {}

instance : OFairGpreS Empty EventsGF where
  witG := inferInstance
  recordG := inferInstance
  countsG := inferInstance

instance : ModelGpreS Empty EventsGF := {}

instance : RegGpreS Exp St Nat EventsGF := {}

instance : TemporalGpreS Empty Exp St Nat EventsGF := {}

end World

/-! ## The state interpretation -/

section
variable {GF : WorldSig}

/-- The state interpretation: the events so far are those of the steps from the state `0` to
the state `n`. -/
def countInterp (n : St) (es : List Nat) (_tp : ThreadPool Exp) : IProp GF :=
  iprop(⌜es = eventsUpTo n⌝)

instance instStateInterp : StateInterp Exp St Nat GF := ⟨countInterp⟩

/-- The state interpretation has rank zero. -/
instance instStateInterpRank : StateInterpRank Exp St Nat GF :=
  ⟨fun _ _ _ => by unfold stateInterp instStateInterp countInterp; infer_instance⟩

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
