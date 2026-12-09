/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the attempt–grant theory of fairness (`Lantana.Temporal.Fairness`): the main
theorems depend only on the standard axioms, the convex case on `propext` alone; the recipes and
fair scheduling as assumptions. -/

namespace LantanaTest.Fairness

/--
info: 'Lantana.Fairness.AttemptGrant.fair_iff_counter' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Fairness.AttemptGrant.fair_iff_counter

/--
info: 'Lantana.Fairness.FairnessAssumption.counter_of_holds' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Fairness.FairnessAssumption.counter_of_holds

/--
info: 'Lantana.Fairness.Action.strongFair_iff_counter' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Fairness.Action.strongFair_iff_counter

/--
info: 'Lantana.Fairness.Action.weak_holds_iff' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Fairness.Action.weak_holds_iff

/--
info: 'Lantana.Fairness.Action.strongFair_iff_weakFair_of_convex' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Fairness.Action.strongFair_iff_weakFair_of_convex

/--
info: 'Lantana.Fairness.Action.strongFair_iff_own_holds' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Fairness.Action.strongFair_iff_own_holds

/--
info: 'Lantana.Fairness.exists_fair_schedule' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Fairness.exists_fair_schedule

/--
info: 'Lantana.Fairness.Sched.exists_counter_of_fair_schedule' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Fairness.Sched.exists_counter_of_fair_schedule

/--
info: 'Lantana.exists_fair_schedule_schedCounters' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.exists_fair_schedule_schedCounters

/-- info: 'Lantana.Cfg.sched_strongFair_iff_weakFair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lantana.Cfg.sched_strongFair_iff_weakFair

open Lantana
open Iris.ProgramLogic (Language)
open scoped Lantana.TrProp

/-- Fair scheduling is the strong fairness of every thread's scheduling action; it names no
scheduled thread. -/
example {C : Type} [ThreadSystem C] (τ : Trace C) :
    fairScheduling τ ↔ ∀ i, Fairness.Sched.strongFair i τ :=
  Iff.rfl

/-- Fair scheduling of a thread is a fairness assumption, the strong recipe of its scheduling
action. -/
example {C : Type} [ThreadSystem C] (τ : Trace C) (i : ThreadId) :
    (Fairness.Sched.assumption i).holds τ ↔ Fairness.Sched.strongFair i τ :=
  Fairness.Sched.assumption_holds_iff

/-- The thread's own view of an action is an assumption, read by dot notation. -/
example {C : Type} [ThreadSystem C] (a : Fairness.Action C) (i : ThreadId) (τ : Trace C)
    (hown : a.OwnGrant i) (hsf : a.strongFair τ) : (a.own i).holds τ :=
  Fairness.Action.own_holds_of_strongFair hown τ hsf

/-! On Lantana's runs, fair scheduling of a thread is weak fairness along a behavior where the
thread, once crashed, stays crashed: along every behavior in a language that never crashes, such
as HeapLang. -/

section ThreadSystem

variable {Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val]

example (τ : Trace (EventCfg Expr State Event)) (h : isBehavior τ) (i : ThreadId)
    (hcr : (□ₜ TrProp.step fun c c' : EventCfg Expr State Event =>
      Cfg.StaysCrashed i c.cfg c'.cfg) τ) :
    Fairness.Sched.strongFair i τ ↔ Fairness.Action.weakFair (Fairness.Sched.action i) τ :=
  Cfg.sched_strongFair_iff_weakFair h i hcr

example (hnc : ∀ (e : Expr) (σ : State), ¬ Crash.crashed e σ)
    (τ : Trace (EventCfg Expr State Event)) (h : isBehavior τ) (i : ThreadId) :
    Fairness.Sched.strongFair i τ ↔ Fairness.Action.weakFair (Fairness.Sched.action i) τ :=
  Cfg.sched_strongFair_iff_weakFair h i fun _ _ => Cfg.staysCrashed_of_never hnc i _ _

end ThreadSystem

example (τ : Trace (EventCfg HeapLang.Exp HeapLang.State Empty)) (h : isBehavior τ)
    (i : ThreadId) :
    Fairness.Sched.strongFair i τ ↔ Fairness.Action.weakFair (Fairness.Sched.action i) τ :=
  Cfg.sched_strongFair_iff_weakFair h i fun _ _ => HeapLang.staysCrashed i _ _

end LantanaTest.Fairness
