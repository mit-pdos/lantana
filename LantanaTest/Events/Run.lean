/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Events.Lang

/-! # A language whose steps emit events: runs

Runs of the counter in the thread system of runs: `run es₀`, whose position `k + 1` records the
events of the step from the state `k`, is a behavior and is fairly scheduled, whatever its
position `0` records (`isBehavior_run`, `fairScheduling_run`); a run whose position `1` records
the wrong event is not a behavior (`not_isBehavior_wrongRun`).
See `docs/adequacy.md`, §2.1.
-/

@[expose] public section

namespace LantanaTest.Events

open Lantana
open scoped Lantana.TrProp

/-- A step of a thread emits the events of the step from the state. -/
theorem eq_stepEvents_of_threadStep {i : ThreadId} {ρ ρ' : Cfg Exp St} {es : List Nat}
    (h : ThreadStep i ρ es ρ') : es = stepEvents ρ.2 := by
  cases h with
  | step _ hstep =>
    obtain ⟨hst, -⟩ := primStep_iff.mp hstep
    cases hst
    rfl

/-- The step of the counter from the state `n` is a trace step of thread `0`. -/
theorem traceStep_count (n : St) :
    TraceStep 0 ([Exp.count], n) (stepEvents n) ([Exp.count], n + 1) :=
  .inl (.step (e₁ := Exp.count) (e₂ := Exp.count) (efs := []) rfl
    (primStep_iff.mpr ⟨.count n, rfl⟩))

/-- The run of the counter from the state `0`: position `k + 1` has the state `k + 1` and the
events of the step from `k`; position `0` records the events `es₀`. -/
def run (es₀ : List Nat) : Nat → EventCfg Exp St Nat
  | 0 => (([.count], 0), es₀)
  | k + 1 => (([.count], k + 1), stepEvents k)

theorem run_cfg (es₀ : List Nat) (k : Nat) : (run es₀ k).cfg = ([.count], k) := by
  cases k <;> rfl

/-- The step of the run from position `k` is the step of the counter. -/
theorem step_run (es₀ : List Nat) (k : Nat) :
    ThreadSystem.step 0 (run es₀ k) (run es₀ (k + 1)) := by
  rw [EventCfg.step_def, run_cfg, run_cfg]
  exact traceStep_count k

/-- The counter is the only active thread of the run. -/
theorem active_run_iff {es₀ : List Nat} {k : Nat} {i : ThreadId} :
    ThreadSystem.active i (run es₀ k) ↔ i = 0 := by
  rw [EventCfg.active_def, run_cfg]
  constructor
  · rintro ⟨e, he, -, -⟩
    cases i with
    | zero => rfl
    | succ i => simp at he
  · rintro rfl
    exact ⟨.count, rfl, rfl, id⟩

/-- The run is a behavior of the thread system of runs. -/
theorem isBehavior_run (es₀ : List Nat) :
    isBehavior (⟨0, run es₀⟩ : Trace (EventCfg Exp St Nat)) :=
  isBehavior_iff.mpr fun m _ => ⟨0, step_run es₀ m⟩

/-- The run is fairly scheduled: the counter steps at every position. -/
theorem fairScheduling_run (es₀ : List Nat) :
    fairScheduling (⟨0, run es₀⟩ : Trace (EventCfg Exp St Nat)) := by
  intro i hinf
  rw [TrProp.always_eventually_iff] at hinf ⊢
  intro n hn
  obtain ⟨m, hnm, hact⟩ := hinf n hn
  refine ⟨m, hnm, hact, ?_⟩
  obtain rfl : i = 0 := active_run_iff.mp hact
  exact step_run es₀ m

/-- The run of the counter whose position `1` records the event `1` instead of `0`. -/
def wrongRun : Nat → EventCfg Exp St Nat
  | 1 => (([.count], 1), [1])
  | k => run [] k

/-- A run whose position `1` records the wrong event is not a behavior. -/
theorem not_isBehavior_wrongRun : ¬ isBehavior (⟨0, wrongRun⟩ : Trace (EventCfg Exp St Nat)) := by
  intro h
  obtain ⟨i, hs⟩ := isBehavior_iff.mp h 0 (Nat.le_refl 0)
  rw [EventCfg.step_def] at hs
  rcases hs with hs | ⟨hes, -⟩
  · exact absurd (eq_stepEvents_of_threadStep hs) (by decide)
  · exact absurd hes (by decide)

/-! ## Checks -/

/-- The events so far along the run: the events of position `0` are not read. -/
example : Trace.events ⟨5, run [9]⟩ = [0, 1, 3, 4] := by decide

example : Trace.events ⟨0, run [9]⟩ = [] := by decide

end LantanaTest.Events
