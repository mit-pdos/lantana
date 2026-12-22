/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueueClient

/-! # A client of the task queue over the stable flag

The client `Lantana.HeapLang.Examples.TaskQueueClient` at the stable flag (`FlagStable.spec`): the
program, the specifications, the resources and the proofs are `TaskQueueClient`'s. The main
thread commits to making a stable flag and a task queue, so `taskQueueClient_adequacy` exports the
stable flag's `FlagStable.isFlagTr x` for some `x`; once that flag is `1`, it stays `1`
(`taskQueueClient_flag_stays`).

## Main statements
`taskQueueClient_adequacy`, `taskQueueClient_flag_stays`, `taskQueueClient_safety_adequacy`,
`taskQueueClient_liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueueFlagStableClient
open Lantana Lantana.HeapLang
open Lantana.HeapLang.Flag (v1)
open Lantana.HeapLang.Examples.TaskQueueClient (gMain rQueue tp0 σ0)
open scoped Lantana.TrProp

/-! ## The runs -/

/-- The main thread `i` returns `1`, and a flag is made that is `0` until it is `1` forever, or
`1` forever; in particular, the chain of tasks run by the worker sets it. -/
def rMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v1)) ∧ₜ ◇ₜ (∃ₜ x : Loc, FlagStable.isFlagTr x)

theorem gMain_external_subset (i : ThreadId) :
    gMain FlagStable.flagTrSpec i ⊆ (rMain i ∧ₜ rQueue) := by
  intro τ ⟨hr, ⟨m, hm, ⟨⟨x, hx⟩, ⟨ql, hq⟩⟩, hbef⟩, _⟩
  obtain ⟨-, -, next, curr, -, hrp⟩ := Queue.release_progress ql _ hq
  exact ⟨⟨hr, m, hm, ⟨x, FlagStable.flagTrSpec_external_subset x _ hx⟩, hbef⟩, m, hm,
    ⟨next, curr, hrp⟩, hbef⟩

/-! ## Adequacy -/

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag is
made that is `0` until it is `1` forever (or `1` forever), and a task queue is made whose lock
makes release progress. -/
theorem taskQueueClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rQueue τ :=
  gMain_external_subset 0 τ
    (TaskQueueClient.gMain_of_isBehavior FlagStable.spec τ hbeh hfair hpos hinit)

/-- The property of the stable flag: a flag is made that, once it is `1`, stays `1`. -/
theorem taskQueueClient_flag_stays (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (◇ₜ (∃ₜ x : Loc, FlagStable.flagStaysTr x)) τ := by
  obtain ⟨⟨_, m, hm, ⟨x, hx⟩, hbef⟩, _⟩ := taskQueueClient_adequacy τ hbeh hfair hpos hinit
  exact ⟨m, hm, ⟨x, FlagStable.isFlagTr_stays x _ hx⟩, hbef⟩

/-- Safety: in every fair behavior from the initial configuration, no thread is ever stuck, and
once the main thread has returned, its value is `1`: the program is `TaskQueueClient`'s. -/
theorem taskQueueClient_safety_adequacy (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ :=
  TaskQueueClient.safety_adequacy τ hbeh hfair hpos hinit

/-- Liveness and safety together, on the same fair behaviors. -/
theorem taskQueueClient_liveness_safety (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rQueue τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨taskQueueClient_adequacy τ hbeh hfair hpos hinit,
    taskQueueClient_safety_adequacy τ hbeh hfair hpos hinit⟩

end Lantana.HeapLang.Examples.TaskQueueFlagStableClient

end
