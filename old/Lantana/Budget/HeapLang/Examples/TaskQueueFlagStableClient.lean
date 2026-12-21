/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueueFlagStableClient
public import Lantana.Budget.HeapLang.Examples.TaskQueueClient

/-! # A client of the task queue over the stable flag, with units

The client `TaskQueueClient.Budgeted` at the stable flag (`FlagStable.spec`, with the
specifications `FlagStable.Budgeted.spec`): its end-to-end theorems with the statements of
`Lantana.HeapLang.Examples.TaskQueueFlagStableClient`. The program is `TaskQueueClient`'s, and so
is the safety theorem. See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueueFlagStableClient.Budgeted

open Lantana Lantana.HeapLang
open Lantana.HeapLang.Examples.Flag (v1)
open Lantana.HeapLang.Examples.TaskQueueClient (rQueue tp0 σ0)
open scoped Lantana.TrProp

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag
gets created that is `0` until it is `1` and then stays `1`, and a task queue gets created whose
lock makes release progress. -/
theorem taskQueueClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rQueue τ :=
  gMain_external_subset 0 τ
    (TaskQueueClient.Budgeted.gMain_of_isBehavior FlagStable.Budgeted.spec τ hbeh hfair hpos
      hinit)

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `1`. -/
theorem taskQueueClient_safety_adequacy (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ :=
  TaskQueueClient.Budgeted.safety_adequacy τ hbeh hfair hpos hinit

/-- Liveness and safety together, over the same fair behaviors. -/
theorem taskQueueClient_liveness_safety (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rQueue τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨taskQueueClient_adequacy τ hbeh hfair hpos hinit,
    taskQueueClient_safety_adequacy τ hbeh hfair hpos hinit⟩

/-- The stronger flag property, which the guarantee of `Flag` does not give: once the flag is
`1`, it stays `1`. -/
theorem taskQueueClient_flag_stays (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (◇ₜ (∃ₜ x : Loc, FlagStable.flagStaysTr x)) τ := by
  obtain ⟨m, hm, ⟨x, hx⟩, hbef⟩ := (taskQueueClient_adequacy τ hbeh hfair hpos hinit).1.2
  exact ⟨m, hm, ⟨x, FlagStable.isFlagTr_stays x _ hx⟩, hbef⟩

end Lantana.HeapLang.Examples.TaskQueueFlagStableClient.Budgeted
