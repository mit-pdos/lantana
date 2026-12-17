/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueueClient

/-! # A client of the task queue over the stable flag

The client `Lantana.HeapLang.Examples.TaskQueueClient` at the stable flag (`FlagStable.spec`):
the program, the specifications, the resources and the proofs are `TaskQueueClient`'s, and the
queue's tasks have the rank above the stable flag's token. `taskQueueClient_adequacy` exports
`isFlagTr x` of the stable flag, so once the flag is `1` it stays `1`
(`taskQueueClient_flag_stays`). See `docs/paper-correspondence.md`, §6. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueueFlagStableClient

open Iris Iris.BI Lantana Lantana.HeapLang
open Lantana.HeapLang.Examples.Flag (v1)
open Lantana.HeapLang.Examples.FlagStable (isFlag isFlagTr flagTrSpec)
open Lantana.HeapLang.Examples.TaskQueueClient (gMain rQueue tp0 σ0)
open scoped Lantana.TrProp

/-! ## Traces and the guarantee -/

/-- The main thread `i` returns `1`, and a flag gets created that is `0` until it is `1` and
then stays `1`; in particular, the task chain run by the worker sets it. -/
def rMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v1)) ∧ₜ ◇ₜ (∃ₜ x : Loc, isFlagTr x)

theorem gMain_external_subset (i : ThreadId) : gMain flagTrSpec i ⊆ (rMain i ∧ₜ rQueue) := by
  intro τ ⟨hr, ⟨m, hm, ⟨⟨x, hx⟩, ⟨ql, hq⟩⟩, hbef⟩, _⟩
  obtain ⟨-, -, next, curr, -, hrp⟩ := TaskQueue.release_progress ql _ hq
  exact ⟨⟨hr, m, hm, ⟨x, FlagStable.flagTrSpec_external_subset x _ hx⟩, hbef⟩, m, hm,
    ⟨next, curr, hrp⟩, hbef⟩

/-- A stable flag exists: its location is trace-visible, its obligation and layer are not
(inferred). -/
theorem guar_exists_isFlag {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF]
    [HeapGS GF] [FairChoices Idx] :
    ⊢@{IProp GF} iprop(∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) ⊨ₜ
      (∃ₜ x : Loc, flagTrSpec x) :=
  IntoGuarAt.into_guar

/-! ## Adequacy -/

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag
gets created that is `0` until it is `1` and then stays `1`, and a task queue gets created whose
lock makes release progress. -/
theorem taskQueueClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rQueue τ :=
  gMain_external_subset 0 τ
    (TaskQueueClient.gMain_of_isBehavior FlagStable.spec τ hbeh hfair hpos hinit)

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `1`. -/
theorem taskQueueClient_safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ :=
  TaskQueueClient.safety_adequacy τ hbeh hfair hpos hinit

/-- Liveness and safety together, over the same fair behaviors. -/
theorem taskQueueClient_liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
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

end Lantana.HeapLang.Examples.TaskQueueFlagStableClient
