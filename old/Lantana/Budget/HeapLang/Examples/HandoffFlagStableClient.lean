/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.HandoffFlagStableClient
public import Lantana.Budget.HeapLang.Examples.HandoffClient

/-! # A client of the handoff over the stable flag, with units

The client `HandoffClient.Budgeted` at the stable flag (`FlagStable.spec`, with the
specifications `FlagStable.Budgeted.spec`): its end-to-end theorems with the statements of
`Lantana.HeapLang.Examples.HandoffFlagStableClient`. The program is `HandoffClient`'s, and so is
the safety theorem. See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted

open Lantana Lantana.HeapLang
open Lantana.HeapLang.Examples.Flag (v1)
open Lantana.HeapLang.Examples.HandoffClient (rHandoff tp0 σ0)
open scoped Lantana.TrProp

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag
gets created that is `0` until it is `1` forever (or `1` forever), and a handoff cell gets
created that from then on always holds `NONE` or a task. -/
theorem handoffClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rHandoff τ :=
  gMain_external_subset 0 τ
    (HandoffClient.Budgeted.gMain_of_isBehavior FlagStable.Budgeted.spec τ hbeh hfair hpos hinit)

/-- The stronger flag property: some flag gets created that, once it is `1`, stays `1`. -/
theorem handoffClient_flag_stays (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (◇ₜ (∃ₜ x : Loc, FlagStable.flagStaysTr x)) τ := by
  obtain ⟨⟨_, m, hm, ⟨x, hx⟩, hbef⟩, _⟩ := handoffClient_adequacy τ hbeh hfair hpos hinit
  exact ⟨m, hm, ⟨x, FlagStable.isFlagTr_stays x _ hx⟩, hbef⟩

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `1`. -/
theorem handoffClient_safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ :=
  HandoffClient.Budgeted.safety_adequacy τ hbeh hfair hpos hinit

/-- Liveness and safety together, over the same fair behaviors. -/
theorem handoffClient_liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rHandoff τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨handoffClient_adequacy τ hbeh hfair hpos hinit,
    handoffClient_safety_adequacy τ hbeh hfair hpos hinit⟩

end Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted
