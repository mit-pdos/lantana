/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.HandoffClient

/-! # A client of the handoff over the stable flag

The client `Lantana.HeapLang.Examples.HandoffClient` at the stable flag (`FlagStable.spec`): the
program, the specifications, the resources and the proofs are `HandoffClient`'s. The main thread
commits to creating a stable flag and a handoff, so `handoffClient_adequacy` exports `isFlagTr x`
of the stable flag for some `x`; once that flag is `1`, it stays `1`
(`handoffClient_flag_stays`). See `docs/paper-correspondence.md`, §6. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.HandoffFlagStableClient

open Lantana Lantana.HeapLang
open Lantana.HeapLang.Examples.Flag (v1)
open Lantana.HeapLang.Examples.FlagStable (isFlagTr)
open Lantana.HeapLang.Examples.HandoffClient (gMain rHandoff tp0 σ0)
open scoped Lantana.TrProp

/-! ## Traces -/

/-- The main thread `i` returns `1`, and a flag gets created that is `0` until it is `1`
forever, or `1` forever; in particular, the receiver thread runs the task `set x`. -/
def rMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v1)) ∧ₜ ◇ₜ (∃ₜ x : Loc, isFlagTr x)

theorem gMain_external_subset (i : ThreadId) :
    gMain FlagStable.flagTrSpec i ⊆ (rMain i ∧ₜ rHandoff) := by
  intro τ ⟨hr, ⟨m, hm, ⟨⟨x, hx⟩, ⟨b, hb⟩⟩, hbef⟩, _⟩
  exact ⟨⟨hr, m, hm, ⟨x, FlagStable.flagTrSpec_external_subset x _ hx⟩, hbef⟩,
    m, hm, ⟨b, Handoff.handoffInvTrSpec_handoffTr b _ hb⟩, hbef⟩

/-! ## Adequacy -/

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag
gets created that is `0` until it is `1` forever (or `1` forever), and a handoff cell gets
created that from then on always holds `NONE` or a task. -/
theorem handoffClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rHandoff τ :=
  gMain_external_subset 0 τ
    (HandoffClient.gMain_of_isBehavior FlagStable.spec τ hbeh hfair hpos hinit)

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
  HandoffClient.safety_adequacy τ hbeh hfair hpos hinit

/-- Liveness and safety together, over the same fair behaviors. -/
theorem handoffClient_liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rHandoff τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨handoffClient_adequacy τ hbeh hfair hpos hinit,
    handoffClient_safety_adequacy τ hbeh hfair hpos hinit⟩

end Lantana.HeapLang.Examples.HandoffFlagStableClient
