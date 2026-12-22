/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagClient

/-! # A client of the stable flag: one thread sets it, another waits for it

The client `Lantana.HeapLang.Examples.FlagClient` at the stable flag (`FlagStable.spec`): the
program, the specifications, the resources and the proofs are `FlagClient`'s. The until of the
stable flag's token has the right formula `□ₜ (xLoc ↦ 1)`, so `flagClient_adequacy` exports the
stable flag's `FlagStable.isFlagTr xLoc`, and once the flag is `1` it stays `1`
(`flagClient_flag_stays`), which the guarantee of the flag does not give.

## Main statements
`flagClient_adequacy`, `flagClient_flag_stays`, `flagClient_safety_adequacy`,
`flagClient_liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.FlagStableClient
open Lantana Lantana.HeapLang
open Lantana.HeapLang.Flag (v1)
open Lantana.HeapLang.Examples.FlagClient (xLoc vUnit ClientVal tp0 σ0 gClient)
open scoped Lantana.TrProp

/-- The flag is `0` until it is `1` forever, or `1` forever; it is `0` until it is `1` forever;
the writer returns `()` and the reader returns `1`. -/
def rClient : TrProp (EventCfg Exp State Empty) :=
  FlagStable.isFlagTr xLoc ∧ₜ (pointsToTr xLoc hl_val(#0) Uₜ □ₜ pointsToTr xLoc hl_val(#1)) ∧ₜ
    ◇ₜ TrProp.state (ThreadExprSat 0 [] (.val vUnit)) ∧ₜ
    ◇ₜ TrProp.state (ThreadExprSat 1 [] (.val v1))

theorem gClient_external_subset :
    gClient FlagStable.flagTrSpec FlagStable.tokenTrSpec ⊆ rClient := by
  intro τ ⟨_, hflag, hu, hf₁, hf₂, _⟩
  exact ⟨FlagStable.flagTrSpec_external_subset xLoc τ hflag, hu, hf₁, hf₂⟩

/-- In every fair behavior from the initial configuration, the flag is `0` until it is `1`
forever (or `1` forever), the writer returns `()` and the reader returns `1`. -/
theorem flagClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ :=
  gClient_external_subset τ
    (FlagClient.gClient_of_isBehavior FlagStable.spec τ hbeh hfair hpos hinit)

/-- The property of the stable flag: once the flag is `1`, it stays `1`. -/
theorem flagClient_flag_stays (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    FlagStable.flagStaysTr xLoc τ :=
  FlagStable.isFlagTr_stays xLoc τ (flagClient_adequacy τ hbeh hfair hpos hinit).1

/-- Safety for one thread `j`, for any property `Φ` implied by its return value: the program is
`FlagClient`'s. -/
theorem flagClient_safety_of (j : ThreadId) (hj : j < tp0.length) (Φ : ThreadId → Val → Prop)
    (hΦ : ∀ v, ClientVal j v → Φ j v) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris j Φ τ :=
  FlagClient.safety_of j hj Φ hΦ τ hbeh hfair hpos hinit

/-- Safety: in every fair behavior from the initial configuration, no thread is ever stuck, and
once the writer (resp. the reader) has returned, its value is `()` (resp. `1`). -/
theorem flagClient_safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = vUnit) τ ∧ safetyIris 1 (fun _ v => v = v1) τ :=
  FlagClient.safety_adequacy τ hbeh hfair hpos hinit

/-- Liveness and safety together, on the same fair behaviors. -/
theorem flagClient_liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ ∧ (safetyIris 0 (fun _ v => v = vUnit) τ ∧ safetyIris 1 (fun _ v => v = v1) τ) :=
  ⟨flagClient_adequacy τ hbeh hfair hpos hinit, flagClient_safety_adequacy τ hbeh hfair hpos hinit⟩

end Lantana.HeapLang.Examples.FlagStableClient

end
