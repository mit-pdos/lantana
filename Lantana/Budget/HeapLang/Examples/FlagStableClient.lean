/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagStableClient
public import Lantana.Budget.HeapLang.Examples.FlagClient

/-! # A client of the stable flag, paid by units

The client `Lantana.HeapLang.Examples.FlagClient.Budgeted` at the stable flag, with its
specifications paid by units (`FlagStable.Budgeted.spec`): the closed theorems of
`Lantana.HeapLang.Examples.FlagStableClient`, with the same statements, as corollaries of
`FlagClient.Budgeted.gClient_of_isBehavior`. The program is `FlagClient`'s, and so are the safety
theorems.

## Main statements
`flagClient_adequacy`, `flagClient_flag_stays`, `flagClient_safety_of`,
`flagClient_safety_adequacy`, `flagClient_liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.FlagStableClient.Budgeted
open Lantana Lantana.HeapLang
open Lantana.HeapLang.Flag (v1)
open Lantana.HeapLang.Examples.FlagClient (xLoc vUnit ClientVal tp0 σ0)
open scoped Lantana.TrProp

/-- In every fair behavior from the initial configuration, the flag is `0` until it is `1`
forever (or `1` forever), the writer returns `()` and the reader returns `1`. -/
theorem flagClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ :=
  gClient_external_subset τ
    (FlagClient.Budgeted.gClient_of_isBehavior FlagStable.Budgeted.spec τ hbeh hfair hpos hinit)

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
  FlagClient.Budgeted.safety_of j hj Φ hΦ τ hbeh hfair hpos hinit

/-- Safety: in every fair behavior from the initial configuration, no thread is ever stuck, and
once the writer (resp. the reader) has returned, its value is `()` (resp. `1`). -/
theorem flagClient_safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = vUnit) τ ∧ safetyIris 1 (fun _ v => v = v1) τ :=
  FlagClient.Budgeted.safety_adequacy τ hbeh hfair hpos hinit

/-- Liveness and safety together, on the same fair behaviors. -/
theorem flagClient_liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ ∧ (safetyIris 0 (fun _ v => v = vUnit) τ ∧ safetyIris 1 (fun _ v => v = v1) τ) :=
  ⟨flagClient_adequacy τ hbeh hfair hpos hinit, flagClient_safety_adequacy τ hbeh hfair hpos hinit⟩

end Lantana.HeapLang.Examples.FlagStableClient.Budgeted

end
