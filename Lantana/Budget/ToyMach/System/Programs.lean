/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.System.Harts
public import Lantana.Budget.ToyMach.System.Device
public import Lantana.ToyMach.System.Programs

/-! # ToyMach with units: the power thread and the start

`power_spec` is the power thread of `ToyMach.power_spec_of_threads` with the harts and the device
of the proofs with units: their promises carry a unit of the depth of each (`primaryDepth`,
`secondaryDepth`, `deviceDepth`) as the reserve.  `toy_start` is the premise of `toy_adequacy`
from it. Every statement is at a signature `S` and a knowledge `G`.
See `docs/budget.md`, §10.

## Main statements
`power_spec`, `toy_start` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana.Model
open scoped Lantana.TrProp

variable {S : Sig} {G : S.Know} {rh gh : LConf S.Base S.GF Expr Val → S.iProp}
  [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]
  [Component (GenMap (GhostVarR (List Nat))) S.Base]

/-- The power thread, with the specifications `primary_spec`, `secondary_spec` and `dev_spec_era` of
the proofs with units. -/
theorem power_spec (i : ThreadId) (g : Nat) :
    toyAlways ⊢ powerVar g false -∗ S.wpPower G i rh gh :=
  ToyMach.power_spec_of_threads primaryDepth.unit secondaryDepth.unit deviceDepth.unit
    primary_spec secondary_spec dev_spec_era i g

/-- The start, with the power thread of `power_spec`. -/
theorem toy_start : ⊢ powerVar 0 false -∗ eventsVar [] -∗ toyStart G (□ₜ toySpec) :=
  ToyMach.toy_start_of_power (power_spec 0 0)

end Lantana.ToyMach.Budgeted
