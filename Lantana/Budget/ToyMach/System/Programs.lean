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
`secondaryDepth`, `deviceDepth`), the promise whose reserve is that unit.  `toy_start` is the
premise of `toy_adequacy` from it.
See `docs/budget.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.TrProp

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [ToyGS GF] {rh gh : lwp.Hyp Expr Val GF}

/-- **The power thread**, with the specifications `primary_spec`, `secondary_spec` and
`dev_spec_era` of the proofs with units. -/
theorem power_spec (i : ThreadId) (g : Nat) :
    toyAlways ⊢@{IProp GF} powerVar g false -∗ wpPower i rh gh :=
  ToyMach.power_spec_of_threads primaryDepth.unit secondaryDepth.unit deviceDepth.unit
    (fun g γs γ γr k => by
      iintro R HI Hs Hsent Hq Hp
      iapply primary_spec $$ R HI Hs Hsent Hq [Hp]
      iapply (primaryPromise_iff γr g k primaryDepth).2 $$ Hp)
    (fun g γs γr k₁ k₂ => by
      iintro R HI Hres Hp
      iapply secondary_spec $$ R HI Hres [Hp]
      iapply (eraPromise_iff γr g _ k₂ _ secondaryDepth).2 $$ Hp)
    (fun g γs γ γr k => by
      iintro R Hs Ht Hp
      iapply dev_spec_era $$ R Hs Ht [Hp]
      iapply (eraPromise_iff γr g _ k _ deviceDepth).2 $$ Hp)
    i g

/-- **The start**, with the power thread of `power_spec`. -/
theorem toy_start :
    ⊢@{IProp GF} powerVar 0 false -∗ eventsVar [] -∗
      |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ □ₜ toySpec) ∗ P.1 ∗
        (P.1 -∗ |={⊤}=>m wpPower 0) :=
  ToyMach.toy_start_of_power (power_spec 0 0)

end Lantana.ToyMach.Budgeted
