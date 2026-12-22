/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.System.Wait

/-! # Tests of the secondary's wait with units

Two boundaries of the secondary's block paid from the gas of one unit by `gas_jump`, and the
secondary that owes one obligation, with the stores frozen, from the boundary of its entry to the
exit of its loop. Every test is at a signature `S` and a knowledge `G`.
See `docs/budget.md`, §10. -/

namespace LantanaTest.Budget.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.ToyMach Lantana.Model
open scoped Lantana.Measure

section Wait

variable {S : Sig} {G : S.Know} {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat}
  {D : OblIds} {L : Layer}

/-- Two boundaries of a block from one unit, by `gas_jump`: the gas falls from `ℵ` to the rank of
`spin` and then to the rank of `spinLoad`. -/
example :
    resvAlways g γs ⊢ Budget.unit D L (Depth.above []) -∗
      (Budget.gas D L (Depth.inner []) (Budgeted.boundaries .spinLoad) -∗
        S.wpHartAt G γs g .secondary i c D (code .spinLoad)) -∗
      S.wpHartAt G γs g .secondary i c D secondaryProg := by
  iintro #Hres HU K
  unfold secondaryProg
  iapply wpThreadAt_fupd
  imod Budget.enter $$ HU with HG
  imodintro
  gas_jump HG
  iapply wpHartAt_reserve_resvAlways $$ Hres
  gas_jump HG
  iapply K $$ HG

/-- The secondary that owes `k`, with the stores frozen at `[0, 1]`: a unit of `k` pays the
boundary of its entry and the wait, on a witness of `visible i 1` allocated at its count. -/
example (N : Namespace) {k : OblId} {ℓ : Layer} :
    (code(storesHalf γs [0, 1]) : S.Code).handle ↑N ⊢ resvAlways g γs -∗
      Budget.unit {k} ℓ (Depth.above [Budgeted.spinDepth]) -∗
      (∀ c', S.wpHartAt G γs g .secondary i c' {k} (.jump .spinExit)) -∗
      S.wpHartAt G γs g .secondary i c {k} secondaryProg := by
  iintro #Hst #Hres HU Hexit
  iapply wpThreadAt_fupd
  imod Budget.pay (.seq Budgeted.instructionCost (.call Budgeted.spinDepth))
    ⟨Budgeted.instructionCost_below _, by depth_lt⟩ $$ HU with HP
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨Hj, HU⟩
  imodintro
  unfold secondaryProg
  iapply Budgeted.wpHartAt_jump_paid $$ Hj
  iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) ⟨rfl, nofun⟩
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply Budgeted.spin_wait_exit N α rfl $$ Hst Hres Hw Hfu [HU] Hexit
  iapply (Budget.paid_call _).1 $$ HU

end Wait

end LantanaTest.Budget.ToyMach
