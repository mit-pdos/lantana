/- Waits for the toy's wait on a fairness witness: `spin_wait_obl`, `spin_exit` and
`resvAlways` (`old/Lantana/ToyMach/System/Wait.lean`). The other tests of the bill and its fuel
are `LantanaTest/ToyMach/Bill.lean`. -/
/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.System.Wait

/-! # Tests of the bill and its fuel in the secondary's wait

The secondary's first boundaries are paid from its reserve and its later laps from a witness's
package; the exit of its loop at the empty bill costs nothing.
See `docs/toymach.md`, §6. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach
open scoped Lantana.Measure

section Bill

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}

/-! ## The reserve pays, and a credit refills it -/

/-- The secondary that owes `k`, with the stores frozen at `[0, 1]`: its reserve pays the
boundaries of its entry and of its first load; the witness of `visible i 1`, allocated at its
count, pays the three boundaries of a lap per credit. -/
example (N : Namespace) {c : Idx → Nat} {k : OblId} {ℓ : Layer} :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗ lapFuels {k} 2 -∗
      Obl.fuel k ℓ (lapMeasure 3 * ▽) -∗
      (∀ c', wpHartAt γs g .secondary i c' {k} (.jump .spinExit)) -∗
      wpHartAt γs g .secondary i c {k} secondaryProg := by
  iintro #Hst #Hres Hlap Hp Hexit
  icases (lapFuels_succ {k} 1).1 $$ Hlap with ⟨Hf₁, Hlap⟩
  icases (lapFuels_succ {k} 0).1 $$ Hlap with ⟨Hf₂, -⟩
  unfold secondaryProg
  iapply wpHartAt_jump $$ Hf₁
  iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) ⟨rfl, nofun⟩
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply wpThreadAt_fupd
  imod lapPackage_fair_fill kw α {k} ℓ 3 $$ Hfu [Hp] with Hfu
  · iapply BigSepS.bigSepS_singleton.mpr
    iexact Hp
  imodintro
  iapply spin_wait_obl N α rfl $$ Hst Hres Hw Hfu Hf₂ Hexit

/-- The exit of the secondary's loop at the empty bill costs nothing. -/
example {c : Idx → Nat} :
    resvAlways g γs ⊢@{IProp GF} wpHartAt γs g .secondary i c ∅ (.jump .spinExit) := by
  iintro #Hres
  iapply spin_exit $$ Hres []
  · iapply lapFuels_empty
  iapply wpHartAt_halt

end Bill

end LantanaTest.ToyMach
