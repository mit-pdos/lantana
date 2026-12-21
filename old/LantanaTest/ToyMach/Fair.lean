/- Waits for the toy's wait on a fairness witness: `spin_wait_alloc` and `resvAlways`
(`old/Lantana/ToyMach/System/Wait.lean`). The other tests of the rules at exact counts are
`LantanaTest/ToyMach/Fair.lean`. -/
/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.System.Wait

/-! # Tests of the wait on a fairness witness

The secondary's program from the fork.
See `docs/toymach.md`, §5. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach

section Rules

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}

/-- The secondary's program from the fork, at the counts zero, with the stores of its era frozen
at `[0, 1]`: it jumps into its loop and waits for the flag on a witness allocated at its count. -/
example (N : Namespace) :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗
      wpHartAt γs g .secondary i (fun _ => 0) ∅ secondaryProg := by
  iintro #Hst #Hres
  unfold secondaryProg
  iapply wpHartAt_jump $$ []
  · iapply Obl.fuels_empty
  iapply spin_wait_alloc N $$ Hst Hres

end Rules

end LantanaTest.ToyMach
