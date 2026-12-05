/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.Rules
public import Lantana.ToyMach.Wait

/-! # ToyMach with units: the secondary's wait for the flag

The waits of `Lantana.ToyMach.Wait` with `Budget.unit` in place of packages and large units:
`spin_exit` is the way from the exit of the loop to the halt.
See `docs/budget.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.Measure

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat} {B : OblIds} {L : Layer}

/-- The depth of the secondary's way out of its loop: it calls nothing. -/
abbrev exitDepth : Depth := Depth.above []

/-- **The secondary's way out of its loop**, at the bill `B`: it gives the reservation back and
jumps to its halt; the caller owes the halted hart. -/
theorem spin_exit :
    resvAlways g γs ⊢@{IProp GF} Budget.unit B L exitDepth -∗
      wpHartAt γs g .secondary i c B .halt -∗
      wpHartAt γs g .secondary i c B (.jump .spinExit) := by
  iintro #Hres HU Hhalt
  iapply wpHartAt_fupd
  imod Budget.enter $$ HU with HG
  imodintro
  iapply wpHartAt_jump_gas (by rank_lt) $$ HG
  inext
  iintro - HG
  simp only [code]
  iapply wpHartAt_release_resvAlways $$ Hres
  inext
  iintro -
  iapply wpHartAt_jump_gas (by rank_lt) $$ HG
  inext
  iintro - -
  simp only [code]
  iexact Hhalt

end Lantana.ToyMach.Budgeted
