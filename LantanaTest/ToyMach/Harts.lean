/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Harts

/-! Tests for the two harts with their promises: the invariant on the flag allocated from what the
power-on hands out, the primary's half of the stores at the reset machine and the primary's
promise, and the primary's weakest precondition at its thread id, the counts zero and its bill;
and the axioms. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach
open scoped Lantana.Measure

section Harts

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-- The primary from what the power-on hands out, at the empty mask after its step, with the
closing of what the power thread opened before it: the invariant on the flag is allocated from
the proofs' half of the stores at the reset machine and the primary's promise, and the primary
runs at its thread id from the counts zero with its promise in its bill. -/
example (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names) (k₁ : OblId) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} sendInv g γs γ -∗ sentVar γ [] -∗
      eraMirror γs MState.reset -∗
      eraPromise γr g (3 * g + 1) k₁ .flagStored primaryReserve -∗ (|={∅,⊤}=> emp) -∗
      |={∅,⊤}=>m (storeInv g γs γr k₁ ∗
        wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg) := by
  iintro #Hr #Hs Hsent Hμ Hp₁ Hclose
  rw [show eraMirror (GF := GF) γs MState.reset =
    iprop(storesHalf γs [0] ∗ resvVar γs none ∗ queueVar γs []) from rfl]
  icases Hμ with ⟨Hl, -, -⟩
  imod storeInv_alloc g γs γr k₁ primaryReserve (E := ∅) $$ Hl Hp₁ with ⟨#HI, Hq, Hpp⟩
  imod Hclose
  imodintro
  iframe HI
  iapply primary_spec $$ Hr HI Hs Hsent Hq Hpp

end Harts

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.primary_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primary_spec

/--
info: 'Lantana.ToyMach.storeInv_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storeInv_alloc

/--
info: 'Lantana.ToyMach.wpHartAt_halt_discharge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_halt_discharge

/--
info: 'Lantana.ToyMach.wpHartAt_load_obl_acc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_load_obl_acc

#print axioms opened_own_discharged_false
#print axioms storeContent_snap_prefix
#print axioms primary_store
#print axioms spin_wait_inv
#print axioms wpHartAt_isEra

end LantanaTest.ToyMach
