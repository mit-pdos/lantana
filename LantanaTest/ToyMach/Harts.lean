/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Harts
public import Lantana.ToyMach.Ranks.Harts
public import Lantana.ToyMach.Ranks.Invariants
public import Lantana.ToyMach.Ranks.AtWorld

/-! Tests for the two harts with their promises: the power-on on the registry, after which the
invariant on the flag is allocated from what the power-on hands out, the proofs' half of the
stores at the reset machine and the primary's promise, and the two harts' weakest preconditions
are given at their thread ids, the counts zero and their bills, by `primary_spec` and
`secondary_spec`; and the axioms. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach
open scoped Lantana.Measure

/-- The namespace of the invariant of the events in the tests of the harts. -/
def hartsEventsN : Namespace := nroot.@"toyHartsTest"

theorem hartsEventsN_subset : (↑hartsEventsN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

section Harts

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [ToyGS GF]

variable {g : Nat}

/-- The power-on on the registry, with the reserves `primaryReserve` and `secondaryReserve`, the
events in an invariant, the era's invariant on what was sent and its formula on the reservation
allocated by an assumed model update from a quarter of the bytes emitted, and the device's and
the power thread's weakest preconditions assumed: after the step, the invariant on the flag is
allocated from the proofs' half of the stores at the reset machine and the primary's promise, and
the two harts run at their thread ids from the counts zero with their promises in their
bills. -/
example (i : ThreadId) (μ₃ : Measure) :
    inv hartsEventsN iprop(∃ es, eventsVar es) ⊢@{IProp GF} powerVar g false -∗
      (∀ γs, resvVar γs none -∗ queueVar γs [] -∗ outShare γs (1 : Qp).half.half [] -∗
        |={∅}=>m ∃ γ, sendInv g γs γ ∗ sentVar γ [] ∗ resvAlways g γs) -∗
      (∀ γs γr k₃, eraPromise γr g (3 * g + 3) k₃ (.devPops 0) μ₃ -∗
        wpDevAt γs g (3 * g + 3) (fun _ => 0) {k₃} .top) -∗
      (∀ γr, powerVar g true -∗ CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
        wpPower i) -∗
      wpPower i := by
  have hN := hartsEventsN_subset
  iintro #Hinv Hp Halloc Hd Hw
  iapply wpPower_on_era i g primaryReserve secondaryReserve μ₃ $$ Hp
  iintro %es %_ He
  iinv Hinv with HE Hclose₁
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HE with ⟨%es₀, He'⟩
  imod eventsVar_update _ _ (es ++ [.powerOn]) $$ He He' with ⟨-, He, He'⟩
  imodintro
  iframe He
  iintro %γs %γr %k₁ %k₂ %k₃ #Hera Hμ Ho Hp #R Hm Hp₁ Hp₂ Hp₃
  rw [eraMirror_reset]
  icases Hμ with ⟨Hl, Hv, Hq⟩
  imod Halloc $$ Hv Hq Ho with ⟨%γ, #Hs, Hsent, #Hres⟩
  imod storeInv_alloc g γs γr k₁ primaryReserve (E := ∅) $$ Hl Hp₁ with ⟨#HI, Hq, Hpp⟩
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · iexists _
    iexact He'
  imodintro
  isplitl [Hsent Hq Hpp]
  · iapply primary_spec $$ R HI Hs Hsent Hq Hpp
  isplitl [Hp₂]
  · iapply secondary_spec $$ R HI Hres Hp₂
  isplitl [Hd Hp₃]
  · iapply Hd $$ Hp₃
  · iapply Hw $$ Hp Hm

end Harts

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.primary_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primary_spec

/--
info: 'Lantana.ToyMach.secondary_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms secondary_spec

/--
info: 'Lantana.ToyMach.storeInv_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storeInv_alloc

/--
info: 'Lantana.ToyMach.wpHartAt_discharge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_discharge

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

/--
info: 'Lantana.CrashRegistry.own_discharged_false' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CrashRegistry.own_discharged_false

/--
info: 'Lantana.ToyMach.storeContent_snap_prefix' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storeContent_snap_prefix

/--
info: 'Lantana.ToyMach.primary_store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primary_store

/--
info: 'Lantana.ToyMach.spin_wait_flagStored' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spin_wait_flagStored

/--
info: 'Lantana.ToyMach.storesSnap_of_discharged' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storesSnap_of_discharged

/--
info: 'Lantana.ToyMach.spin_wait_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spin_wait_inv

/--
info: 'Lantana.ToyMach.wpHartAt_isEra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_isEra

end LantanaTest.ToyMach
