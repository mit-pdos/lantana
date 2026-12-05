/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.Wait
public import Lantana.Budget.ToyMach.EraRegistry
public import Lantana.ToyMach.Harts

/-! # ToyMach with units: the two harts with their promises

The harts of `Lantana.ToyMach.Harts` with a unit in each promise in place of a reserve.  The
secondary waits on the primary's promise with an obligation witness (`spin_wait_flagStored`),
then for the flag to become visible (`spin_wait_inv`), and leaves its loop (`secondary_spec`);
the unit of its promise pays the boundary of its entry, the two waits and its way out.
See `docs/budget.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-! ## The secondary -/

/-- The depth of the secondary's wait on the primary's promise: it goes on to the wait for the
flag to become visible. -/
abbrev flagWaitDepth : Depth := Depth.above [spinDepth]

/-- The depth of the secondary: its wait on the primary's promise and its way out. -/
abbrev secondaryDepth : Depth := Depth.above [flagWaitDepth, exitDepth]

/-- **The secondary's wait on the primary's promise** `k₁`, at the bill `B` with funds at a layer
`L` above `k₁`'s: the unit pays the boundary in front of the first load and a wait on `k₁`, whose
pass, from a load to the next, has the gas of a lap.  Each load observes `k₁`; once `k₁` is
discharged the stores hold the flag, and the gas of that pass pays the way back to the head of
the loop and the unit of the wait for the flag to become visible (`spin_wait_inv`).  At the exit
of the loop the caller owes the hart at any counts. -/
theorem spin_wait_flagStored {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names} {k₁ : OblId}
    {i : ThreadId} {c : Idx → Nat} {B : OblIds} {L : Layer} (hL : 0 < L) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF}
      inv (storeN.@g) (storeContent g γs γr k₁) -∗ Wit.layer k₁ 0 -∗ resvAlways g γs -∗
      Budget.unit B L flagWaitDepth -∗
      (∀ c', wpHartAt γs g .secondary i c' B (.jump .spinExit)) -∗
      wpHartAt γs g .secondary i c B (code .spin) := by
  iintro #Hr #HI #Hl #Hres HU Hexit
  iapply wpHartAt_fupd
  imod Budget.pay (.seq instr (.wait (.gas (Depth.inner [spinDepth])))) ⟨instr_below _, by depth_lt⟩
    $$ HU with HP
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HP, HW⟩
  imod Budget.gas_wait_ind k₁ hL
    iprop(∀ c' : Idx → Nat, (∀ c'', wpHartAt γs g .secondary i c'' B (.jump .spinExit)) -∗
      wpHartAt γs g .secondary i c' B (code .spinLoad)) $$ HW Hl [] with HQ
  · imodintro
    iintro IH
    imodintro
    iintro HG %c' Hexit
    simp only [code]
    iapply wpHartAt_load_obl_acc (R := {k₁}) $$ []
    · unfold Wit.layers
      iapply BigSepS.bigSepS_singleton.mpr
      iexists 0
      iexact Hl
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    inext
    iintro %l %t' %v %_ - - HWc
    imod Hclose
    imodintro
    by_cases hv1 : v = 1
    · rw [ite_eq_left hv1]
      iapply Hexit
    rw [ite_eq_right hv1]
    iapply wpHartAt_jump_gas (by rank_lt) $$ HG
    inext
    iintro - HG
    simp only [code]
    iapply wpHartAt_release_resvAlways $$ Hres
    inext
    iintro -
    iapply wpHartAt_jump_gas (by rank_lt) $$ HG
    inext
    iintro - HG
    iapply wpHartAt_fupd
    icases Wit.creds_singleton k₁ $$ HWc with (Hcr | #Hd)
    · imod IH $$ Hcr with HQ
      imodintro
      simp only [code]
      iapply wpHartAt_reserve_resvAlways $$ Hres
      inext
      iintro -
      iapply wpHartAt_jump_gas (by rank_lt) $$ HG
      inext
      iintro - -
      simp only [code]
      iapply HQ $$ %_ Hexit
    · imod storesSnap_of_discharged $$ Hr HI Hd with (#Hsn | #Ho)
      · imod Budget.gas_call (μ' := ((0 : Nat) : Measure)) (d' := spinDepth)
          (Measure.natCast_lt_natCast (by decide)) (by layer_le) (by depth_le) $$ HG
          with ⟨-, HU⟩
        imodintro
        iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) rfl
        iintro %kw #Hw
        icases Fair.fuels_init kw _ _ $$ Hw with ⟨%β, Hfu⟩
        iapply spin_wait_inv (storeN.@g) _ (storeContent_snap_prefix g γs γr k₁) β rfl
          $$ Hsn HI Hres Hw Hfu HU Hexit
      · imodintro
        iapply wpHartAt_of_eraOver γs g .secondary _ $$ Ho
  imodintro
  simp only [code]
  iapply wpHartAt_reserve_resvAlways $$ Hres
  inext
  iintro -
  iapply wpHartAt_jump_paid $$ HP
  inext
  iintro -
  simp only [code]
  iapply HQ $$ %c Hexit

/-- **The secondary** at its thread `3 * g + 2`, from the fork, at the counts zero and with its
promise `k₂` in its bill: the unit of its promise pays the boundary of its entry, its wait on the
primary's promise `k₁` (`spin_wait_flagStored`) and its way out of the loop (`spin_exit`).  At
its halt it records that it has halted, which discharges its promise and keeps the registry's
link. -/
theorem secondary_spec (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k₁ k₂ : OblId) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} storeInv g γs γr k₁ -∗
      resvAlways g γs -∗ eraPromise γr g (3 * g + 2) k₂ .secHalts secondaryDepth -∗
      wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg := by
  iintro #Hr #HI #Hres Hp
  iunfold storeInv at HI
  icases HI with ⟨#HI, #Hl⟩
  iunfold eraPromise at Hp
  rw [eraSpec_layer_secHalts]
  icases Hp with ⟨Hk, Hown, Hkk, #HP, -, HU⟩
  iapply wpHartAt_fupd
  imod Budget.pay (.seq instr (.seq (.call flagWaitDepth) (.call exitDepth)))
    ⟨instr_below _, by depth_lt, by depth_lt⟩ $$ HU with HU
  icases (Budget.paid_seq _ _).1 $$ HU with ⟨Hj, HU⟩
  icases (Budget.paid_seq _ _).1 $$ HU with ⟨Hw, Hex⟩
  imodintro
  unfold secondaryProg
  iapply wpHartAt_jump_paid $$ Hj
  inext
  iintro -
  iapply spin_wait_flagStored (L := 1) (by layer_lt) $$ Hr HI Hl Hres [Hw]
  · iapply (Budget.paid_call _).1 $$ Hw
  iintro %c'
  iapply spin_exit $$ Hres [Hex]
  · iapply (Budget.paid_call _).1 $$ Hex
  iapply wpHartAt_halted
  iintro #Hh
  iapply wpHartAt_halt_discharge (R := hartHalted (3 * g + 2) g .secondary)
    (guar_hartHalted_secHalts g)
    (fun _ ht => eraSpec_link_delete_of_hartHalted ht)
    $$ Hr Hh Hk Hown Hkk HP

end Lantana.ToyMach.Budgeted
