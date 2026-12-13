/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.Rules
public import Lantana.ToyMach.Wait

/-! # ToyMach with units: the secondary's wait for the flag

The waits of `Lantana.ToyMach.Wait` with `Budget.unit` in place of packages and large units:
`spin_exit` is the way from the exit of the loop to the halt.  With the stores frozen at `[0, 1]`
the loop reaches its exit (`spin_wait_inv`, `spin_wait_gen`): a unit pays the boundary in front of
the first load and a wait on a fairness witness of `visible i 1`, whose passes run from a load to
the next.  `spin_wait` is the wait at the empty bill.
See `docs/budget.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.Measure

variable {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS]
  [ToyGS_gen GS] [TemporalInterp_gen Expr State Event PROP] {rh gh : lwp.Hyp_gen Expr Val PROP}

variable {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat} {B : OblIds} {L : Layer}
  {cr : K} [Stored (resvContent (PROP := PROP) g γs) cr]
  {ch : K} [Stored (storesHalf (PROP := PROP) γs [0, 1]) ch]

/-- The depth of the secondary's way out of its loop: it calls nothing. -/
abbrev exitDepth : Depth := Depth.above []

/-- **The secondary's way out of its loop**, at the bill `B`: it gives the reservation back and
jumps to its halt; the caller owes the halted hart. -/
theorem spin_exit :
    resvAlways g γs ⊢@{PROP} Budget.unit B L exitDepth -∗
      wpHartAt γs g .secondary i c B .halt gh gh -∗
      wpHartAt γs g .secondary i c B (.jump .spinExit) rh gh := by
  iintro #Hres HU Hhalt
  iapply wpHartAt_fupd
  imod Budget.enter $$ HU with HG
  imodintro
  gas_jump HG
  iapply wpHartAt_release_resvAlways $$ Hres
  gas_jump HG
  iexact Hhalt

/-- The depth of the secondary's wait for the flag to become visible: its laps call nothing. -/
abbrev spinDepth : Depth := Depth.above []

/-- **The secondary's wait for the flag, with a snapshot of the stores** of era `g` at `[0, 1]`
and an invariant whose content `I` bounds the stores by `[0, 1]` (`hI`): a unit pays the boundary
in front of the first load and a wait on the fairness witness `kw` of `visible i 1`, each pass
of which has the gas of a lap. -/
theorem spin_wait_inv (N : Namespace) (I : PROP) {cI : K} [Stored I cI]
    (hI : ∀ l, I ⊢ storesSnap γs [0, 1] -∗ storesSnap γs l -∗ ⌜l <+: [0, 1]⌝)
    {kw : FairWitId} {e : Nat} (α : Fuel) (he : c (.visible i 1) = e) :
    storesSnap γs [0, 1] ⊢@{PROP} inv N I -∗ resvAlways g γs -∗
      Fair.wit kw (.visible i 1) e -∗ Fair.fuels kw α ∅ -∗ Budget.unit B L spinDepth -∗
      (∀ c', wpHartAt γs g .secondary i c' B (.jump .spinExit) gh gh) -∗
      wpHartAt γs g .secondary i c B (code .spin) rh gh := by
  have hN : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro #Hsn #Hst #Hres #Hw Hfu HU Hexit
  iapply wpHartAt_fupd
  imod Budget.enter_wait_gas $$ HU with ⟨HG, HW⟩
  imod Budget.gas_fair_ind kw α
    iprop(∀ c' : Idx → Nat, ⌜c' (.visible i 1) = e⌝ -∗
      (∀ c'', wpHartAt γs g .secondary i c'' B (.jump .spinExit) gh gh) -∗
      wpHartAt γs g .secondary i c' B (code .spinLoad) gh gh) $$ HW Hfu [] with HQ
  · imodintro
    iintro IH
    imodintro
    iintro HG %c' %he' Hexit
    simp only [code]
    iapply wpHartAt_load_wit_acc he' (by decide : 1 < [0, 1].length) $$ Hsn Hw
    iinv Hst with Hs Hclose
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose'
    iintro %l %t' %v %hv #Hsl Hout
    ihave %hpre := hI l $$ Hs Hsn Hsl
    imod Hclose'
    imod Hclose $$ Hs with -
    icases Hout with (%htt | ⟨%htt, Hcr⟩)
    · obtain rfl := eq_one_of_prefix hpre hv htt
      imodintro
      rw [ite_eq_left rfl]
      iapply Hexit
    · imod IH $$ Hcr with HQ
      imodintro
      by_cases hv1 : v = 1
      · rw [ite_eq_left hv1]
        iapply Hexit
      · rw [ite_eq_right hv1]
        gas_jump HG
        iapply wpHartAt_release_resvAlways $$ Hres
        gas_jump HG
        iapply wpHartAt_reserve_resvAlways $$ Hres
        gas_jump HG
        iapply HQ $$ %_ %((loadCounts_visible_of_lt htt).trans he') Hexit
  imodintro
  simp only [code]
  iapply wpHartAt_reserve_resvAlways $$ Hres
  gas_jump HG
  iapply HQ $$ %c %he Hexit

/-- **The secondary's wait for the flag**, at the bill `B`, with the stores of era `g` frozen at
`[0, 1]` in an invariant: `spin_wait_inv` from the invariant alone. -/
theorem spin_wait_gen (N : Namespace) {kw : FairWitId} {e : Nat} (α : Fuel)
    (he : c (.visible i 1) = e) :
    inv N (storesHalf γs [0, 1]) ⊢@{PROP} resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
      Fair.fuels kw α ∅ -∗ Budget.unit B L spinDepth -∗
      (∀ c', wpHartAt γs g .secondary i c' B (.jump .spinExit) gh gh) -∗
      wpHartAt γs g .secondary i c B (code .spin) rh gh := by
  have hN : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro #Hst #Hres #Hw Hfu HU Hexit
  iapply wpHartAt_fupd
  imod inv_acc hN $$ Hst with ⟨Hs, Hclose⟩
  ihave #Hsn := storesHalf_snap $$ Hs
  imod Hclose $$ Hs with -
  imodintro
  have hI : ∀ l, storesHalf γs [0, 1] ⊢@{PROP}
      storesSnap γs [0, 1] -∗ storesSnap γs l -∗ ⌜l <+: [0, 1]⌝ := fun l => by
    iintro Hs - #Hsl
    iapply storesHalf_snap_prefix _ _ _ $$ Hs Hsl
  iapply spin_wait_inv N _ hI α he $$ Hsn Hst Hres Hw Hfu HU Hexit

/-- The wait at the empty bill, to the halt. -/
theorem spin_wait (N : Namespace) {kw : FairWitId} {e : Nat} (α : Fuel)
    (he : c (.visible i 1) = e) :
    inv N (storesHalf γs [0, 1]) ⊢@{PROP} resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
      Fair.fuels kw α ∅ -∗ wpHartAt γs g .secondary i c ∅ (code .spin) rh gh := by
  iintro #Hst #Hres #Hw Hfu
  iapply spin_wait_gen (L := 0) N α he $$ Hst Hres Hw Hfu []
  · iapply Budget.unit_empty
  iintro %c'
  iapply spin_exit (L := 0) $$ Hres []
  · iapply Budget.unit_empty
  iapply wpHartAt_halt

end Lantana.ToyMach.Budgeted
