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
unit of the primary's promise is the gas of its three boundaries (`primary_spec`).  The
secondary waits on the primary's promise with an obligation witness (`spin_wait_flagStored`),
then for the flag to become visible (`spin_wait_inv`), and leaves its loop (`secondary_spec`);
the unit of its promise pays the boundary of its entry, the two waits and its way out.
See `docs/budget.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-! ## The primary -/

/-- The depth of the primary: its three instructions to the flag's store call nothing. -/
abbrev primaryDepth : Depth := Depth.above []

/-- What the primary holds of its promise `k` in era `g`'s registry `γr` while the invariant on
the flag holds the promise's record: the records of its children, `{k}`, and of the promise's
children, none; the persistent part of the promise; and a unit of the depth `d`. -/
def primaryPromise (γr : CrashRegistry.Names) (g : Nat) (k : OblId) (d : Depth) : IProp GF :=
  iprop(CrashRegistry.kids γr (.thread (3 * g + 1)) {k} ∗ CrashRegistry.kids γr (.obl k) ∅ ∗
    (∃ P Q, CrashRegistry.promisePers (eraSpec g) k Promise.flagStored P Q) ∗
    Budget.unit {k} 0 d)

/-- **The invariant on the flag is allocated** from the proofs' half of the stores at the reset
machine and the primary's promise `k`: the primary keeps a quarter of the stores and the rest of
its promise, with its unit. -/
theorem storeInv_alloc (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId)
    (d : Depth) {E : CoPset} :
    storesHalf γs [0] ⊢@{IProp GF} eraPromise γr g (3 * g + 1) k .flagStored d ={E}=∗
      storeInv g γs γr k ∗ storesQuarter γs [0] ∗ primaryPromise γr g k d := by
  iintro Hl Hp
  iunfold eraPromise at Hp
  rw [eraSpec_layer_flagStored]
  icases Hp with ⟨Hk, Hown, Hkk, HP, #W, HU⟩
  icases (storesHalf_quarters γs [0]).1 $$ Hl with ⟨Hq, Hq'⟩
  imod inv_alloc (storeN.@g) E (storeContent g γs γr k) $$ [Hq' Hown] with #Hinv
  · inext
    iunfold storeContent
    ileft
    iframe Hq' Hown
  imodintro
  iframe Hq
  isplitr [Hk Hkk HP HU]
  · iunfold storeInv
    iframe Hinv
    iexact W
  · iunfold primaryPromise
    iframe Hk Hkk HP HU

/-- **The primary** at its thread `3 * g + 1`, from the fork, at the counts zero and with its
promise `k` in its bill: it sends `1` and `2` through the era's invariant on what was sent and
stores the flag through the invariant on the flag (`ToyMach.primary_store`); the unit of its
promise pays the boundaries of the three instructions.  In front of its last jump it discharges
its promise with a snapshot of the stores at `[0, 1]`, and it halts at the empty bill. -/
theorem primary_spec (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (k : OblId) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} storeInv g γs γr k -∗ sendInv g γs γ -∗
      sentVar γ [] -∗ storesQuarter γs [0] -∗ primaryPromise γr g k primaryDepth -∗
      wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k} primaryProg := by
  have hN := sendN_subset g
  iintro #Hr #HI #Hs Hp Hq Hpp
  iunfold storeInv at HI
  icases HI with ⟨#HI, -⟩
  iunfold primaryPromise at Hpp
  icases Hpp with ⟨Hk, Hkk, #HP, HU⟩
  unfold primaryProg
  iunfold sendInv at Hs
  iapply wpHartAt_fupd
  imod Budget.enter $$ HU with HG
  imodintro
  gas_jump HG
  iapply wpHartAt_send_acc
  iinv Hs with HS Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iunfold sendContent at HS
  icases HS with ⟨%q, %bs, %sent, Hq', Hb, Hsent, %⟨hsent, -⟩⟩
  iexists q
  iframe Hq'
  iintro - Hq'
  imod sentVar_update _ _ _ [1] $$ Hsent Hp with ⟨%h, Hsent, Hp⟩
  subst h
  imod Hclose
  imod Hclose₁ $$ [Hq' Hb Hsent] with -
  · inext
    iunfold sendContent
    iexists q ++ [1], bs, [1]
    iframe Hq' Hb Hsent
    ipureintro
    refine ⟨?_, ⟨[2], rfl⟩⟩
    rw [← List.append_assoc, hsent, List.nil_append]
  imodintro
  gas_jump HG
  iapply wpHartAt_send_acc
  iinv Hs with HS Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iunfold sendContent at HS
  icases HS with ⟨%q, %bs, %sent, Hq', Hb, Hsent, %⟨hsent, -⟩⟩
  iexists q
  iframe Hq'
  iintro - Hq'
  imod sentVar_update _ _ _ [1, 2] $$ Hsent Hp with ⟨%h, Hsent, Hp⟩
  subst h
  imod Hclose
  imod Hclose₁ $$ [Hq' Hb Hsent] with -
  · inext
    iunfold sendContent
    iexists q ++ [2], bs, [1, 2]
    iframe Hq' Hb Hsent
    ipureintro
    refine ⟨?_, List.prefix_refl _⟩
    rw [← List.append_assoc, hsent]
    rfl
  imodintro
  gas_jump HG
  iapply primary_store (i := 3 * g + 1) $$ Hq HI
  iintro #Hsn Hown
  iapply wpHartAt_isEra
  iintro #Hera
  iapply wpHartAt_discharge (R := iprop(eraName g γs ∗ storesSnap γs [0, 1]))
    (guar_storesSnap_flagStored g γs)
    (fun _ ht => wand_intro (sep_elim_right.trans (eraSpec_link_delete_flagStored ht)))
    $$ Hr [] Hk Hown Hkk HP
  · iunfold isEra at Hera
    iframe Hera Hsn
  iapply wpHartAt_jump_paid (L := 0) $$ []
  · iapply Budget.paid_empty
  inext
  iintro -
  simp only [code]
  iapply wpHartAt_halt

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
  imod Budget.enter_wait_gas $$ HU with ⟨HG, HW⟩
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
    gas_jump HG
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
      gas_jump HG
      iapply HQ $$ %_ Hexit
    · imod storesSnap_of_discharged $$ Hr HI Hd with (#Hsn | #Ho)
      · imod Budget.gas_call (μ' := ((0 : Nat) : Measure)) (d' := spinDepth) (by rank_lt)
          (by layer_le) (by depth_le) $$ HG with ⟨-, HU⟩
        imodintro
        iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) ⟨rfl, nofun⟩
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
  gas_jump HG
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
