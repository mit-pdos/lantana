/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.System.Wait
public import Lantana.Budget.ToyMach.System.EraRegistry
public import Lantana.ToyMach.System.Harts

/-! # ToyMach with units: the two harts with their promises

The harts of `Lantana.ToyMach.System.Harts` with a unit in each promise as its reserve.
The unit of the primary's promise is the gas of its three boundaries (`primary_spec`).  The
secondary waits on the primary's promise with an obligation witness (`spin_wait_flagStored`),
then for the flag to become visible (`spin_wait_inv`), and leaves its loop (`secondary_spec`);
the unit of its promise pays the boundary of its entry, the two waits and its way out. Every
statement is at a signature `S` and a knowledge `G`.
See `docs/budget.md`, §10.

## Main statements
`primaryDepth`, `primaryPromise`, `storeInv_alloc`, `primary_spec`, `flagWaitDepth`,
`secondaryDepth`, `spin_wait_flagStored`, `secondary_spec` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana.Model
open scoped Lantana.Measure

variable {S : Sig} {G : S.Know}

/-! ## The primary -/

/-- The depth of the primary: its three instructions to the flag's store call nothing. -/
abbrev primaryDepth : Depth := Depth.above []

section PrimaryPromise
variable [GhostMapIn Parent OblIds ParentMap S.Base]
  [GhostMapIn OblId (Promise × Parent) OblMap S.Base]

/-- What the primary holds of its promise `k` in era `g`'s registry `γr` while the invariant on
the flag holds the promise's record, with a unit of the depth `d` as the reserve:
`ToyMach.primaryPromise` at `d.unit`. -/
abbrev primaryPromise (γr : CrashRegistry.Names) (g : Nat) (k : OblId) (d : Depth) : S.iProp :=
  ToyMach.primaryPromise γr g k d.unit

/-- The invariant on the flag is allocated from the proofs' half of the stores at the reset machine
and the primary's promise `k`: the primary keeps a quarter of the stores and the rest of its
promise, with its unit. -/
theorem storeInv_alloc (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId)
    (d : Depth) {E : NSet Name} :
    storesHalf γs [0] ⊢@{S.iProp} eraPromise γr g (3 * g + 1) k .flagStored d -∗
      S.fupdAt G E E
        iprop(storeInv g γs γr k ∗ storesQuarter γs [0] ∗ primaryPromise γr g k d) := by
  iintro Hl Hp
  icases Hp with ⟨Hk, Hown, Hkk, HP, #W, HU⟩
  rw [eraSpec_layer_flagStored]
  icases (storesHalf_quarters γs [0]).1 $$ Hl with ⟨Hq, Hq'⟩
  imod Code.handle_alloc (storeContent g γs γr k) G ↑(storeN.@g) $$ [Hq' Hown] with #Hinv
  · iapply storeContent_before (G := G) $$ Hq' Hown
  imodintro
  iframe Hq
  isplitr [Hk Hkk HP HU]
  · iunfold storeInv
    iframe Hinv
    iexact W
  · iunfold primaryPromise, ToyMach.primaryPromise
    iframe Hk Hkk HP HU

end PrimaryPromise

section Primary
variable [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]
  [Component (GenMap (GhostVarR (List Nat))) S.Base]
  {rh gh : LConf S.Base S.GF Expr Val → S.iProp}

/-- The primary at its thread `3 * g + 1`, with its promise `k` in its bill, as
`ToyMach.primary_spec`: the unit of its promise pays the boundaries of its three instructions. -/
theorem primary_spec (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (k : OblId) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ storeInv g γs γr k -∗ sendInv g γs γ -∗
      sentVar γ [] -∗ storesQuarter γs [0] -∗ primaryPromise γr g k primaryDepth -∗
      S.wpHartAt G γs g .primary (3 * g + 1) (fun _ => 0) {k} primaryProg rh gh := by
  iintro #Hr #HI #Hs Hp Hq Hpp
  icases HI with ⟨#HI, -⟩
  iunfold primaryPromise, ToyMach.primaryPromise at Hpp
  icases Hpp with ⟨Hk, Hkk, #HP, HU⟩
  ihave HU := (Budget.unit_singleton k primaryDepth).2 $$ HU
  unfold primaryProg
  iunfold sendInv at Hs
  iapply wpThreadAt_fupd
  imod Budget.enter $$ HU with HG
  imodintro
  gas_jump HG
  iapply wpHartAt_send_acc
  iinv Hs with HS Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HS with ⟨%q, %bs, %sent, Hq', Hb, Hsent, %⟨hsent, -⟩⟩
  iexists q
  iframe Hq'
  iintro Hq'
  imod sentVar_update _ _ _ [1] $$ Hsent Hp with ⟨%h, Hsent, Hp⟩
  subst h
  imod Hclose
  imod Hclose₁ $$ [Hq' Hb Hsent] with -
  · iapply sendContent_join (G := G) $$ Hq' Hb Hsent
    ipureintro
    refine ⟨?_, ⟨[2], rfl⟩⟩
    rw [← List.append_assoc, hsent, List.nil_append]
  imodintro
  gas_jump HG
  iapply wpHartAt_send_acc
  iinv Hs with HS Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HS with ⟨%q, %bs, %sent, Hq', Hb, Hsent, %⟨hsent, -⟩⟩
  iexists q
  iframe Hq'
  iintro Hq'
  imod sentVar_update _ _ _ [1, 2] $$ Hsent Hp with ⟨%h, Hsent, Hp⟩
  subst h
  imod Hclose
  imod Hclose₁ $$ [Hq' Hb Hsent] with -
  · iapply sendContent_join (G := G) $$ Hq' Hb Hsent
    ipureintro
    refine ⟨?_, List.prefix_refl _⟩
    rw [← List.append_assoc, hsent]
    rfl
  imodintro
  gas_jump HG
  iapply primary_store (i := 3 * g + 1) $$ Hq HI
  iintro #Hsn Hown
  iapply wpThreadAt_eraName
  iintro #Hera
  iapply wpHartAt_discharge (R := iprop(eraName g γs ∗ storesSnap γs [0, 1]))
    (guar_storesSnap_flagStored g γs)
    (fun _ ht => wand_intro (sep_elim_right.trans (eraSpec_link_delete_flagStored ht)))
    $$ Hr [] Hk Hown Hkk HP
  · iframe Hera Hsn
  iapply wpHartAt_jump_paid (L := 0) $$ []
  · iapply Budget.paid_empty
  simp only [code]
  iapply wpHartAt_halt

end Primary

/-! ## The secondary -/

/-- The depth of the secondary's wait on the primary's promise: it goes on to the wait for the
flag to become visible. -/
abbrev flagWaitDepth : Depth := Depth.above [spinDepth]

/-- The depth of the secondary: its wait on the primary's promise and its way out. -/
abbrev secondaryDepth : Depth := Depth.above [flagWaitDepth, exitDepth]

section Secondary
variable [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]
  {rh gh : LConf S.Base S.GF Expr Val → S.iProp}

/-- The secondary's wait on the primary's promise `k₁`, at the bill `D` with funds at a layer `L`
above `k₁`'s: the unit pays the boundary in front of the first load and a wait on `k₁`, each pass of
which has the gas of a lap, and then the wait for the flag to be visible (`spin_wait_inv`). -/
theorem spin_wait_flagStored {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names} {k₁ : OblId}
    {i : ThreadId} {c : Idx → Nat} {D : OblIds} {L : Layer} (hL : 0 < L) :
    CrashRegistry.registry (eraSpec S g) γr ⊢
      (storeContent g γs γr k₁).handle ↑(storeN.@g) -∗ Wit.layer k₁ 0 -∗ resvAlways g γs -∗
      Budget.unit D L flagWaitDepth -∗
      (∀ c', S.wpHartAt G γs g .secondary i c' D (.jump .spinExit) gh gh) -∗
      S.wpHartAt G γs g .secondary i c D (code .spin) rh gh := by
  iintro #Hr #HI #Hl #Hres HU Hexit
  iapply wpThreadAt_fupd
  imod Budget.enter_wait_gas $$ HU with ⟨HG, HW⟩
  imod Budget.gas_wait_ind k₁ hL
    iprop(∀ c' : Idx → Nat,
      (∀ c'', S.wpHartAt G γs g .secondary i c'' D (.jump .spinExit) gh gh) -∗
      S.wpHartAt G γs g .secondary i c' D (code .spinLoad) gh gh) $$ HW Hl [] with HQ
  · imodintro
    iintro IH
    imodintro
    iintro HG %c' Hexit
    simp only [code]
    iapply wpHartAt_load_obl_acc (R := {k₁}) $$ []
    · iapply Wit.layers_singleton k₁ 0 $$ Hl
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    iintro %l %t' %v %_ - HWc
    imod Hclose
    imodintro
    by_cases hv1 : v = 1
    · rw [ite_eq_left hv1]
      iapply Hexit
    rw [ite_eq_right hv1]
    gas_jump HG
    iapply wpHartAt_release_resvAlways $$ Hres
    iapply wpHartAt_jump_gas (by rank_lt) $$ HG
    iintro HG
    iapply wpThreadAt_fupd
    icases Wit.creds_singleton k₁ $$ HWc with (Hcr | #Hd)
    · imod IH $$ Hcr with HQ
      imodintro
      simp only [code]
      iapply wpHartAt_reserve_resvAlways $$ Hres
      gas_jump HG
      iapply HQ $$ %_ Hexit
    · imod storesSnap_of_discharged $$ Hr HI Hd with (#Hsn | #Ho)
      · imod Budget.gas_call (μ' := ((0 : Nat) : Measure)) (d' := spinDepth) (by rank_lt)
          (by layer_le) (by depth_le) $$ HG with ⟨-, HU⟩
        imodintro
        iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) ⟨rfl, nofun⟩
        iintro %kw #Hw
        icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α₁, Hfu⟩
        iapply spin_wait_inv (storeN.@g) _ (storeContent_snap_prefix (G := G) g γs γr k₁) kw _
          α₁ _ rfl $$ Hsn HI Hres Hw Hfu HU Hexit
      · imodintro
        iapply wpHartAt_of_eraOver γs g .secondary _ $$ Ho
  imodintro
  simp only [code]
  iapply wpHartAt_reserve_resvAlways $$ Hres
  gas_jump HG
  iapply HQ $$ %c Hexit

/-- The secondary at its thread `3 * g + 2`, with its promise `k₂` in its bill: the unit of its
promise pays the boundary of its entry, its wait on the primary's promise `k₁`
(`spin_wait_flagStored`) and its way out of the loop (`spin_exit`). -/
theorem secondary_spec (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k₁ k₂ : OblId) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ storeInv g γs γr k₁ -∗
      resvAlways g γs -∗ eraPromise γr g (3 * g + 2) k₂ .secHalts secondaryDepth -∗
      S.wpHartAt G γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg rh gh := by
  iintro #Hr #HI #Hres Hp
  icases HI with ⟨#HI, #Hl⟩
  icases Hp with ⟨Hk, Hown, Hkk, #HP, -, HU⟩
  ihave HU := (Budget.unit_singleton k₂ secondaryDepth).2 $$ HU
  rw [eraSpec_layer_secHalts]
  iapply wpThreadAt_fupd
  imod Budget.pay (.seq instructionCost (.seq (.call flagWaitDepth) (.call exitDepth)))
    ⟨instructionCost_below _, by depth_lt, by depth_lt⟩ $$ HU with HU
  icases (Budget.paid_seq _ _).1 $$ HU with ⟨Hj, HU⟩
  icases (Budget.paid_seq _ _).1 $$ HU with ⟨Hw, Hex⟩
  imodintro
  unfold secondaryProg
  iapply wpHartAt_jump_paid $$ Hj
  iapply spin_wait_flagStored (L := 1) (by layer_lt) $$ Hr HI Hl Hres [Hw]
  · iapply (Budget.paid_call _).1 $$ Hw
  iintro %c'
  iapply spin_exit $$ Hres [Hex]
  · iapply (Budget.paid_call _).1 $$ Hex
  iapply wpHartAt_halted
  iintro #Hh
  iapply wpHartAt_halt_discharge (R := hartHalted (3 * g + 2) g .secondary)
    (guar_hartHalted_secHalts g)
    (fun _ ht => eraSpec_link_delete_secHalts ht)
    $$ Hr Hh Hk Hown Hkk HP

end Secondary

end Lantana.ToyMach.Budgeted
