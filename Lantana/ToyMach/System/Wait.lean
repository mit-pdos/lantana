/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.RulesAt
public import Lantana.ToyMach.System.Invariants

/-! # ToyMach: the secondary's wait for the flag

With the stores of its era frozen at `[0, 1]`, the secondary's loop reaches its exit: each stale
load gives a credit to a fairness witness of the visibility of store `1`, whose package pays the
three boundaries of the next lap. The stores are frozen by the invariant of a code at the level of
the signature. The wait is stated at a bill of one obligation (`spin_wait_obl`) and at the empty
bill (`spin_wait`).
See `docs/toymach.md`, §5.

## Main statements
`spin_exit`, `spin_wait_inv`, `spin_wait_exit`, `spin_wait`, `spin_wait_obl`, `spin_wait_alloc` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.Measure

variable {S : Sig} {G : S.Know} {rh gh : LConf S.Base S.GF Expr Val → S.iProp}
  {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat} {D : OblIds}

/-- The secondary's way out of its loop: it gives the reservation back and jumps to its halt; the
caller pays the two boundaries and owes the halted hart. -/
theorem spin_exit :
    resvAlways g γs ⊢ lapFuels D 2 -∗ S.wpHartAt G γs g .secondary i c D .halt gh gh -∗
      S.wpHartAt G γs g .secondary i c D (.jump .spinExit) rh gh := by
  iintro #Hres Hlap Hhalt
  icases (lapFuels_succ D 1).1 $$ Hlap with ⟨Hf₁, Hlap⟩
  icases (lapFuels_succ D 0).1 $$ Hlap with ⟨Hf₂, -⟩
  iapply wpHartAt_jump $$ Hf₁
  simp only [code]
  iapply wpHartAt_release_resvAlways $$ Hres
  iapply wpHartAt_jump $$ Hf₂
  simp only [code]
  iexact Hhalt

/-- The secondary's wait for the flag, on a fairness witness of `visible i 1` whose package pays a
lap at each credit; by induction on the witness's budget. The stores are frozen by the invariant
of a code `p` whose meaning bounds every snapshot by `[0, 1]`. -/
theorem spin_wait_inv (N : Namespace) (p : S.Code)
    (hI : ∀ l, p.pred G ⊢ storesSnap γs [0, 1] -∗ storesSnap γs l -∗ ⌜l <+: [0, 1]⌝)
    (P : OblMap (Layer × Measure)) (kw : FairWitId) (e : Nat)
    (hP : ([∗map] k ↦ lm ∈ P, (Obl.fuel k lm.1 lm.2 : S.iProp)) ⊢ |==> lapFuels D 3)
    (α : Fuel) :
    ∀ c : Idx → Nat, c (.visible i 1) = e →
      storesSnap γs [0, 1] ⊢ p.handle ↑N -∗ resvAlways g γs -∗
        Fair.wit kw (.visible i 1) e -∗ Fair.fuels kw α P -∗ Obl.fuels D hartLarge -∗
        (∀ c', S.wpHartAt G γs g .secondary i c' D (.jump .spinExit) gh gh) -∗
        S.wpHartAt G γs g .secondary i c D (code .spin) rh gh := by
  induction α using WellFounded.induction Ordinal.lt_wf generalizing rh with
  | h α IH =>
    intro c he
    iintro #Hsn #Hst #Hres #Hw Hfu Hf Hexit
    simp only [code]
    iapply wpHartAt_reserve_resvAlways $$ Hres
    iapply wpHartAt_jump $$ Hf
    simp only [code]
    iapply wpHartAt_load_wit_acc he (by decide : 1 < [0, 1].length) $$ Hsn Hw
    iinv Hst with Hs Hclose
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose'
    iintro %l %t' %v %hv #Hsl Hout
    ihave %hpre := hI l $$ Hs Hsn Hsl
    imod Hclose'
    imod Hclose $$ Hs with -
    icases Hout with (%htt | ⟨%htt, Hcr⟩)
    · obtain rfl := List.eq_one_of_prefix hpre hv htt
      imodintro
      rw [ite_eq_left rfl]
      iapply Hexit
    · imod Fair.fuels_decr kw α P $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
      imod hP $$ HP with Hlap
      imodintro
      by_cases hv1 : v = 1
      · rw [ite_eq_left hv1]
        iapply Hexit
      · rw [ite_eq_right hv1]
        icases (lapFuels_succ D 2).1 $$ Hlap with ⟨Hf₁, Hlap⟩
        icases (lapFuels_succ D 1).1 $$ Hlap with ⟨Hf₂, Hlap⟩
        icases (lapFuels_succ D 0).1 $$ Hlap with ⟨Hf₃, -⟩
        iapply wpHartAt_jump $$ Hf₁
        simp only [code]
        iapply wpHartAt_release_resvAlways $$ Hres
        iapply wpHartAt_jump $$ Hf₂
        iapply IH α₀ hlt _ ((loadCounts_visible_of_lt htt).trans he) $$ Hsn Hst Hres Hw Hfu Hf₃
          Hexit

/-- `spin_wait_inv` from the invariant that freezes the stores of the era at `[0, 1]` alone. -/
theorem spin_wait_exit (N : Namespace) (α : Fuel) (P : OblMap (Layer × Measure))
    {kw : FairWitId} {e : Nat} (he : c (.visible i 1) = e)
    (hP : ([∗map] k ↦ lm ∈ P, (Obl.fuel k lm.1 lm.2 : S.iProp)) ⊢ |==> lapFuels D 3) :
    (code(storesHalf γs [0, 1]) : S.Code).handle ↑N ⊢ resvAlways g γs -∗
      Fair.wit kw (.visible i 1) e -∗ Fair.fuels kw α P -∗ Obl.fuels D hartLarge -∗
      (∀ c', S.wpHartAt G γs g .secondary i c' D (.jump .spinExit) gh gh) -∗
      S.wpHartAt G γs g .secondary i c D (code .spin) rh gh := by
  iintro #Hst #Hres #Hw Hfu Hf Hexit
  iapply wpThreadAt_fupd
  iinv Hst with Hs Hclose
  ihave #Hsn := storesHalf_snap $$ Hs
  imod Hclose $$ Hs with -
  imodintro
  have hI : ∀ l, (code(storesHalf γs [0, 1]) : S.Code).pred G ⊢
      storesSnap γs [0, 1] -∗ storesSnap γs l -∗ ⌜l <+: [0, 1]⌝ := fun l => by
    iintro Hs - #Hsl
    iapply storesHalf_snap_prefix _ _ _ $$ Hs Hsl
  iapply spin_wait_inv N _ hI P kw e hP α c he $$ Hsn Hst Hres Hw Hfu Hf Hexit

/-- The wait at the empty bill, to the halt. -/
theorem spin_wait (N : Namespace) (α : Fuel) (F : OblMap (Layer × Measure)) {kw : FairWitId}
    {e : Nat} (he : c (.visible i 1) = e) :
    (code(storesHalf γs [0, 1]) : S.Code).handle ↑N ⊢ resvAlways g γs -∗
      Fair.wit kw (.visible i 1) e -∗ Fair.fuels kw α F -∗
      S.wpHartAt G γs g .secondary i c ∅ (code .spin) rh gh := by
  iintro #Hst #Hres #Hw Hfu
  have hP : ([∗map] k ↦ lm ∈ F, (Obl.fuel k lm.1 lm.2 : S.iProp)) ⊢ |==> lapFuels ∅ 3 := by
    iintro -
    imodintro
    iapply lapFuels_empty
  iapply spin_wait_exit N α F he hP $$ Hst Hres Hw Hfu []
  · iapply Obl.fuels_empty
  iintro %c'
  iapply spin_exit $$ Hres []
  · iapply lapFuels_empty
  iapply wpHartAt_halt

/-- The wait of a secondary that owes one obligation: the witness's package is a lap of three
instructions of it, and at the exit the caller gets the hart with that bill. -/
theorem spin_wait_obl (N : Namespace) (α : Fuel) {kw : FairWitId} {e : Nat} {k : OblId}
    {ℓ : Layer} (he : c (.visible i 1) = e) :
    (code(storesHalf γs [0, 1]) : S.Code).handle ↑N ⊢ resvAlways g γs -∗
      Fair.wit kw (.visible i 1) e -∗ Fair.fuels kw α (lapPackage {k} ℓ 3) -∗
      Obl.fuels {k} hartLarge -∗
      (∀ c', S.wpHartAt G γs g .secondary i c' {k} (.jump .spinExit) gh gh) -∗
      S.wpHartAt G γs g .secondary i c {k} (code .spin) rh gh :=
  spin_wait_exit N α _ he ((lapPackage_fuels {k} ℓ 3).trans BIUpdate.intro)

/-- The wait from the secondary's counts alone: the witness of `visible i 1` is allocated at its
count, with an empty package. -/
theorem spin_wait_alloc (N : Namespace) :
    (code(storesHalf γs [0, 1]) : S.Code).handle ↑N ⊢ resvAlways g γs -∗
      S.wpHartAt G γs g .secondary i c ∅ (code .spin) rh gh := by
  iintro #Hst #Hres
  iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) ⟨rfl, nofun⟩
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply spin_wait N α ∅ rfl $$ Hst Hres Hw Hfu

end Lantana.ToyMach
