/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.RulesAt
public import Lantana.ToyMach.Invariants

/-! # ToyMach: the secondary's wait for the flag

With the stores of its era frozen at `[0, 1]`, the secondary's loop reaches its exit
(`spin_wait_inv`, `spin_wait_gen`): each stale load gives a credit to a fairness witness of the
visibility of store `1`, whose package pays the three boundaries of the next lap.  `spin_exit` is
the way from the exit to the halt.  `spin_wait_obl` is the wait at a bill of one obligation, and
`spin_wait`, `spin_wait_alloc` are the wait at the empty bill.
See `docs/toymach.md`, §5 and §6. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.Measure

variable {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS]
  [ToyGS_gen GS] [TemporalInterp_gen Expr State Event PROP] {rh gh : lwp.Hyp_gen Expr Val PROP}

variable {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat} {B : OblIds}
  {cr : K} [Stored (resvContent (PROP := PROP) g γs) cr]
  {ch : K} [Stored (storesHalf (PROP := PROP) γs [0, 1]) ch]

/-- The secondary's `reserve` at exact counts and any bill, with the reservation in the era's
formula. -/
theorem wpHartAt_reserve_resvAlways {k : Prog} :
    resvAlways g γs ⊢@{PROP} wpHartAt γs g .secondary i c B k gh gh -∗
      wpHartAt γs g .secondary i c B (.reserve k) rh gh := by
  have hN := resvN_subset g
  iintro #Hres K
  iapply wpHartAt_reserve_acc
  iunfold resvAlways at Hres
  iinv Hres with Hr Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  iunfold resvContent at Hr
  icases Hr with ⟨#Hn, %r, Hr, -⟩
  iexists r
  iframe Hr
  iintro Hr
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · iunfold resvContent
    iframe Hn
    iexists _
    iframe Hr
    ipureintro
    exact nofun
  imodintro
  iexact K

/-- A hart's `release` at exact counts and any bill, with the reservation in the era's
formula. -/
theorem wpHartAt_release_resvAlways {h : HartId} {k : Prog} :
    resvAlways g γs ⊢@{PROP} wpHartAt γs g h i c B k gh gh -∗
      wpHartAt γs g h i c B (.release k) rh gh := by
  have hN := resvN_subset g
  iintro #Hres K
  iapply wpHartAt_release_acc
  iunfold resvAlways at Hres
  iinv Hres with Hr Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  iunfold resvContent at Hr
  icases Hr with ⟨#Hn, %r, Hr, -⟩
  iexists r
  iframe Hr
  iintro Hr
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · iunfold resvContent
    iframe Hn
    iexists _
    iframe Hr
    ipureintro
    exact nofun
  imodintro
  iexact K

/-- A store read through a snapshot that is a prefix of `[0, 1]`, at index `1` or later, is the
flag. -/
theorem eq_one_of_prefix {l : List Nat} {t v : Nat} (hpre : l <+: [0, 1]) (hv : l[t]? = some v)
    (ht : 1 ≤ t) : v = 1 := by
  have h := MonoList.prefix_getElem? hpre hv
  rcases t with _ | _ | t
  · exact absurd ht (Nat.lt_irrefl 0)
  · exact (Option.some.inj h).symm
  · simp at h

/-- **The secondary's way out of its loop**, at the bill `B`: it gives the reservation back and
jumps to its halt; the caller pays the two boundaries and owes the halted hart. -/
theorem spin_exit :
    resvAlways g γs ⊢@{PROP} lapFuels B 2 -∗ wpHartAt γs g .secondary i c B .halt gh gh -∗
      wpHartAt γs g .secondary i c B (.jump .spinExit) rh gh := by
  iintro #Hres Hlap Hhalt
  icases (lapFuels_succ B 1).1 $$ Hlap with ⟨Hf₁, Hlap⟩
  icases (lapFuels_succ B 0).1 $$ Hlap with ⟨Hf₂, -⟩
  iapply wpHartAt_jump $$ Hf₁
  simp only [code]
  iapply wpHartAt_release_resvAlways $$ Hres
  iapply wpHartAt_jump $$ Hf₂
  simp only [code]
  iexact Hhalt

/-- **The secondary's wait for the flag, with a snapshot of the stores** of era `g` at `[0, 1]`
and an invariant whose content `I` bounds the stores by `[0, 1]` (`hI`), at the bill `B`: on a
fairness witness `kw` of `visible i 1`, whose package `P` pays the three boundaries of a lap at
each credit (`hP`); by induction on the budget `α`. -/
theorem spin_wait_inv (N : Namespace) (I : PROP) {cI : K} [Stored I cI]
    (hI : ∀ l, I ⊢ storesSnap γs [0, 1] -∗ storesSnap γs l -∗ ⌜l <+: [0, 1]⌝)
    (P : OblMap (Layer × Measure)) (kw : FairWitId) (e : Nat)
    (hP : ([∗map] k ↦ lm ∈ P, Obl.fuel (PROP := PROP) k lm.1 lm.2) ⊢ |==> lapFuels B 3)
    (α : Fuel) :
    ∀ c : Idx → Nat, c (.visible i 1) = e →
      storesSnap γs [0, 1] ⊢@{PROP} inv N I -∗ resvAlways g γs -∗
        Fair.wit kw (.visible i 1) e -∗ Fair.fuels kw α P -∗ Obl.fuels B hartLarge -∗
        (∀ c', wpHartAt γs g .secondary i c' B (.jump .spinExit) gh gh) -∗
        wpHartAt γs g .secondary i c B (code .spin) rh gh := by
  have hN : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf generalizing rh with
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
    · obtain rfl := eq_one_of_prefix hpre hv htt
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
        icases (lapFuels_succ B 2).1 $$ Hlap with ⟨Hf₁, Hlap⟩
        icases (lapFuels_succ B 1).1 $$ Hlap with ⟨Hf₂, Hlap⟩
        icases (lapFuels_succ B 0).1 $$ Hlap with ⟨Hf₃, -⟩
        iapply wpHartAt_jump $$ Hf₁
        simp only [code]
        iapply wpHartAt_release_resvAlways $$ Hres
        iapply wpHartAt_jump $$ Hf₂
        iapply IH α₀ hlt _ ((loadCounts_visible_of_lt htt).trans he) $$ Hsn Hst Hres Hw Hfu Hf₃
          Hexit

/-- **The secondary's wait for the flag**, at the bill `B`, with the stores of era `g` frozen at
`[0, 1]` in an invariant: `spin_wait_inv` from the invariant alone. -/
theorem spin_wait_gen (N : Namespace) (α : Fuel) (P : OblMap (Layer × Measure))
    {kw : FairWitId} {e : Nat} (he : c (.visible i 1) = e)
    (hP : ([∗map] k ↦ lm ∈ P, Obl.fuel (PROP := PROP) k lm.1 lm.2) ⊢ |==> lapFuels B 3) :
    inv N (storesHalf γs [0, 1]) ⊢@{PROP} resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
      Fair.fuels kw α P -∗ Obl.fuels B hartLarge -∗
      (∀ c', wpHartAt γs g .secondary i c' B (.jump .spinExit) gh gh) -∗
      wpHartAt γs g .secondary i c B (code .spin) rh gh := by
  have hN : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro #Hst #Hres #Hw Hfu Hf Hexit
  iapply wpHartAt_fupd
  imod inv_acc hN $$ Hst with ⟨Hs, Hclose⟩
  ihave #Hsn := storesHalf_snap $$ Hs
  imod Hclose $$ Hs with -
  imodintro
  have hI : ∀ l, storesHalf γs [0, 1] ⊢@{PROP}
      storesSnap γs [0, 1] -∗ storesSnap γs l -∗ ⌜l <+: [0, 1]⌝ := fun l => by
    iintro Hs - #Hsl
    iapply storesHalf_snap_prefix _ _ _ $$ Hs Hsl
  iapply spin_wait_inv N _ hI P kw e hP α c he $$ Hsn Hst Hres Hw Hfu Hf Hexit

/-- **The secondary's wait for the flag**, at the empty bill: `spin_wait_gen` with any package,
to the halt. -/
theorem spin_wait (N : Namespace) (α : Fuel) (F : OblMap (Layer × Measure)) {kw : FairWitId}
    {e : Nat} (he : c (.visible i 1) = e) :
    inv N (storesHalf γs [0, 1]) ⊢@{PROP} resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
      Fair.fuels kw α F -∗ wpHartAt γs g .secondary i c ∅ (code .spin) rh gh := by
  iintro #Hst #Hres #Hw Hfu
  have hP : ([∗map] k ↦ lm ∈ F, Obl.fuel (PROP := PROP) k lm.1 lm.2) ⊢ |==> lapFuels ∅ 3 := by
    iintro -
    imodintro
    iapply lapFuels_empty
  iapply spin_wait_gen N α F he hP $$ Hst Hres Hw Hfu []
  · iapply Obl.fuels_empty
  iintro %c'
  iapply spin_exit $$ Hres []
  · iapply lapFuels_empty
  iapply wpHartAt_halt

omit [DecGS PROP K] [TemporalGS_gen Expr State Event Lv GS] [ToyGS_gen GS]
  [TemporalInterp_gen Expr State Event PROP] in
open Iris.Std in
/-- The package that carries one fuel `μ` of `k` pays `μ` of `k`. -/
theorem fuels_singleton_of_package {P : OblMap (Layer × Measure)} (k : OblId) (ℓ : Layer)
    (μ : Measure) (hP : P = (∅ : OblMap (Layer × Measure)).insert k (ℓ, μ)) :
    ([∗map] k' ↦ lm ∈ P, Obl.fuel (PROP := PROP) k' lm.1 lm.2) ⊢ Obl.fuels {k} μ := by
  rw [hP, OblMap.insert_eq]
  refine (BigSepM.bigSepM_insert (get?_empty k)).1.trans ?_
  unfold Obl.fuels
  iintro ⟨H, -⟩
  iapply BigSepS.bigSepS_singleton.mpr
  iexists ℓ
  iexact H

/-- **The wait of a secondary that owes one obligation** `k`: its bill is `{k}`, and the
witness's package is that of a lap of three instructions of `k` at its layer `ℓ`.  At the exit of
the loop the caller is handed the hart with the bill `{k}`. -/
theorem spin_wait_obl (N : Namespace) (α : Fuel) {kw : FairWitId} {e : Nat} {k : OblId}
    {ℓ : Layer} (he : c (.visible i 1) = e) :
    inv N (storesHalf γs [0, 1]) ⊢@{PROP} resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
      Fair.fuels kw α (lapPackage {k} ℓ 3) -∗ Obl.fuels {k} hartLarge -∗
      (∀ c', wpHartAt γs g .secondary i c' {k} (.jump .spinExit) gh gh) -∗
      wpHartAt γs g .secondary i c {k} (code .spin) rh gh :=
  spin_wait_gen N α _ he ((lapPackage_fuels {k} ℓ 3).trans BIUpdate.intro)

/-- The secondary's wait from its counts alone, at the empty bill: the witness of `visible i 1`
is allocated at its count, with an empty package. -/
theorem spin_wait_alloc (N : Namespace) :
    inv N (storesHalf γs [0, 1]) ⊢@{PROP} resvAlways g γs -∗
      wpHartAt γs g .secondary i c ∅ (code .spin) rh gh := by
  iintro #Hst #Hres
  iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) ⟨rfl, nofun⟩
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply spin_wait N α ∅ rfl $$ Hst Hres Hw Hfu

end Lantana.ToyMach
