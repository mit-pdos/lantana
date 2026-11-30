/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.RulesAt
public import Lantana.ToyMach.Invariants

/-! # ToyMach: the secondary's wait for the flag

With the stores of its era frozen at `[0, 1]`, in an invariant that holds their half, the
secondary's loop halts.  Each lap reserves, loads and releases, with the reservation in the era's
formula (`wpHartAt_reserve_resvAlways`, `wpHartAt_release_resvAlways`), and the load attempts the
visibility of store `1` with a fairness witness of it.  A fresh load reads `1` and the hart
halts; a stale load gives the witness a credit, which lowers the budget of the witness's
induction package.  The proof is an induction on that budget, not a Löb induction (`spin_wait`).
The budget and the package are parameters, so that a proof that owes obligations can deposit
their fuel in the package (`Fair.fuels_add`) and be paid at every lap.  A thread that holds only
its counts allocates the witness at its count, with an empty package (`spin_wait_alloc`).
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat}

theorem resvN_subset (g : Nat) : (↑(resvN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

/-- The secondary's `reserve` at exact counts, with the reservation in the era's formula. -/
theorem wpHartAt_reserve_resvAlways {k : Prog} :
    resvAlways g γs ⊢@{IProp GF} ▷ (£ 1 -∗ wpHartAt γs g .secondary i c k) -∗
      wpHartAt γs g .secondary i c (.reserve k) := by
  have hN := resvN_subset g
  iintro #Hres K
  iapply wpHartAt_reserve_acc
  iunfold resvAlways at Hres
  iinv Hres with Hr Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  inext
  iunfold resvContent at Hr
  icases Hr with ⟨#Hn, %r, Hr, -⟩
  iexists r
  iframe Hr
  iintro Hcr Hr
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · inext
    iunfold resvContent
    iframe Hn
    iexists _
    iframe Hr
    ipureintro
    exact nofun
  imodintro
  iapply K $$ Hcr

/-- A hart's `release` at exact counts, with the reservation in the era's formula. -/
theorem wpHartAt_release_resvAlways {h : HartId} {k : Prog} :
    resvAlways g γs ⊢@{IProp GF} ▷ (£ 1 -∗ wpHartAt γs g h i c k) -∗
      wpHartAt γs g h i c (.release k) := by
  have hN := resvN_subset g
  iintro #Hres K
  iapply wpHartAt_release_acc
  iunfold resvAlways at Hres
  iinv Hres with Hr Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  inext
  iunfold resvContent at Hr
  icases Hr with ⟨#Hn, %r, Hr, -⟩
  iexists r
  iframe Hr
  iintro Hcr Hr
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · inext
    iunfold resvContent
    iframe Hn
    iexists _
    iframe Hr
    ipureintro
    exact nofun
  imodintro
  iapply K $$ Hcr

/-- A store read through a snapshot that is a prefix of `[0, 1]`, at index `1` or later, is the
flag. -/
theorem eq_one_of_prefix {l : List Nat} {t v : Nat} (hpre : l <+: [0, 1]) (hv : l[t]? = some v)
    (ht : 1 ≤ t) : v = 1 := by
  have h := MonoList.prefix_getElem? hpre hv
  rcases t with _ | _ | t
  · exact absurd ht (Nat.lt_irrefl 0)
  · exact (Option.some.inj h).symm
  · simp at h

/-- The wait with a snapshot of the frozen stores, by induction on the budget `α`. -/
private theorem spin_wait_snap (N : Namespace) (F : OblMap (Layer × Measure)) (kw : FairWitId)
    (e : Nat) (α : Fuel) :
    ∀ c : Idx → Nat, c (.visible i 1) = e →
      storesSnap γs [0, 1] ⊢@{IProp GF} inv N (storesHalf γs [0, 1]) -∗ resvAlways g γs -∗
        Fair.wit kw (.visible i 1) e -∗ Fair.fuels kw α F -∗
        wpHartAt γs g .secondary i c (code .spin) := by
  have hN : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro c he
    iintro #Hsn #Hst #Hres #Hw Hfu
    simp only [code]
    iapply wpHartAt_reserve_resvAlways $$ Hres
    inext
    iintro -
    iapply wpHartAt_load_wit_acc he (by decide : 1 < [0, 1].length) $$ Hsn Hw
    iinv Hst with Hs Hclose
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose'
    inext
    iintro %l %t' %v %hv #Hsl - Hout
    ihave %hpre := storesHalf_snap_prefix _ _ _ $$ Hs Hsl
    imod Hclose'
    imod Hclose $$ [Hs] with -
    · inext
      iexact Hs
    icases Hout with (%htt | ⟨%htt, Hcr⟩)
    · obtain rfl := eq_one_of_prefix hpre hv htt
      imodintro
      iapply wpHartAt_release_resvAlways $$ Hres
      inext
      iintro -
      rw [ite_eq_left rfl]
      iapply wpHartAt_of_wpHart
      iapply wpHart_halt
    · imod Fair.fuels_decr kw α F $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, -⟩
      imodintro
      iapply wpHartAt_release_resvAlways $$ Hres
      inext
      iintro -
      by_cases hv1 : v = 1
      · rw [ite_eq_left hv1]
        iapply wpHartAt_of_wpHart
        iapply wpHart_halt
      · rw [ite_eq_right hv1]
        iapply wpHartAt_jump
        inext
        iintro -
        iapply IH α₀ hlt _ ((loadCounts_visible_of_lt htt).trans he) $$ Hsn Hst Hres Hw Hfu

/-- **The secondary's wait for the flag**: with the stores of era `g` frozen at `[0, 1]` in an
invariant and the reservation in the era's formula, the secondary at its loop, at thread `i` with
the counts `c`, halts.  It holds a fairness witness `kw` of `visible i 1` at its count `e` and
the witness's induction package at the budget `α`, which collects the fuels `F`; each stale load
spends a credit of the witness on the package, which pays those fuels. -/
theorem spin_wait (N : Namespace) (α : Fuel) (F : OblMap (Layer × Measure)) {kw : FairWitId}
    {e : Nat} (he : c (.visible i 1) = e) :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
      Fair.fuels kw α F -∗ wpHartAt γs g .secondary i c (code .spin) := by
  have hN : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro #Hst #Hres #Hw Hfu
  iapply wpHartAt_fupd
  imod inv_acc_timeless hN $$ Hst with ⟨Hs, Hclose⟩
  ihave #Hsn := storesHalf_snap $$ Hs
  imod Hclose $$ Hs with -
  imodintro
  iapply spin_wait_snap N F kw e α c he $$ Hsn Hst Hres Hw Hfu

/-- The secondary's wait from its counts alone: the witness of `visible i 1` is allocated at its
count, with an empty package. -/
theorem spin_wait_alloc (N : Namespace) :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗
      wpHartAt γs g .secondary i c (code .spin) := by
  iintro #Hst #Hres
  iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) rfl
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply spin_wait N α ∅ rfl $$ Hst Hres Hw Hfu

end Lantana.ToyMach
