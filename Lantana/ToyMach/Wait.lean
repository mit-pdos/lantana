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
induction package and pays out the fuels the package carries.  The proof is an induction on that
budget, not a Löb induction (`spin_wait_gen`).  `spin_wait_inv` is the same wait from a snapshot of
the stores at `[0, 1]`, with any invariant whose content bounds the stores by `[0, 1]` once they
begin with it.

The bill.  The reserve, the load and the release land below, so the ledger pays them; the jump
back to the loop is paid by a large unit of each obligation of the bill.  The package of the
witness carries those units (`Fair.fuels_add`), so the credit of each stale load refills what the
lap's jump spends.  `spin_wait_obl` is the wait of a secondary that owes one obligation `k`; at
the halt the caller is handed its counts and owes the halted hart with the bill `{k}`, which it
discharges.  `spin_wait` is the wait at the empty bill, with any package, and a thread that holds
only its counts allocates the witness at its count, with an empty package (`spin_wait_alloc`).
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.Measure

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat} {B : OblIds}

/-- The secondary's `reserve` at exact counts and any bill, with the reservation in the era's
formula. -/
theorem wpHartAt_reserve_resvAlways {k : Prog} :
    resvAlways g γs ⊢@{IProp GF} ▷ (£ 1 -∗ wpHartAt γs g .secondary i c B k) -∗
      wpHartAt γs g .secondary i c B (.reserve k) := by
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

/-- A hart's `release` at exact counts and any bill, with the reservation in the era's
formula. -/
theorem wpHartAt_release_resvAlways {h : HartId} {k : Prog} :
    resvAlways g γs ⊢@{IProp GF} ▷ (£ 1 -∗ wpHartAt γs g h i c B k) -∗
      wpHartAt γs g h i c B (.release k) := by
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

/-- **The secondary's wait for the flag, with a snapshot of the stores**: as `spin_wait_gen`, with
a snapshot of the stores of era `g` at `[0, 1]` and an invariant whose content `I` bounds the
stores by `[0, 1]` once they begin with it (`hI`), by induction on the budget `α`. -/
theorem spin_wait_inv (N : Namespace) (I : IProp GF)
    (hI : ∀ l, I ⊢ storesSnap γs [0, 1] -∗ storesSnap γs l -∗ ⌜l <+: [0, 1]⌝)
    (P : OblMap (Layer × Measure)) (kw : FairWitId) (e : Nat)
    (hP : ([∗map] k ↦ lm ∈ P, Obl.fuel (GF := GF) k lm.1 lm.2) ⊢ |==> Obl.fuels B ℵ)
    (α : Fuel) :
    ∀ c : Idx → Nat, c (.visible i 1) = e →
      storesSnap γs [0, 1] ⊢@{IProp GF} inv N I -∗ resvAlways g γs -∗
        Fair.wit kw (.visible i 1) e -∗ Fair.fuels kw α P -∗
        (∀ c', wpHartAt γs g .secondary i c' B .halt) -∗
        wpHartAt γs g .secondary i c B (code .spin) := by
  have hN : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro c he
    iintro #Hsn #Hst #Hres #Hw Hfu Hhalt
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
    ihave %hpre := hI l $$ Hs Hsn Hsl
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
      iapply Hhalt
    · imod Fair.fuels_decr kw α P $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
      imod hP $$ HP with Hf
      imodintro
      iapply wpHartAt_release_resvAlways $$ Hres
      inext
      iintro -
      by_cases hv1 : v = 1
      · rw [ite_eq_left hv1]
        iapply Hhalt
      · rw [ite_eq_right hv1]
        iapply wpHartAt_jump $$ Hf
        inext
        iintro -
        iapply IH α₀ hlt _ ((loadCounts_visible_of_lt htt).trans he) $$ Hsn Hst Hres Hw Hfu
          Hhalt

/-- **The secondary's wait for the flag**, at the bill `B`: with the stores of era `g` frozen at
`[0, 1]` in an invariant and the reservation in the era's formula, the secondary at its loop, at
thread `i` with the counts `c`, reaches its halt.  It holds a fairness witness `kw` of
`visible i 1` at its count `e` and the witness's induction package at the budget `α`, which
carries the fuels `P`; each stale load spends a credit of the witness on the package, whose fuels
pay a large unit of each obligation of `B` (`hP`) for the lap's jump.  At the halt the caller
owes the hart's weakest precondition at any counts. -/
theorem spin_wait_gen (N : Namespace) (α : Fuel) (P : OblMap (Layer × Measure))
    {kw : FairWitId} {e : Nat} (he : c (.visible i 1) = e)
    (hP : ([∗map] k ↦ lm ∈ P, Obl.fuel (GF := GF) k lm.1 lm.2) ⊢ |==> Obl.fuels B ℵ) :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
      Fair.fuels kw α P -∗ (∀ c', wpHartAt γs g .secondary i c' B .halt) -∗
      wpHartAt γs g .secondary i c B (code .spin) := by
  have hN : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro #Hst #Hres #Hw Hfu Hhalt
  iapply wpHartAt_fupd
  imod inv_acc_timeless hN $$ Hst with ⟨Hs, Hclose⟩
  ihave #Hsn := storesHalf_snap $$ Hs
  imod Hclose $$ Hs with -
  imodintro
  have hI : ∀ l, storesHalf γs [0, 1] ⊢@{IProp GF}
      storesSnap γs [0, 1] -∗ storesSnap γs l -∗ ⌜l <+: [0, 1]⌝ := fun l => by
    iintro Hs - #Hsl
    iapply storesHalf_snap_prefix _ _ _ $$ Hs Hsl
  iapply spin_wait_inv N _ hI P kw e hP α c he $$ Hsn Hst Hres Hw Hfu Hhalt

/-- **The secondary's wait for the flag**, at the empty bill: `spin_wait_gen` with any package,
and the halted hart. -/
theorem spin_wait (N : Namespace) (α : Fuel) (F : OblMap (Layer × Measure)) {kw : FairWitId}
    {e : Nat} (he : c (.visible i 1) = e) :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
      Fair.fuels kw α F -∗ wpHartAt γs g .secondary i c ∅ (code .spin) := by
  iintro #Hst #Hres #Hw Hfu
  have hP : ([∗map] k ↦ lm ∈ F, Obl.fuel (GF := GF) k lm.1 lm.2) ⊢ |==> Obl.fuels ∅ ℵ := by
    iintro -
    imodintro
    iapply Obl.fuels_empty
  iapply spin_wait_gen N α F he hP $$ Hst Hres Hw Hfu
  iintro %c'
  iapply wpHartAt_halt

omit [TemporalGS Expr State Event GF] [ToyGS GF] [TemporalInterp Expr State Event GF] in
open Iris.Std in
/-- The package that carries one fuel `μ` of `k` pays `μ` of `k`. -/
theorem fuels_singleton_of_package {P : OblMap (Layer × Measure)} (k : OblId) (ℓ : Layer)
    (μ : Measure) (hP : P = (∅ : OblMap (Layer × Measure)).insert k (ℓ, μ)) :
    ([∗map] k' ↦ lm ∈ P, Obl.fuel (GF := GF) k' lm.1 lm.2) ⊢ Obl.fuels {k} μ := by
  rw [hP, OblMap.insert_eq]
  refine (BigSepM.bigSepM_insert (get?_empty k)).1.trans ?_
  unfold Obl.fuels
  iintro ⟨H, -⟩
  iapply BigSepS.bigSepS_singleton.mpr
  iexists ℓ
  iexact H

/-- **The wait of a secondary that owes one obligation** `k`: its bill is `{k}`, and the
witness's package carries a large unit of `k` at its layer `ℓ`, collected with
`Fair.fuels_add`.  Each stale load's credit pays out that unit, which pays the lap's jump.  At
the halt the caller is handed the hart with the bill `{k}`. -/
theorem spin_wait_obl (N : Namespace) (α : Fuel) {kw : FairWitId} {e : Nat} {k : OblId}
    {ℓ : Layer} (he : c (.visible i 1) = e) :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
      Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (ℓ, ℵ)) -∗
      (∀ c', wpHartAt γs g .secondary i c' {k} .halt) -∗
      wpHartAt γs g .secondary i c {k} (code .spin) :=
  spin_wait_gen N α _ he ((fuels_singleton_of_package k ℓ ℵ rfl).trans BIUpdate.intro)

/-- The secondary's wait from its counts alone, at the empty bill: the witness of `visible i 1`
is allocated at its count, with an empty package. -/
theorem spin_wait_alloc (N : Namespace) :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗
      wpHartAt γs g .secondary i c ∅ (code .spin) := by
  iintro #Hst #Hres
  iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) rfl
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply spin_wait N α ∅ rfl $$ Hst Hres Hw Hfu

end Lantana.ToyMach
