/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.BaseLemmas

/-! # ToyMach: the rules at exact counts

The rules on `wpHartAt` and `wpDevAt`, for a proof that knows the counts of its thread.

* A fairness witness of an assumption the thread owns is allocated at its count
  (`wpHartAt_wit_alloc`, `wpDevAt_wit_alloc`), and an update may precede the weakest
  precondition (`wpHartAt_fupd`, `wpDevAt_fupd`).
* A step of a hart at an instruction that attempts nothing keeps the counts (`wpHartAt_lift`):
  `wpHartAt_send_acc`, `wpHartAt_reserve_acc`, `wpHartAt_release_acc`, `wpHartAt_jump`.
* A step that attempts an assumption, with a fairness witness of it allocated at its count: a
  load (`wpHartAt_load_wit_acc`; one more grant of `visible i t` for each store `t` up to the one
  read, `loadCounts`), a store (`wpHartAt_store_wit_acc`; one more grant of `progress i` when it
  is not blocked, `addGrant`) and the device's loop head (`wpDevAt_top_wit_acc`; one more grant
  of `arm i` when it takes the pop arm).  A refused attempt gives the witness a credit, and the
  counts do not change.

The rules take the fragment of the mirrors that the step changes under an update that may open
invariants, as the forms `_acc` of `ToyMach/Rules.lean`.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic (PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat}

/-! ## Witnesses and updates -/

/-- A fairness witness of an assumption `f` that thread `i` owns, allocated at its count. -/
theorem wpHartAt_wit_alloc {m : Prog} {f : Idx} (hf : f.owner = i) :
    (∀ k, Fair.wit k f (c f) -∗ wpHartAt γs g h i c m) ⊢@{IProp GF} wpHartAt γs g h i c m := by
  iintro H
  iunfold wpHartAt
  iintro #Hera Hc
  iapply mupd_lwp
  imod Fair.wit_alloc_of_countsOn ⊤ (S := fun f : Idx => f.owner = i) hf $$ Hc
    with ⟨%k, Hc, #Hw⟩
  imodintro
  ihave Hwp := H $$ %k Hw
  iunfold wpHartAt at Hwp
  iapply Hwp $$ Hera Hc

/-- A fairness witness of an assumption `f` that the device's thread `i` owns, allocated at its
count. -/
theorem wpDevAt_wit_alloc {d : DevProg} {f : Idx} (hf : f.owner = i) :
    (∀ k, Fair.wit k f (c f) -∗ wpDevAt γs g i c d) ⊢@{IProp GF} wpDevAt γs g i c d := by
  iintro H
  iunfold wpDevAt
  iintro #Hera Hc
  iapply mupd_lwp
  imod Fair.wit_alloc_of_countsOn ⊤ (S := fun f : Idx => f.owner = i) hf $$ Hc
    with ⟨%k, Hc, #Hw⟩
  imodintro
  ihave Hwp := H $$ %k Hw
  iunfold wpDevAt at Hwp
  iapply Hwp $$ Hera Hc

theorem wpHartAt_fupd {m : Prog} :
    (|={⊤}=> wpHartAt γs g h i c m) ⊢@{IProp GF} wpHartAt γs g h i c m := by
  iintro H
  iunfold wpHartAt
  iintro #Hera Hc
  iapply fupd_lwp
  imod H with H
  imodintro
  iunfold wpHartAt at H
  iapply H $$ Hera Hc

theorem wpDevAt_fupd {d : DevProg} :
    (|={⊤}=> wpDevAt γs g i c d) ⊢@{IProp GF} wpDevAt γs g i c d := by
  iintro H
  iunfold wpDevAt
  iintro #Hera Hc
  iapply fupd_lwp
  imod H with H
  imodintro
  iunfold wpDevAt at H
  iapply H $$ Hera Hc

/-! ## Steps that attempt nothing -/

/-- **A live hart at an instruction that attempts nothing**, at exact counts, in the shape of
`wpHart_lift`: the step keeps the counts. -/
theorem wpHartAt_lift {m : Prog} (hl : ∀ k, m ≠ .load k) (hs : ∀ v k, m ≠ .store v k) :
    (∀ μ, eraMirror γs μ ={⊤,∅}=∗
      ▷ ∀ m' μ', ⌜HartStep h m μ m' μ'⌝ -∗ £ 1 ={∅,⊤}=∗
        eraMirror γs μ' ∗ wpHartAt γs g h i c m')
    ⊢@{IProp GF} wpHartAt γs g h i c m := by
  iintro H
  iapply wpHartAt_lift_gen
  iintro %tp %σ %hi %_ Hμ
  imod H $$ %σ.m Hμ with H
  imodintro
  iintro %m' %μ' %hst
  imodintro
  iexists ∅, ∅
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro %mv %hmv - - Hc
  have hu := ungranted_hart (σ₁ := σ) hi hl hs { σ with m := μ' } (Expr.hart g h m') []
  rw [List.append_nil] at hu
  subst hmv
  rw [counts_eq_of_grantsOnly_false hu c]
  inext
  iintro Hcr
  imod H $$ %m' %μ' %hst Hcr with ⟨Hμ, Hw⟩
  imodintro
  iframe Hμ Hc Hw

/-- `send b` at exact counts, with the queue supplied under an update that may open
invariants. -/
theorem wpHartAt_send_acc {b : Nat} {k : Prog} :
    (|={⊤,∅}=> ▷ ∃ q, queueVar γs q ∗
      (£ 1 -∗ queueVar γs (q ++ [b]) ={∅,⊤}=∗ wpHartAt γs g h i c k))
      ⊢@{IProp GF} wpHartAt γs g h i c (.send b k) := by
  iintro H
  iapply wpHartAt_lift (m := .send b k) (fun _ => nofun) (fun _ _ => nofun)
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq'⟩
  imod H with H
  imodintro
  inext
  icases H with ⟨%q, Hq, K⟩
  iintro %m' %μ' %hs Hcr
  obtain ⟨rfl, rfl⟩ := HartStep.send_iff.1 hs
  imod queueVar_update _ _ _ (q ++ [b]) $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
  subst hq
  imod K $$ Hcr Hq with Hw
  imodintro
  iunfold eraMirror
  iframe Hs Hr Hq' Hw

/-- `reserve` at exact counts, with the reservation supplied under an update that may open
invariants. -/
theorem wpHartAt_reserve_acc {k : Prog} :
    (|={⊤,∅}=> ▷ ∃ r, resvVar γs r ∗
      (£ 1 -∗ resvVar γs (some h) ={∅,⊤}=∗ wpHartAt γs g h i c k))
      ⊢@{IProp GF} wpHartAt γs g h i c (.reserve k) := by
  iintro H
  iapply wpHartAt_lift (m := .reserve k) (fun _ => nofun) (fun _ _ => nofun)
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr', Hq⟩
  imod H with H
  imodintro
  inext
  icases H with ⟨%r, Hr, K⟩
  iintro %m' %μ' %hs Hcr
  obtain ⟨rfl, rfl⟩ := HartStep.reserve_iff.1 hs
  imod resvVar_update _ _ _ (some h) $$ Hr Hr' with ⟨-, Hr, Hr'⟩
  imod K $$ Hcr Hr with Hw
  imodintro
  iunfold eraMirror
  iframe Hs Hr' Hq Hw

/-- `release` at exact counts, with the reservation supplied under an update that may open
invariants. -/
theorem wpHartAt_release_acc {k : Prog} :
    (|={⊤,∅}=> ▷ ∃ r, resvVar γs r ∗
      (£ 1 -∗ resvVar γs none ={∅,⊤}=∗ wpHartAt γs g h i c k))
      ⊢@{IProp GF} wpHartAt γs g h i c (.release k) := by
  iintro H
  iapply wpHartAt_lift (m := .release k) (fun _ => nofun) (fun _ _ => nofun)
  iintro %μ Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr', Hq⟩
  imod H with H
  imodintro
  inext
  icases H with ⟨%r, Hr, K⟩
  iintro %m' %μ' %hs Hcr
  obtain ⟨rfl, rfl⟩ := HartStep.release_iff.1 hs
  imod resvVar_update _ _ _ none $$ Hr Hr' with ⟨-, Hr, Hr'⟩
  imod K $$ Hcr Hr with Hw
  imodintro
  iunfold eraMirror
  iframe Hs Hr' Hq Hw

/-- `jump l` at exact counts: the hart continues with the code at `l`. -/
theorem wpHartAt_jump {l : Label} :
    ▷ (£ 1 -∗ wpHartAt γs g h i c (code l)) ⊢@{IProp GF} wpHartAt γs g h i c (.jump l) := by
  iintro K
  iapply wpHartAt_lift (m := .jump l) (fun _ => nofun) (fun _ _ => nofun)
  iintro %μ Hμ
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro %m' %μ' %hs Hcr
  obtain ⟨rfl, rfl⟩ := HartStep.jump_iff.1 hs
  imod Hclose
  imodintro
  iframe Hμ
  iapply K $$ Hcr

/-! ## Steps that attempt an assumption -/

/-- **A load with a fairness witness** of `visible i t`, allocated at its count `e`, where store
`t` exists (a snapshot of the stores longer than `t`), with an update around the step that may
open invariants: the hart reads the value `v` of some store `t'` and gets a snapshot `l` of the
stores that holds it; the load grants `visible i t` (`t ≤ t'`), or it reads an older store and
the witness gets a credit.  The counts after the load are `loadCounts i t' c`, at which the count
of `visible i t` is unchanged after a stale load (`loadCounts_visible_of_lt`). -/
theorem wpHartAt_load_wit_acc {k : Nat → Prog} {t e : Nat} {l₀ : List Nat} {kw : FairWitId}
    (he : c (.visible i t) = e) (ht : t < l₀.length) :
    storesSnap γs l₀ ⊢@{IProp GF} Fair.wit kw (.visible i t) e -∗
      (|={⊤,∅}=> ▷ ∀ (l : List Nat) (t' v : Nat), ⌜l[t']? = some v⌝ -∗ storesSnap γs l -∗ £ 1 -∗
        (⌜t ≤ t'⌝ ∨ ⌜t' < t⌝ ∗ Fair.cred kw 1) ={∅,⊤}=∗
          wpHartAt γs g h i (loadCounts i t' c) (k v)) -∗
      wpHartAt γs g h i c (.load k) := by
  iintro #Hsn #Hw H
  iapply wpHartAt_lift_gen
  iintro %tp %σ %hi %hl Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  ihave %hpre := storesHalf_snap_prefix _ _ _ $$ Hs Hsn
  ihave #Hsn' := storesHalf_snap $$ Hs
  imod H with H
  imodintro
  iintro %m' %μ' %hst
  have hps : primStep (Expr.hart g h (.load k), σ) [] (Expr.hart g h m', { σ with m := μ' }, []) :=
    (primStep_hart_iff_of_live hl).2 ⟨rfl, rfl, m', μ', hst, rfl, rfl⟩
  obtain ⟨t', v, -, hv, rfl, rfl⟩ := HartStep.load_iff.1 hst
  imodintro
  iexists ∅, {kw}
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_singleton $$ Hw
  iintro %mv %hmv - HO Hc
  have hmoves : LoadMoves i t' σ.m.stores.length mv := by
    subst hmv
    simpa using loadMoves_move hi hl hps
  have ht' : t' < σ.m.stores.length := (List.getElem?_eq_some_iff.1 hv).1
  have hn : t < σ.m.stores.length := Nat.lt_of_lt_of_le ht hpre.length_le
  rw [hmoves.counts_eq ht' c]
  by_cases htt : t ≤ t'
  · inext
    iintro Hcr
    imod H $$ %σ.m.stores %t' %v %hv Hsn' Hcr [] with Hwp
    · ileft
      ipureintro
      exact htt
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq Hc Hwp
  · have hlt : t' < t := Nat.lt_of_not_le htt
    have hO := Fair.outcomes_singleton (GF := GF) mv kw (.visible i t) e
    rw [hmoves.visible_eq_drop t hn hlt] at hO
    ihave HO := hO $$ Hw HO
    icases Fair.countsOn_outcome_drop (S := fun f : Idx => f.owner = i) (f := .visible i t) rfl
      ((loadCounts_visible_of_lt hlt).trans he) kw $$ [Hc HO] with ⟨Hc, Hcr'⟩
    · iframe Hc HO
    inext
    iintro Hcr
    imod H $$ %σ.m.stores %t' %v %hv Hsn' Hcr [Hcr'] with Hwp
    · iright
      iframe Hcr'
      ipureintro
      exact hlt
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq Hc Hwp

/-- **A store with a fairness witness** of `progress i`, allocated at its count `e`, with the
stores supplied under an update that may open invariants: the store appends `v` and the hart
moves on, with one more grant of `progress i`; or, while the other hart holds the reservation,
it is blocked, stays at the store, and the witness gets a credit. -/
theorem wpHartAt_store_wit_acc {v : Nat} {k : Prog} {e : Nat} {kw : FairWitId}
    (he : c (.progress i) = e) :
    Fair.wit kw (.progress i) e ⊢@{IProp GF}
      (|={⊤,∅}=> ▷ ∃ l, storesHalf γs l ∗
        ((£ 1 -∗ storesHalf γs (l ++ [v]) ={∅,⊤}=∗
            wpHartAt γs g h i (addGrant (.progress i) c) k) ∧
          (£ 1 -∗ Fair.cred kw 1 -∗ storesHalf γs l ={∅,⊤}=∗
            wpHartAt γs g h i c (.store v k)))) -∗
      wpHartAt γs g h i c (.store v k) := by
  iintro #Hw H
  iapply wpHartAt_lift_gen
  iintro %tp %σ %hi %hl Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  imod H with H
  imodintro
  iintro %m' %μ' %hst
  have hps : primStep (Expr.hart g h (.store v k), σ) [] (Expr.hart g h m', { σ with m := μ' }, [])
    := (primStep_hart_iff_of_live hl).2 ⟨rfl, rfl, m', μ', hst, rfl, rfl⟩
  imodintro
  iexists ∅, {kw}
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_singleton $$ Hw
  iintro %mv %hmv - HO Hc
  have hmoves : StoreMoves i (σ.m.Blocked h) mv := by
    subst hmv
    simpa using storeMoves_move hi hl hps
  rcases HartStep.store_iff.1 hst with ⟨hb, rfl, rfl⟩ | ⟨hb, rfl, rfl⟩
  · rw [hmoves.counts_eq_of_not hb c]
    inext
    iintro Hcr
    icases H with ⟨%l, Hl, K⟩
    icases K with ⟨K, -⟩
    imod storesHalf_update _ _ _ [v] $$ Hl Hs with ⟨%hl', Hl, Hs⟩
    subst hl'
    imod K $$ Hcr Hl with Hwp
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq Hc Hwp
  · rw [hmoves.counts_eq_of hb c]
    have hO := Fair.outcomes_singleton (GF := GF) mv kw (.progress i) e
    rw [hmoves.progress_eq_drop hb] at hO
    ihave HO := hO $$ Hw HO
    icases Fair.countsOn_outcome_drop (S := fun f : Idx => f.owner = i) (f := .progress i) rfl he
      kw $$ [Hc HO] with ⟨Hc, Hcr'⟩
    · iframe Hc HO
    inext
    iintro Hcr
    icases H with ⟨%l, Hl, K⟩
    icases K with ⟨-, K⟩
    imod K $$ Hcr Hcr' Hl with Hwp
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq Hc Hwp

/-- **The device's loop head with a fairness witness** of `arm i`, allocated at its count `e`,
with an update around the step that may open invariants: the device takes its pop arm, with one
more grant of `arm i`; or it stays at its loop head, and the witness gets a credit. -/
theorem wpDevAt_top_wit_acc {e : Nat} {kw : FairWitId} (he : c (.arm i) = e) :
    Fair.wit kw (.arm i) e ⊢@{IProp GF}
      (|={⊤,∅}=> ▷ ((£ 1 ={∅,⊤}=∗ wpDevAt γs g i (addGrant (.arm i) c) .pop) ∧
        (£ 1 -∗ Fair.cred kw 1 ={∅,⊤}=∗ wpDevAt γs g i c .top))) -∗
      wpDevAt γs g i c .top := by
  iintro #Hw H
  iapply wpDevAt_lift_gen
  iintro %tp %σ %es %hi %hl %_ ⟨Hμ, He, Ho⟩
  imod H with H
  imodintro
  iintro %es' %d' %μ' %hst
  have hps : primStep (Expr.dev g .top, σ) es' (Expr.dev g d', { σ with m := μ' }, []) :=
    (primStep_dev_iff_of_live hl).2 ⟨rfl, d', μ', hst, rfl, rfl⟩
  obtain ⟨rfl, rfl, hd⟩ := DevStep.top_iff.1 hst
  imodintro
  iexists ∅, {kw}
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_singleton $$ Hw
  iintro %mv %hmv - HO Hc
  have hmoves : TopMoves i (Expr.dev g d' = .dev g .pop) mv := by
    subst hmv
    have h' := topMoves_move hi hl hps
    rw [List.append_nil] at h'
    exact h'
  rcases hd with rfl | rfl
  · have hp : ¬ (Expr.dev g .top = Expr.dev g .pop) := nofun
    rw [hmoves.counts_eq_of_not hp c]
    have hO := Fair.outcomes_singleton (GF := GF) mv kw (.arm i) e
    rw [hmoves.arm_eq_drop hp] at hO
    ihave HO := hO $$ Hw HO
    icases Fair.countsOn_outcome_drop (S := fun f : Idx => f.owner = i) (f := .arm i) rfl he
      kw $$ [Hc HO] with ⟨Hc, Hcr'⟩
    · iframe Hc HO
    inext
    iintro Hcr
    icases H with ⟨-, K⟩
    imod K $$ Hcr Hcr' with Hwp
    imodintro
    rw [List.append_nil]
    iframe Hμ He Ho Hc Hwp
  · rw [hmoves.counts_eq_of rfl c]
    inext
    iintro Hcr
    icases H with ⟨K, -⟩
    imod K $$ Hcr with Hwp
    imodintro
    rw [List.append_nil]
    iframe Hμ He Ho Hc Hwp

end Lantana.ToyMach
