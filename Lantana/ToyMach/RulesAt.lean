/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Rules

/-! # ToyMach: the rules at exact counts and a bill

The rules on `wpHartAt` and `wpDevAt`, for a proof that knows the counts of its thread and its
bill `B`.

* A fairness witness of an assumption the thread owns is allocated at its count
  (`wpHartAt_wit_alloc`, `wpDevAt_wit_alloc`), an update may precede the weakest
  precondition (`wpHartAt_fupd`, `wpDevAt_fupd`, `wpHartAt_mupd`, `wpDevAt_mupd`), and a
  thread's proof may use the era's certificate (`wpHartAt_isEra`, `wpDevAt_isEra`).
* A step of a hart at an instruction that attempts nothing keeps the counts (`wpHartAt_lift`);
  it is paid by the ledger when every step of the instruction lands below it, and otherwise by a
  large unit of each obligation of the bill, `Obl.fuels B hartLarge`: `wpHartAt_send_acc`,
  `wpHartAt_reserve_acc`, `wpHartAt_release_acc` ask no fuel, `wpHartAt_jump` asks the large
  units.  A halted hart has the empty bill (`wpHartAt_halt`).
* A step that attempts an assumption, with a fairness witness of it allocated at its count: a
  load (`wpHartAt_load_wit_acc`, no fuel; one more grant of `visible i t` for each store `t` up
  to the one read, `loadCounts`), a store (`wpHartAt_store_wit_acc`; one more grant of
  `progress i` when it is not blocked, `addGrant`) and the device's loop head
  (`wpDevAt_top_wit_acc`; one more grant of `arm i` when it takes the pop arm).  A refused
  attempt gives the witness a credit, and the counts do not change.  The store and the loop head
  take their payment, a large unit of each obligation, before the step: a blocked store or an
  idle loop head spends it, and the credit can buy it back from the witness's package
  (`Fair.fuels_decr`); a store that moves on and a loop head that takes its pop arm give it
  back.
* A load that observes obligation witnesses (`wpHartAt_load_obl_acc`, no fuel): each gets a
  credit or is discharged, and the counts are `loadCounts i t' c`.
* The device's pop arm asks a large unit of each obligation (`wpDevAt_pop_acc`).  Its form with a
  model update after the step (`wpDevAt_pop_acc_mupd`) lets the caller's update find the era
  over, which a live step refutes, and gives the caller the half of the record of the bill, to
  prove the loop head at a bill of its choice.

The rules take the fragment of the mirrors that the step changes under an update that may open
invariants, as the forms `_acc` of `ToyMach/Rules.lean`.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.Measure
open Iris.ProgramLogic (PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat} {B : OblIds}

/-! ## Witnesses and updates -/

/-- A fairness witness of an assumption `f` that thread `i` owns, allocated at its count. -/
theorem wpHartAt_wit_alloc {m : Prog} {f : Idx} (hf : f.owner = i) :
    (∀ k, Fair.wit k f (c f) -∗ wpHartAt γs g h i c B m) ⊢@{IProp GF}
      wpHartAt γs g h i c B m := by
  iintro H
  iunfold wpHartAt
  iintro #Hera Hc Hb
  iapply mupd_lwp
  imod Fair.wit_alloc_of_countsOn ⊤ (S := fun f : Idx => f.owner = i) hf $$ Hc
    with ⟨%k, Hc, #Hw⟩
  imodintro
  ihave Hwp := H $$ %k Hw
  iunfold wpHartAt at Hwp
  iapply Hwp $$ Hera Hc Hb

/-- A fairness witness of an assumption `f` that the device's thread `i` owns, allocated at its
count. -/
theorem wpDevAt_wit_alloc {d : DevProg} {f : Idx} (hf : f.owner = i) :
    (∀ k, Fair.wit k f (c f) -∗ wpDevAt γs g i c B d) ⊢@{IProp GF} wpDevAt γs g i c B d := by
  iintro H
  iunfold wpDevAt
  iintro #Hera Hc Hb
  iapply mupd_lwp
  imod Fair.wit_alloc_of_countsOn ⊤ (S := fun f : Idx => f.owner = i) hf $$ Hc
    with ⟨%k, Hc, #Hw⟩
  imodintro
  ihave Hwp := H $$ %k Hw
  iunfold wpDevAt at Hwp
  iapply Hwp $$ Hera Hc Hb

/-- The era's certificate, for the weakest precondition of its hart. -/
theorem wpHartAt_isEra {m : Prog} :
    (isEra g γs -∗ wpHartAt γs g h i c B m) ⊢@{IProp GF} wpHartAt γs g h i c B m := by
  iintro H
  iunfold wpHartAt
  iintro #Hera Hc Hb
  ihave Hwp := H $$ Hera
  iunfold wpHartAt at Hwp
  iapply Hwp $$ Hera Hc Hb

/-- The era's certificate, for the weakest precondition of its device. -/
theorem wpDevAt_isEra {d : DevProg} :
    (isEra g γs -∗ wpDevAt γs g i c B d) ⊢@{IProp GF} wpDevAt γs g i c B d := by
  iintro H
  iunfold wpDevAt
  iintro #Hera Hc Hb
  ihave Hwp := H $$ Hera
  iunfold wpDevAt at Hwp
  iapply Hwp $$ Hera Hc Hb

theorem wpHartAt_fupd {m : Prog} :
    (|={⊤}=> wpHartAt γs g h i c B m) ⊢@{IProp GF} wpHartAt γs g h i c B m := by
  iintro H
  iunfold wpHartAt
  iintro #Hera Hc Hb
  iapply fupd_lwp
  imod H with H
  imodintro
  iunfold wpHartAt at H
  iapply H $$ Hera Hc Hb

theorem wpDevAt_fupd {d : DevProg} :
    (|={⊤}=> wpDevAt γs g i c B d) ⊢@{IProp GF} wpDevAt γs g i c B d := by
  iintro H
  iunfold wpDevAt
  iintro #Hera Hc Hb
  iapply fupd_lwp
  imod H with H
  imodintro
  iunfold wpDevAt at H
  iapply H $$ Hera Hc Hb

theorem wpHartAt_mupd {m : Prog} :
    (|={⊤}=>m wpHartAt γs g h i c B m) ⊢@{IProp GF} wpHartAt γs g h i c B m := by
  iintro H
  iunfold wpHartAt
  iintro #Hera Hc Hb
  iapply mupd_lwp
  iapply mupd_wand $$ [Hc Hb] H
  iintro H
  iunfold wpHartAt at H
  iapply H $$ Hera Hc Hb

theorem wpDevAt_mupd {d : DevProg} :
    (|={⊤}=>m wpDevAt γs g i c B d) ⊢@{IProp GF} wpDevAt γs g i c B d := by
  iintro H
  iunfold wpDevAt
  iintro #Hera Hc Hb
  iapply mupd_lwp
  iapply mupd_wand $$ [Hc Hb] H
  iintro H
  iunfold wpDevAt at H
  iapply H $$ Hera Hc Hb

/-! ## Steps that attempt nothing -/

/-- **A live hart at an instruction that attempts nothing**, at exact counts and the bill `B`, in
the shape of `wpHart_lift`: the step keeps the counts; it is paid by the ledger if every step of
`m` lands below `m`, and otherwise by a large unit of each obligation of `B`. -/
theorem wpHartAt_lift {m : Prog} (hl : ∀ k, m ≠ .load k) (hs : ∀ v k, m ≠ .store v k) :
    (⌜∀ μ m' μ', HartStep h m μ m' μ' → Prog.Below m' m⌝ ∨ Obl.fuels B hartLarge) ⊢@{IProp GF}
      (∀ μ, eraMirror γs μ ={⊤,∅}=∗
        ▷ ∀ m' μ', ⌜HartStep h m μ m' μ'⌝ -∗ £ 1 ={∅,⊤}=∗
          eraMirror γs μ' ∗ wpHartAt γs g h i c B m') -∗
      wpHartAt γs g h i c B m := by
  iintro Hpay H
  iapply wpHartAt_lift_gen
  iintro %tp %σ %hi %_ Hμ
  imod H $$ %σ.m Hμ with H
  imodintro
  iintro %m' %μ' %hst
  imodintro
  isplitl [Hpay]
  · icases Hpay with (%hb | Hf)
    · ileft
      ipureintro
      exact hb _ _ _ hst
    · iright
      iexact Hf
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

/-- `send b` at exact counts and any bill, with the queue supplied under an update that may open
invariants; the ledger pays. -/
theorem wpHartAt_send_acc {b : Nat} {k : Prog} :
    (|={⊤,∅}=> ▷ ∃ q, queueVar γs q ∗
      (£ 1 -∗ queueVar γs (q ++ [b]) ={∅,⊤}=∗ wpHartAt γs g h i c B k))
      ⊢@{IProp GF} wpHartAt γs g h i c B (.send b k) := by
  iintro H
  iapply wpHartAt_lift (m := .send b k) (fun _ => nofun) (fun _ _ => nofun) $$ []
  · ileft
    ipureintro
    intro _ _ _ hs
    obtain ⟨rfl, -⟩ := HartStep.send_iff.1 hs
    exact .send _ _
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

/-- `reserve` at exact counts and any bill, with the reservation supplied under an update that
may open invariants; the ledger pays. -/
theorem wpHartAt_reserve_acc {k : Prog} :
    (|={⊤,∅}=> ▷ ∃ r, resvVar γs r ∗
      (£ 1 -∗ resvVar γs (some h) ={∅,⊤}=∗ wpHartAt γs g h i c B k))
      ⊢@{IProp GF} wpHartAt γs g h i c B (.reserve k) := by
  iintro H
  iapply wpHartAt_lift (m := .reserve k) (fun _ => nofun) (fun _ _ => nofun) $$ []
  · ileft
    ipureintro
    intro _ _ _ hs
    obtain ⟨rfl, -⟩ := HartStep.reserve_iff.1 hs
    exact .reserve _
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

/-- `release` at exact counts and any bill, with the reservation supplied under an update that
may open invariants; the ledger pays. -/
theorem wpHartAt_release_acc {k : Prog} :
    (|={⊤,∅}=> ▷ ∃ r, resvVar γs r ∗
      (£ 1 -∗ resvVar γs none ={∅,⊤}=∗ wpHartAt γs g h i c B k))
      ⊢@{IProp GF} wpHartAt γs g h i c B (.release k) := by
  iintro H
  iapply wpHartAt_lift (m := .release k) (fun _ => nofun) (fun _ _ => nofun) $$ []
  · ileft
    ipureintro
    intro _ _ _ hs
    obtain ⟨rfl, -⟩ := HartStep.release_iff.1 hs
    exact .release _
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

/-- `jump l` at exact counts and the bill `B`: the hart continues with the code at `l`, paid by a
large unit of each obligation of `B`, which also refills the ledger at the rank of that code. -/
theorem wpHartAt_jump {l : Label} :
    Obl.fuels B hartLarge ⊢@{IProp GF} ▷ (£ 1 -∗ wpHartAt γs g h i c B (code l)) -∗
      wpHartAt γs g h i c B (.jump l) := by
  iintro Hf K
  iapply wpHartAt_lift (m := .jump l) (fun _ => nofun) (fun _ _ => nofun) $$ [Hf]
  · iright
    iexact Hf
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

/-- `halt` at exact counts: a halted hart, with the empty bill, loops in place for ever. -/
theorem wpHartAt_halt : ⊢@{IProp GF} wpHartAt γs g h i c ∅ .halt :=
  wpHart_halt.trans (wpHartAt_of_wpHart i c)

/-! ## Steps that attempt an assumption -/

/-- **A load with a fairness witness** of `visible i t`, allocated at its count `e`, where store
`t` exists (a snapshot of the stores longer than `t`), with an update around the step that may
open invariants: the hart reads the value `v` of some store `t'` and gets a snapshot `l` of the
stores that holds it; the load grants `visible i t` (`t ≤ t'`), or it reads an older store and
the witness gets a credit.  The counts after the load are `loadCounts i t' c`, at which the count
of `visible i t` is unchanged after a stale load (`loadCounts_visible_of_lt`).  The ledger pays. -/
theorem wpHartAt_load_wit_acc {k : Nat → Prog} {t e : Nat} {l₀ : List Nat} {kw : FairWitId}
    (he : c (.visible i t) = e) (ht : t < l₀.length) :
    storesSnap γs l₀ ⊢@{IProp GF} Fair.wit kw (.visible i t) e -∗
      (|={⊤,∅}=> ▷ ∀ (l : List Nat) (t' v : Nat), ⌜l[t']? = some v⌝ -∗ storesSnap γs l -∗ £ 1 -∗
        (⌜t ≤ t'⌝ ∨ ⌜t' < t⌝ ∗ Fair.cred kw 1) ={∅,⊤}=∗
          wpHartAt γs g h i (loadCounts i t' c) B (k v)) -∗
      wpHartAt γs g h i c B (.load k) := by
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
  isplitr
  · ileft
    ipureintro
    exact .load k v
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

/-- **A load that observes obligation witnesses** `R`, with an update around the step that may
open invariants: the hart reads the value `v` of some store `t'` and gets a snapshot `l` of the
stores that holds it, and each witness of `R` gets a credit or is discharged.  The counts after
the load are `loadCounts i t' c`.  The ledger pays. -/
theorem wpHartAt_load_obl_acc {k : Nat → Prog} {R : OblIds} :
    Wit.layers R ⊢@{IProp GF}
      (|={⊤,∅}=> ▷ ∀ (l : List Nat) (t' v : Nat), ⌜l[t']? = some v⌝ -∗ storesSnap γs l -∗ £ 1 -∗
        Wit.creds R ={∅,⊤}=∗ wpHartAt γs g h i (loadCounts i t' c) B (k v)) -∗
      wpHartAt γs g h i c B (.load k) := by
  iintro HR H
  iapply wpHartAt_lift_gen
  iintro %tp %σ %hi %hl Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  ihave #Hsn' := storesHalf_snap $$ Hs
  imod H with H
  imodintro
  iintro %m' %μ' %hst
  have hps : primStep (Expr.hart g h (.load k), σ) [] (Expr.hart g h m', { σ with m := μ' }, []) :=
    (primStep_hart_iff_of_live hl).2 ⟨rfl, rfl, m', μ', hst, rfl, rfl⟩
  obtain ⟨t', v, -, hv, rfl, rfl⟩ := HartStep.load_iff.1 hst
  imodintro
  isplitr
  · ileft
    ipureintro
    exact .load k v
  iexists R, ∅
  iframe HR
  isplitr
  · iapply Fair.witnesses_empty
  iintro %mv %hmv HW - Hc
  have hmoves : LoadMoves i t' σ.m.stores.length mv := by
    subst hmv
    simpa using loadMoves_move hi hl hps
  have ht' : t' < σ.m.stores.length := (List.getElem?_eq_some_iff.1 hv).1
  rw [hmoves.counts_eq ht' c]
  inext
  iintro Hcr
  imod H $$ %σ.m.stores %t' %v %hv Hsn' Hcr HW with Hwp
  imodintro
  iunfold eraMirror
  iframe Hs Hr Hq Hc Hwp

/-- **A store with a fairness witness** of `progress i`, allocated at its count `e`, with a large
unit of each obligation of the bill `B` as its payment and the stores supplied under an update
that may open invariants: the store appends `v` and the hart moves on, with one more grant of
`progress i`, paid by the ledger, and the payment comes back; or, while the other hart holds the
reservation, it is blocked, stays at the store, spends the payment, and the witness gets a
credit. -/
theorem wpHartAt_store_wit_acc {v : Nat} {k : Prog} {e : Nat} {kw : FairWitId}
    (he : c (.progress i) = e) :
    Fair.wit kw (.progress i) e ⊢@{IProp GF} Obl.fuels B hartLarge -∗
      (|={⊤,∅}=> ▷ ∃ l, storesHalf γs l ∗
        ((£ 1 -∗ storesHalf γs (l ++ [v]) -∗ Obl.fuels B hartLarge ={∅,⊤}=∗
            wpHartAt γs g h i (addGrant (.progress i) c) B k) ∧
          (£ 1 -∗ Fair.cred kw 1 -∗ storesHalf γs l ={∅,⊤}=∗
            wpHartAt γs g h i c B (.store v k)))) -∗
      wpHartAt γs g h i c B (.store v k) := by
  iintro #Hw Hf H
  iapply wpHartAt_lift_gen
  iintro %tp %σ %hi %hl Hμ
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  imod H with H
  imodintro
  iintro %m' %μ' %hst
  have hps : primStep (Expr.hart g h (.store v k), σ) [] (Expr.hart g h m', { σ with m := μ' }, [])
    := (primStep_hart_iff_of_live hl).2 ⟨rfl, rfl, m', μ', hst, rfl, rfl⟩
  have hmoves (mv) (hmv : mv = Fairness.Assumptions.move (Idx := Idx) (tp, σ)
      (tp.set i (Expr.hart g h m'), { σ with m := μ' })) : StoreMoves i (σ.m.Blocked h) mv := by
    subst hmv
    simpa using storeMoves_move hi hl hps
  rcases HartStep.store_iff.1 hst with ⟨hb, rfl, rfl⟩ | ⟨hb, rfl, rfl⟩
  · imodintro
    isplitr
    · ileft
      ipureintro
      exact .store _ _
    iexists ∅, {kw}
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_singleton $$ Hw
    iintro %mv %hmv - - Hc
    rw [(hmoves mv hmv).counts_eq_of_not hb c]
    inext
    iintro Hcr
    icases H with ⟨%l, Hl, K⟩
    icases K with ⟨K, -⟩
    imod storesHalf_update _ _ _ [v] $$ Hl Hs with ⟨%hl', Hl, Hs⟩
    subst hl'
    imod K $$ Hcr Hl Hf with Hwp
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq Hc Hwp
  · imodintro
    isplitl [Hf]
    · iright
      iexact Hf
    iexists ∅, {kw}
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_singleton $$ Hw
    iintro %mv %hmv - HO Hc
    have hm := hmoves mv hmv
    rw [hm.counts_eq_of hb c]
    have hO := Fair.outcomes_singleton (GF := GF) mv kw (.progress i) e
    rw [hm.progress_eq_drop hb] at hO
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
with a large unit of each obligation of the bill `B` as its payment and an update around the step
that may open invariants: the device takes its pop arm, with one more grant of `arm i`, paid by
the ledger, and the payment comes back; or it stays at its loop head, spends the payment, and the
witness gets a credit. -/
theorem wpDevAt_top_wit_acc {e : Nat} {kw : FairWitId} (he : c (.arm i) = e) :
    Fair.wit kw (.arm i) e ⊢@{IProp GF} Obl.fuels B ℵ -∗
      (|={⊤,∅}=> ▷ ((£ 1 -∗ Obl.fuels B ℵ ={∅,⊤}=∗ wpDevAt γs g i (addGrant (.arm i) c) B .pop) ∧
        (£ 1 -∗ Fair.cred kw 1 ={∅,⊤}=∗ wpDevAt γs g i c B .top))) -∗
      wpDevAt γs g i c B .top := by
  iintro #Hw Hf H
  iapply wpDevAt_lift_gen
  iintro %tp %σ %es %hi %hl %_ ⟨Hμ, He, Ho⟩
  imod H with H
  imodintro
  iintro %es' %d' %μ' %hst
  have hps : primStep (Expr.dev g .top, σ) es' (Expr.dev g d', { σ with m := μ' }, []) :=
    (primStep_dev_iff_of_live hl).2 ⟨rfl, d', μ', hst, rfl, rfl⟩
  have hmoves (mv) (hmv : mv = Fairness.Assumptions.move (Idx := Idx) (tp, σ)
      (tp.set i (Expr.dev g d'), { σ with m := μ' })) :
      TopMoves i (Expr.dev g d' = .dev g .pop) mv := by
    subst hmv
    have h' := topMoves_move hi hl hps
    rw [List.append_nil] at h'
    exact h'
  obtain ⟨rfl, rfl, hd⟩ := DevStep.top_iff.1 hst
  rcases hd with rfl | rfl
  · imodintro
    isplitl [Hf]
    · iright
      iexact Hf
    iexists ∅, {kw}
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_singleton $$ Hw
    iintro %mv %hmv - HO Hc
    have hm := hmoves mv hmv
    have hp : ¬ (Expr.dev g .top = Expr.dev g .pop) := nofun
    rw [hm.counts_eq_of_not hp c]
    have hO := Fair.outcomes_singleton (GF := GF) mv kw (.arm i) e
    rw [hm.arm_eq_drop hp] at hO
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
  · imodintro
    isplitr
    · ileft
      ipureintro
      exact .pop
    iexists ∅, {kw}
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_singleton $$ Hw
    iintro %mv %hmv - - Hc
    rw [(hmoves mv hmv).counts_eq_of rfl c]
    inext
    iintro Hcr
    icases H with ⟨K, -⟩
    imod K $$ Hcr Hf with Hwp
    imodintro
    rw [List.append_nil]
    iframe Hμ He Ho Hc Hwp

/-- **The device's pop arm**, at exact counts and the bill `B`, paid by a large unit of each
obligation of `B`, with the queue, the era's bytes and the events supplied under an update that
may open invariants, as `wpDev_pop_acc`; the step keeps the counts. -/
theorem wpDevAt_pop_acc :
    Obl.fuels B ℵ ⊢@{IProp GF}
      (|={⊤,∅}=> ▷ ∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
        (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ £ 1 -∗ queueVar γs q.tail -∗
          outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) ={∅,⊤}=∗
            wpDevAt γs g i c B .top)) -∗
      wpDevAt γs g i c B .pop := by
  iintro Hf H
  iapply wpDevAt_lift_gen
  iintro %tp %σ %es₀ %hi %hl %heras ⟨Hμ, He', Hb'⟩
  iunfold eraMirror at Hμ
  icases Hμ with ⟨Hs, Hr, Hq'⟩
  imod H with H
  imodintro
  iintro %es' %d' %μ' %hst
  imodintro
  isplitl [Hf]
  · iright
    iexact Hf
  iexists ∅, ∅
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro %mv %hmv - - Hc
  have hu := ungranted_dev_pop (σ₁ := σ) hi { σ with m := μ' } (Expr.dev g d') []
  rw [List.append_nil] at hu
  subst hmv
  rw [counts_eq_of_grantsOnly_false hu c]
  inext
  iintro Hcr
  icases H with ⟨%q, %bs, %es, Hq, Hb, He, K⟩
  obtain ⟨rfl, hpop⟩ := DevStep.pop_iff.1 hst
  rcases hpop with ⟨b, q₀, hq₀, rfl, rfl⟩ | ⟨hq₀, rfl, rfl⟩
  · imod queueVar_update _ _ _ q₀ $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
    imod eventsVar_update _ _ (es₀ ++ [.byteOut b]) $$ He He' with ⟨%he, He, He'⟩
    imod outVar_update _ _ _ [b] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
    subst he hb
    obtain rfl : q = b :: q₀ := hq.trans hq₀
    simp only [popEvents, List.tail_cons, List.take_succ_cons, List.take_zero,
      openBytes_append_byteOut]
    imod K $$ %⟨heras, trivial⟩ Hcr Hq Hb He with Hw
    imodintro
    iunfold eraMirror
    iframe Hs Hr Hq' He' Hb' Hc Hw
  · imod queueVar_update _ _ _ [] $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
    imod eventsVar_update _ _ es₀ $$ He He' with ⟨%he, He, He'⟩
    imod outVar_update _ _ _ [] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
    subst he hb
    obtain rfl : q = [] := hq.trans hq₀
    simp only [popEvents, List.tail_nil, List.take_nil, List.append_nil]
    imod K $$ %⟨heras, trivial⟩ Hcr Hq Hb He with Hw
    imodintro
    iunfold eraMirror
    rw [hq₀]
    iframe Hs Hr Hq' He' Hb' Hc Hw

/-- **The device's pop arm, with a model update after the step**, at exact counts and the bill
`B`, paid by a large unit of each obligation of `B`: the caller's update supplies the queue, the
era's bytes and the events, as `wpDevAt_pop_acc`, or finds the era over, which a live step
refutes; after the step the caller, given the half of the record of the bill, proves the loop head
at a bill of its choice in a model update.  The step keeps the counts. -/
theorem wpDevAt_pop_acc_mupd :
    Obl.fuels B ℵ ⊢@{IProp GF}
      (|={⊤,∅}=> eraOver g ∨ ▷ ∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
        (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ £ 1 -∗ queueVar γs q.tail -∗
          outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗ billIs i B -∗
          |={∅,⊤}=>m ∃ B', billIs i B' ∗ wpDevAt γs g i c B' .top)) -∗
      wpDevAt γs g i c B .pop := by
  iintro Hf H
  iunfold wpDevAt
  iintro #Hera Hc Hb
  iapply lwp_lift_step_gen_si_late_owned rfl
  iintro %K %σ %es₀ %tp %hK %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  icases ledger_acc hi $$ Hl Hb with ⟨Hent, Hl⟩
  by_cases hl : σ.Live g
  · imod H with (#Ho | H)
    · icases stateMirrors_eraOver $$ Hm Ho with ⟨%hlt, -⟩
      exact absurd (hl.2 ▸ hlt) (Nat.lt_irrefl g)
    ihave #Hn : eraName g γs $$ [Hera]
    · iunfold isEra at Hera
      iexact Hera
    icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, He', Hb', Hm⟩
    iunfold eraMirror at Hμ
    icases Hμ with ⟨Hs, Hr, Hq'⟩
    have heras : Eras es₀ g true := by
      have h := hS.eras
      rw [hl.1, hl.2] at h
      exact h
    imodintro
    isplitr
    · ipureintro
      exact reducible_of_viewOk hS.viewOk _
    iintro %es' %e₂ %σ₂ %efs %hstep
    have hstep' := hstep
    obtain ⟨rfl, d', μ', hst, rfl, rfl⟩ := (primStep_dev_iff_of_live hl).1 hstep
    obtain ⟨rfl, hpop⟩ := DevStep.pop_iff.1 hst
    imod ledgerEntry_dev_step (d' := .top) $$ Hent [Hf] with ⟨HB, HF, Hent⟩
    · iright
      iexact Hf
    imodintro
    iexists B, B
    iframe HB
    isplitl [HF]
    · ileft
      iframe HF
      ipureintro
      rfl
    iexists ∅, ∅, (fun f : Idx => f.owner = i), c
    iframe Hc
    isplitr
    · ipureintro
      exact fun _ h _ => h
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro HG - Hc - -
    have hu := ungranted_dev_pop (σ₁ := σ) hi { σ with m := μ' } (Expr.dev g .top) []
    simp only [fill_eq] at hu ⊢
    rw [counts_eq_of_grantsOnly_false hu c]
    iapply (alc_credits (Ordinals.Ordinal.ofNat 1)).mpr
    iapply alc_later.mpr
    iapply alc_intro
    inext
    iintro Hcr
    icases H with ⟨%q, %bs, %es, Hq, Hb, He, K⟩
    ihave HG : ledgerEntry i (Expr.dev g .top) B $$ [Hent HG]
    · iapply Hent $$ HG
    imod Hl $$ %(Expr.dev g .top) %B HG with ⟨Hl, Hb₀⟩
    have hH : haltedMirror (GF := GF) tp ⊢ haltedMirror (tp.set i (Expr.dev g .top)) := by
      simpa using haltedMirror_step (GF := GF) hi hstep'
    have hok := hS.step hi hstep'
    have hc := keepsCrashed_dev i g .pop K tp _ _ _ _ _ hK hi hstep'
    simp only [fill_eq, List.append_nil] at hok hc ⊢
    rcases hpop with ⟨b, q₀, hq₀, rfl, rfl⟩ | ⟨hq₀, rfl, rfl⟩
    · imod queueVar_update _ _ _ q₀ $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
      imod eventsVar_update _ _ (es₀ ++ [.byteOut b]) $$ He He' with ⟨%he, He, He'⟩
      imod outVar_update _ _ _ [b] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
      subst he hb
      obtain rfl : q = b :: q₀ := hq.trans hq₀
      simp only [popEvents, List.tail_cons, List.take_succ_cons, List.take_zero] at K ⊢
      imodintro
      rw [stateInterp_eq]
      isplitl [Hm Hl Hh Hs Hr Hq' He' Hb']
      · iframe Hl
        isplitr
        · ipureintro
          exact hok
        isplitl [Hm Hs Hr Hq' He' Hb']
        · iapply Hm $$ [Hs Hr Hq'] He' [Hb']
          · iunfold eraMirror
            iframe Hs Hr Hq'
          · rw [openBytes_append_byteOut]
            iexact Hb'
        · iapply hH $$ Hh
      iapply mupd_intro
      iapply Th.nodes_unchanged _ hc
      imod K $$ %⟨heras, trivial⟩ Hcr Hq Hb He Hb₀ with ⟨%B', Hb, Hw⟩
      imodintro
      iunfold wpDevAt at Hw
      isplitl [Hw Hc Hb]
      · iapply Hw $$ Hera Hc Hb
      · iapply BigSepL.bigSepL_nil.mpr
        iempintro
    · imod queueVar_update _ _ _ [] $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
      imod eventsVar_update _ _ es₀ $$ He He' with ⟨%he, He, He'⟩
      imod outVar_update _ _ _ [] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
      subst he hb
      obtain rfl : q = [] := hq.trans hq₀
      simp only [popEvents, List.tail_nil, List.take_nil, List.append_nil] at K ⊢
      imodintro
      rw [stateInterp_eq]
      isplitl [Hm Hl Hh Hs Hr Hq' He' Hb']
      · iframe Hl
        isplitr
        · ipureintro
          simpa using hok
        isplitl [Hm Hs Hr Hq' He' Hb']
        · iapply Hm $$ [Hs Hr Hq'] He' Hb'
          iunfold eraMirror
          rw [hq₀]
          iframe Hs Hr Hq'
        · iapply hH $$ Hh
      iapply mupd_intro
      iapply Th.nodes_unchanged _ hc
      imod K $$ %⟨heras, trivial⟩ Hcr Hq Hb He Hb₀ with ⟨%B', Hb, Hw⟩
      imodintro
      iunfold wpDevAt at Hw
      isplitl [Hw Hc Hb]
      · iapply Hw $$ Hera Hc Hb
      · iapply BigSepL.bigSepL_nil.mpr
        iempintro
  · have hlt := lt_gen_of_not_live (hS.shape.gen_lt_eras_of_dev hi) hl
    icases stateMirrors_eraOver_of_lt hlt $$ Hm with ⟨Hm, #Ho⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    isplitr
    · ipureintro
      exact reducible_of_viewOk hS.viewOk _
    iintro %es' %e₂ %σ₂ %efs %hstep
    have hstep' := hstep
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (primStep_dev_iff_of_not_live hl).1 hstep
    imodintro
    rw [ledgerEntry_dev]
    icases Hent with ⟨HB, -⟩
    iexists B, ∅
    iframe HB
    isplitr
    · iright
      ipureintro
      exact ⟨⟨_, hi, crashed_dev_iff.2 hl⟩, rfl⟩
    iexists ∅, ∅, (fun f : Idx => f.owner = i), c
    iframe Hc
    isplitr
    · ipureintro
      exact fun _ h _ => h
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro HG - Hc - -
    iapply (alc_credits (Ordinals.Ordinal.ofNat 1)).mpr
    iapply alc_later.mpr
    iapply alc_intro
    inext
    iintro -
    imod Hl $$ %(Expr.dev g .pop) %∅ [HG] with ⟨Hl, Hb⟩
    · iapply ledgerEntry_empty i (.dev g .pop) nofun $$ HG
    have hH : haltedMirror (GF := GF) tp ⊢ haltedMirror (tp.set i (Expr.dev g .pop)) := by
      simpa using haltedMirror_step (GF := GF) hi hstep'
    have hok := hS.step hi hstep'
    have hc := keepsCrashed_dev i g .pop K tp _ _ _ _ _ hK hi hstep'
    simp only [fill_eq, List.append_nil] at hok hc ⊢
    imodintro
    rw [stateInterp_eq]
    isplitl [Hm Hl Hh]
    · iframe Hm Hl
      isplitr
      · ipureintro
        exact hok
      · iapply hH $$ Hh
    iapply mupd_intro
    iapply Th.nodes_unchanged _ hc
    imod Hclose
    imodintro
    isplitl [Hc Hb]
    · ihave Hw := wpDevAt_of_eraOver γs g .pop $$ Ho
      ispecialize Hw $$ %i %_ %∅
      iunfold wpDevAt at Hw
      iapply Hw $$ Hera Hc Hb
    · iapply BigSepL.bigSepL_nil.mpr
      iempintro

/-! ## The fuel of a lap -/

section Lap

open Iris.Std

/-- `n` large units of each obligation of `B`: the boundaries of `n` instructions. -/
def lapFuels (B : OblIds) : Nat → IProp GF
  | 0 => iprop(emp)
  | n + 1 => iprop(Obl.fuels B hartLarge ∗ lapFuels B n)

/-- The measure of `n` large units. -/
def lapMeasure : Nat → Measure
  | 0 => 0
  | n + 1 => lapMeasure n + hartLarge

/-- The package of a witness that pays a lap of `n` instructions at each credit: `n` large units
of each obligation of `B`, at the layer `ℓ`. -/
def lapPackage (B : OblIds) (ℓ : Layer) (n : Nat) : OblMap (Layer × Measure) :=
  FiniteMap.ofSet (ℓ, lapMeasure n) B

omit [TemporalGS Expr State Event GF] [ToyGS GF] [TemporalInterp Expr State Event GF]

theorem lapFuels_succ (B : OblIds) (n : Nat) :
    lapFuels (GF := GF) B (n + 1) ⊣⊢ Obl.fuels B hartLarge ∗ lapFuels B n := .rfl

/-- The empty bill has the fuel of every lap. -/
theorem lapFuels_empty : ∀ n : Nat, ⊢ lapFuels (GF := GF) ∅ n
  | 0 => by
    unfold lapFuels
    iempintro
  | n + 1 => by
    unfold lapFuels
    isplitr
    · iapply Obl.fuels_empty
    · iapply lapFuels_empty n

/-- The fuel `lapMeasure n` of each obligation of `B` is `n` large units of each. -/
theorem lapFuels_of_set (B : OblIds) (ℓ : Layer) :
    ∀ n : Nat, ([∗set] f ∈ B, Obl.fuel (GF := GF) f ℓ (lapMeasure n)) ⊢ lapFuels B n
  | 0 => by
    iintro -
    unfold lapFuels
    iempintro
  | n + 1 => by
    iintro H
    unfold lapMeasure
    icases (Obl.fuel_add_set B ℓ (lapMeasure n) hartLarge).1 $$ H with ⟨Hn, H₁⟩
    unfold lapFuels
    isplitl [H₁]
    · iapply Obl.fuels_init B hartLarge ℓ $$ H₁
    · iapply lapFuels_of_set B ℓ n $$ Hn

/-- The fuel `lapMeasure n` of one obligation is `n` large units of it. -/
theorem lapFuels_singleton (k : OblId) (ℓ : Layer) (n : Nat) :
    Obl.fuel (GF := GF) k ℓ (lapMeasure n) ⊢ lapFuels {k} n :=
  (BigSepS.bigSepS_singleton (Φ := fun f => Obl.fuel f ℓ (lapMeasure n))).2.trans
    (lapFuels_of_set {k} ℓ n)

/-- The package of a lap holds the fuel of the lap. -/
theorem lapPackage_fuels (B : OblIds) (ℓ : Layer) (n : Nat) :
    ([∗map] f ↦ lm ∈ lapPackage B ℓ n, Obl.fuel (GF := GF) f lm.1 lm.2) ⊢ lapFuels B n :=
  (BigSepM.bigSepM_ofSet _ B (ℓ, lapMeasure n)).1.trans (lapFuels_of_set B ℓ n)

/-- **A credit pays a lap**: a credit of the obligation witness `k`, with the package of a lap of
`n` instructions, pays out `n` large units of each obligation of `B` and lowers the witness's
budget. -/
theorem lap_refill (k : OblId) (ℓw : Layer) (α : Fuel) (B : OblIds) (ℓ : Layer) (n : Nat) :
    Wit.fuels k ℓw α (lapPackage B ℓ n) ⊢@{IProp GF} Wit.cred k 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Wit.fuels k ℓw α₀ (lapPackage B ℓ n) ∗ lapFuels B n := by
  iintro Hfu Hcr
  imod Wit.fuels_decr k ℓw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
  imodintro
  iexists α₀
  iframe Hfu
  isplitr
  · ipureintro
    exact hlt
  iapply lapPackage_fuels B ℓ n $$ HP

/-- A credit of the fairness witness `kw` pays a lap, as `lap_refill`. -/
theorem lap_fair_refill (kw : FairWitId) (α : Fuel) (B : OblIds) (ℓ : Layer) (n : Nat) :
    Fair.fuels kw α (lapPackage B ℓ n) ⊢@{IProp GF} Fair.cred kw 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Fair.fuels kw α₀ (lapPackage B ℓ n) ∗ lapFuels B n := by
  iintro Hfu Hcr
  imod Fair.fuels_decr kw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
  imodintro
  iexists α₀
  iframe Hfu
  isplitr
  · ipureintro
    exact hlt
  iapply lapPackage_fuels B ℓ n $$ HP

/-- Filling the package of a lap from the obligations' fuel, at a layer above the witness's. -/
theorem lapPackage_fill (k : OblId) (ℓw : Layer) (α : Fuel) (B : OblIds) (ℓ : Layer) (n : Nat)
    (hl : ℓw < ℓ) :
    Wit.fuels k ℓw α ∅ ⊢@{IProp GF} ([∗set] f ∈ B, Obl.fuel f ℓ (lapMeasure n * ▽)) ==∗
      Wit.fuels k ℓw α (lapPackage B ℓ n) := by
  have h := Wit.fuels_add_map (GF := GF) k ℓw α ∅ B ℓ (lapMeasure n) hl
  rw [OblMap.empty_union] at h
  exact h

/-- Filling the package of a lap of a fairness witness from the obligations' fuel, at any
layer. -/
theorem lapPackage_fair_fill (kw : FairWitId) (α : Fuel) (B : OblIds) (ℓ : Layer) (n : Nat) :
    Fair.fuels kw α ∅ ⊢@{IProp GF} ([∗set] f ∈ B, Obl.fuel f ℓ (lapMeasure n * ▽)) ==∗
      Fair.fuels kw α (lapPackage B ℓ n) := by
  have h := Fair.fuels_add_map (GF := GF) kw α ∅ B ℓ (lapMeasure n)
  rw [OblMap.empty_union] at h
  exact h

end Lap

end Lantana.ToyMach
