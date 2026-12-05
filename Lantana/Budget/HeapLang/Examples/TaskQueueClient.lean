/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueueClient
public import Lantana.Budget.HeapLang.Examples.Flag
public import Lantana.Budget.HeapLang.Examples.TaskQueue

/-! # A client of the task queue, with units

The reentrant task and the main thread of `Lantana.HeapLang.Examples.TaskQueueClient` against
`Flag.Budgeted` and `TaskQueue.Budgeted`.  A task has funds at `taskLayer`, between the queue's
lock and the queue at `ℓq`, and is its own specification in the queue (`decrReentrant_spec`); the
flag's obligation at `ℓf` holds one paid move into the queue for each re-enqueue.  The container
of the flag's obligation pays its part of the bill of `main_spec` at `ℓf`, and `mainRes` names no
measure.  See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueueClient.Budgeted

open Iris Iris.BI Iris.Std Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (flagTk isFlag v1)
open Lantana.HeapLang.Examples.TicketLock (TicketLockG)
open Lantana.HeapLang.Examples.Queue (QueueG QueueName)
open Lantana.HeapLang.Examples.TaskQueue (taskQueueTrSpec)
open Lantana.HeapLang.Examples.Handoff.Budgeted (isTask taskAt)
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The layer of the funds of a task: above the queue's lock, below the queue. -/
abbrev taskLayer : Layer := 2

/-- The layer of the task queue. -/
abbrev ℓq : Layer := 3

/-- The layer of the flag's obligation: above `ℓq.succ.succ`, where its fuel pays the moves into
the queue. -/
abbrev ℓf : Layer := ℓq.succ.succ.succ

/-- The depth of `decrReentrant`, which calls `Flag.set` or `TaskQueue.putTask`. -/
abbrev decrDepth : Depth :=
  Depth.above [Flag.Budgeted.setDepth, TaskQueue.Budgeted.putTaskDepth]

/-- The depth of `main`, which calls `TaskQueue.init`, `Flag.init`, `decrReentrant` and
`Flag.wait`. -/
abbrev mainDepth : Depth :=
  Depth.above [TaskQueue.Budgeted.initDepth, Flag.Budgeted.initDepth, decrDepth,
    Flag.Budgeted.waitDepth]

section Spec
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [TicketLockG GF]
  [FairChoices Idx] [QueueG GF]

/-- The persistent part of the task's argument: the flag and the task queue. -/
def isDecrReentrant (arg : Val) (γ : QueueName) (k : OblId) : IProp GF :=
  iprop(∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∧ isFlag x k ℓf ∗
    TaskQueue.Budgeted.isTaskQueue ql γ ℓq decrDepth)

instance isDecrReentrant_persistent (arg : Val) (γ : QueueName) (k : OblId) :
    Persistent (isDecrReentrant (GF := GF) arg γ k) := by
  unfold isDecrReentrant; infer_instance

/-- The reentrant task: with `n ≤ 0` it sets the flag, discharging its obligation `k`, and else it
puts itself back into the queue with `n - 1`, where it is this specification, at the price of one
of the `n` paid moves of `k`. -/
theorem decrReentrant_spec (lc : Fuel) (i : ThreadId) (G : OblIds) (p : Parent) (k : OblId)
    (K : OblIds) (γ : QueueName) (arg : Val) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&decrReentrant) v(&arg)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G taskLayer decrDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗
          (∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∗
            Budget.paid {k} ℓq.succ.succ (.steps n.toNat) ∗ flagTk x k ∗
            isDecrReentrant arg γ k) }}}
        hl(v(&decrReentrant) v(&arg)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ {k}) }}} := by
  suffices H : ⊢@{IProp GF} iprop(∀ (lc : Fuel) (i : ThreadId) (G : OblIds) (p : Parent)
      (k : OblId) (K : OblIds) (γ : QueueName) (arg : Val) (C : List ECtxItem),
      l{{{ threadExpr i C hl(v(&decrReentrant) v(&arg)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G taskLayer decrDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
          (∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∗
            Budget.paid {k} ℓq.succ.succ (.steps n.toNat) ∗ flagTk x k ∗
            isDecrReentrant arg γ k) }}}
        hl(v(&decrReentrant) v(&arg)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ {k}) }}}) by
    iapply H
  iloeb as IH
  iintro %lc %i %G %p %k %K %γ %arg %C %Φ !>
    ⟨HT, HKi, HG, HB, HK, %hk, Kk, %ql, %x, %n, %harg, Fk, Htk, #DRI⟩ HΦ
  subst harg
  imod Budget.enter $$ HB with HGas
  iunfold isDecrReentrant at DRI
  icases DRI with ⟨%ql', %x', %n', %h, #Hflag, #ITQ⟩
  simp only [vArg, Val.pair.injEq, Val.lit.injEq, BaseLit.loc.injEq, BaseLit.int.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  unfold decrReentrant
  gas_step with Hlc : lc +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
  lwp_expr_simp
  gas_step
  gas_step
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  by_cases hn : n ≤ 0
  · simp only [hn, decide_true]
    gas_step
    lwp_expr_simp
    gas_unit HB : Flag.Budgeted.setDepth
    iapply Flag.Budgeted.set_spec taskLayer 0 i x G p K k ℓf C $$ [HT HG HB HK Kk Htk]
    · iframe HT HG HB HK Kk Htk Hflag
      ipureintro
      exact hk
    iintro ⟨HT, -, HG, HK, -⟩
    iapply HΦ
    iframe HT Hlc HKi HG
    rw [← OblIds.erase_eq_diff]
    iexact HK
  · simp only [hn, decide_false]
    gas_step
    lwp_expr_simp
    gas_step
    lwp_expr_simp
    gas_step
    gas_step
    lwp_expr_simp
    have hn' : n.toNat = 1 + (n - 1).toNat := by omega
    rw [hn']
    icases (Budget.paid_steps_add 1 (n - 1).toNat).mp $$ Fk with ⟨Fk1, Fk⟩
    ihave Fk1 := Budget.paid_steps_one.mp $$ Fk1
    gas_unit HB : TaskQueue.Budgeted.putTaskDepth
    iapply TaskQueue.Budgeted.putTask_spec taskLayer (by layer_lt) 0 i G p K {k} γ ℓq decrDepth
      ql _ (vArg ql x (n - 1)) C $$ [HT HKi HG HB HK Fk1 Fk Htk Kk Hc1]
    · iframe HT HKi HG HB HK Fk1 ITQ
      isplitr
      · ipureintro
        intro z hz
        rw [LawfulSet.mem_singleton] at hz
        subst hz
        exact hk
      unfold isTask
      iexists taskLayer, iprop(Budget.paid {k} ℓq.succ.succ (.steps (n - 1).toNat) ∗
        flagTk x k ∗ oblKids k ∅ ∗ £ₒ 1)
      isplitr
      · ipureintro
        layer_lt
      iframe Fk Htk Kk Hc1
      unfold taskAt
      iintro %lc' %i' %G' %p' %K' %C' %Φ' !>
        ⟨HT', HKi', HG', HB', HK', %hK', Fk', Htk', Kk', Hc'⟩ HΦ'
      iapply lwp_credit_later $$ Hc'
      inext
      iapply IH $$ %lc' %i' %G' %p' %k %K' %γ %(vArg ql x (n - 1)) %C' %Φ'
        [HT' HKi' HG' HB' HK' Kk' Fk' Htk'] [HΦ']
      · iframe HT' HKi' HG' HB' HK' Kk'
        isplitr
        · ipureintro
          exact hK' k (LawfulSet.mem_singleton.mpr rfl)
        iexists ql, x, n - 1
        iframe Fk' Htk'
        isplitr
        · ipureintro
          rfl
        unfold isDecrReentrant
        iexists ql, x, n - 1
        isplitr
        · ipureintro
          rfl
        iframe Hflag ITQ
      · iintro HQ
        iapply HΦ'
        iexact HQ
    iintro ⟨HT, -, HKi, HG, HK⟩
    iapply HΦ
    iframe

/-- What the main thread commits to: a flag and a task queue exist. -/
abbrev flagAndQueue : IProp GF :=
  iprop((∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) ∗
    (∃ (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth),
      TaskQueue.Budgeted.isTaskQueue ql γ ℓ d))

/-- The main thread, for a thread with no fair choice and with funds at a layer `L` above the
flag's, while the container of the flag's obligation pays its part of the bill at `ℓf`. -/
theorem main_spec (L : Layer) (h : ℓf < L) (i : ThreadId) (kl kc : OblId) :
    (∀ f : Idx, (FairChoices.choice f).thread ≠ i) →
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kl, kc} ∗
          thCarriers i {kl, kc} ∗ Budget.unit {kl, kc} L mainDepth ∗
          ⌜kl ≠ kc⌝ ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kl 1 (exits v1 @ i) ∗
          finallyI flagN kc 1 flagAndQueue }}}
        hl(v(&main) #()) @ i
      l{{{ (v : Val), RET v; threadExpr i [] hl(&v) ∗
        lwp.liftTerm i (fun _ v => iprop(⌜v = v1⌝)) v }}} := by
  intro hi
  have htf : taskLayer < ℓf :=
    (Ordinals.Ordinal.ofNat_lt_ofNat_iff (m := 2) (n := 6)).mpr (by decide)
  have htL : taskLayer < L := Ordinals.Ordinal.lt_trans htf h
  iintro %Φ !> ⟨HT, HA, HK, HG, HB, %hne, Hkl, Hkc, HFl, HFc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold main
  gas_step with Hlc : 1 +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hc1, Hc2⟩
  lwp_expr_simp
  lwp_bind hl(v(&TaskQueue.init) #()) HT
  gas_unit HB : TaskQueue.Budgeted.initDepth
  iapply TaskQueue.Budgeted.init_spec L 0 i {kl, kc} ℓq (by layer_lt) decrDepth _
    $$ [HT HK HG HB]
  · iframe
  iintro %ql %γ ⟨HT, -, HK, HG, #ITQ⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  imod Budget.new_gas ⊤ (.thread i) {kl, kc} {kl, kc} ℓf
    (Depth.inner [TaskQueue.Budgeted.initDepth, Flag.Budgeted.initDepth, decrDepth,
      Flag.Budgeted.waitDepth])
    $$ [] HK HG with ⟨%g0, %hg0, HK, HG, Kg0, Ag0, -, HGas0, #Wg0⟩
  · iapply Par.le_thread
  lwp_bind hl(v(&Flag.init) #()) HT
  gas_unit HB : Flag.Budgeted.initDepth at ℓf
  iapply Flag.Budgeted.init_spec ℓf 0 i (({kl, kc} : OblIds).insert g0) (.obl g0) ∅ ∅ ℓf _
    $$ [HT HG HB Kg0]
  · iframe HT HG HB Kg0
    iapply Par.le_obl (ℓq := ℓf) g0 (Ordinals.Ordinal.le_refl _) $$ Wg0
  iintro %x %k ⟨HT, -, HG, -, Kg0, -, Hkk, Fk, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  ihave Hc1 := tlc_one_nat.mpr $$ Hc1
  imod finallyI_discharge (E := ⊤) (.thread i) (({kl, kc} : OblIds).insert g0)
    (fun _ _ => CoPset.mem_full) (by simp) $$ Hc1 HK Hkc HFc [] with ⟨-, HK, #Dc⟩
  · isplitl
    · iexists x, k, ℓf
      iexact Hflag
    · iexists ql, γ, ℓq, decrDepth
      iexact ITQ
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HG Dc with HG
  have hkc : ∀ z, z ∈ (({kl, kc} : OblIds).insert g0).erase kc ↔
      z ∈ ({kl} : OblIds).insert g0 := by
    intro z
    simp at hg0 ⊢
    grind
  ihave HG := Th.carriers_congr hkc $$ HG
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HGas := Budget.gas_subset _ _ (B := {kl}) (fun z hz => by simp_all) $$ HGas
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(chooseNat()) HT
  gas_fuel HF1
  iapply lwp_chooseNat (o := 0) (G := ({kl} : OblIds).insert g0) (R := ∅) hi
    $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %n ⟨HT, ⟨-, HG, -⟩⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&decrReentrant) v(&(vArg ql x n))) HT
  have hg0' : g0 ∉ ({kl} : OblIds) := fun h => hg0 (by simp_all)
  ihave Fk := (Budget.seed_singleton k ℓf).mpr $$ Fk
  imod Budget.seed_paid (L := ℓq.succ.succ) (Ordinals.Ordinal.lt_succ _)
    (.steps (n : Int).toNat) $$ Fk with Fk
  gas_unit HB : decrDepth at taskLayer
  iapply decrReentrant_spec 0 i (({kl} : OblIds).insert g0) (.obl g0) k ((∅ : OblIds).insert k)
    γ (vArg ql x n) _ $$ [HT HK HG HB Kg0 Hkk Fk Htk]
  · iframe HT HK HG HB Kg0 Hkk
    isplitr
    · ipureintro
      exact Std.ExtTreeSet.mem_insert_self
    iexists ql, x, n
    iframe Fk Htk
    isplitr
    · ipureintro
      rfl
    unfold isDecrReentrant
    iexists ql, x, n
    isplitr
    · ipureintro
      rfl
    iframe Hflag ITQ
  iintro ⟨HT, -, HK, HG, Kg0⟩
  imod Obl.discharge_leaf ⊤ (.thread i) _ g0 Std.ExtTreeSet.mem_insert_self $$ HK [Kg0] Ag0
    with ⟨HK, #D0⟩
  · iapply Par.kids_congr _ $$ Kg0
    intro z
    simp
  imod Th.carriers_erase_discharged ⊤ i _ g0 $$ HG D0 with HG
  have hg0e : ∀ z, z ∈ (({kl} : OblIds).insert g0).erase g0 ↔ z ∈ ({kl} : OblIds) := by
    intro z
    simp at hg0' ⊢
    grind
  ihave HG := Th.carriers_congr hg0e $$ HG
  ihave HK := Par.kids_congr hg0e $$ HK
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.wait) #x) HT
  gas_unit HW : Flag.Budgeted.waitDepth
  iapply Flag.Budgeted.wait_spec L 0 i x {kl} k ℓf h _ $$ [HT HG HW]
  · iframe HT HG HW
    iexact Hflag
  iintro ⟨HT, -, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  gas_step
  gas_step
  lwp_expr_simp
  rw [show (hl(#1) : Exp) = .val hl_val(#1) from rfl]
  iapply lwp_value_mupd'.mpr
  ihave Hc2 := tlc_one_nat.mpr $$ Hc2
  imod threadExpr_terminate_finally i ⊤ hl_val(#1) kl returnN (fun _ _ => CoPset.mem_full)
    $$ HT Hc2 HA HK Hkl HFl with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    rfl

/-- The layer of the obligations of the main thread, whose funds are at `ℓf.succ`. -/
abbrev mainLayer : Layer := ℓf.succ.succ

/-- The commitments of the main thread `i` and its resources. -/
def mainRes (i : ThreadId) : IProp GF :=
  iprop(∃ kl kc : OblId, finallyI returnN kl 1 (exits v1 @ i) ∗ finallyI flagN kc 1 flagAndQueue ∗
    (thActive i ∗ thKids i {kl, kc} ∗ thCarriers i {kl, kc} ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗
      ⌜kl ≠ kc⌝ ∗ Budget.seed {kl, kc} mainLayer))

/-- From the main thread's token, its running handle, and its empty node and bill: its
commitments, and its `lWP` from them. -/
theorem main_pre (i : ThreadId) (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :
    threadExpr (GF := GF) i [] hl(v(&main) #()) ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m mainRes i ∗
        (mainRes i -∗ |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  iintro HT HA HK HG
  imod untilI_alloc (E := ⊤) (.thread i) ∅ ∅ mainLayer 1 $$ [] HK HG with
    ⟨%kl, -, HK, HG, Hkl, Fkl, -, Akl⟩
  · iapply Par.le_thread
  imod Akl $$ %⊤ %returnN %iprop(True) %(exits v1 @ i) [] with Ul
  · inext
    ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ mainLayer 1 $$ [] HK HG with
    ⟨%kc, %hkc, HK, HG, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %flagN %iprop(True) %(flagAndQueue (GF := GF)) [] with Uc
  · inext
    ipureintro
    trivial
  have hne : kl ≠ kc := by
    rintro rfl
    exact hkc Std.ExtTreeSet.mem_insert_self
  imodintro
  have hpair : ∀ z, z ∈ (((∅ : OblIds).insert kl).insert kc) ↔ z ∈ ({kl, kc} : OblIds) := by
    intro z
    simp
    grind
  isplitl [Ul Uc HA HK HG Hkl Hkc Fkl Fkc]
  · unfold mainRes finallyI
    iexists kl, kc
    iframe Ul Uc HA Hkl Hkc
    isplitl [HK]
    · iapply Par.kids_congr hpair $$ HK
    isplitl [HG]
    · iapply Th.carriers_congr hpair $$ HG
    isplitr
    · ipureintro
      exact hne
    iapply (Budget.seed_pair hne _).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kl, %kc, HFl, HFc, HA, HK, HG, Hkl, Hkc, %hne, HF⟩
  imod Budget.seed_unit (L := ℓf.succ) (Ordinals.Ordinal.lt_succ _) mainDepth $$ HF with HF
  imodintro
  iapply main_spec ℓf.succ (Ordinals.Ordinal.lt_succ _) i kl kc hi
    $$ [HT HA HK HG HF Hkl Hkc HFl HFc]
  · iframe
    ipureintro
    exact hne
  iintro %v ⟨-, Hd⟩
  iexact Hd

end Spec

/-! ## The guarantee -/

section Guarantee
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [TicketLockG GF]
  [QueueG GF] [FairChoices Idx]

/-- A task queue exists: its value is trace-visible, its ghost names, layer and depth are not. -/
theorem guar_exists_taskQueue :
    ⊢@{IProp GF} iprop(∃ (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth),
      TaskQueue.Budgeted.isTaskQueue ql γ ℓ d) ⊨ₜ (∃ₛ ql : Val, taskQueueTrSpec ql) := by
  exact IntoGuar.into_guar

theorem guar_mainRes (i : ThreadId) : ⊢@{IProp GF} mainRes i ⊨ₜ gMain i := by
  unfold mainRes gMain
  exact IntoGuar.into_guar

end Guarantee

/-! ## Adequacy -/

section Adequacy

/-- The initial resources and the `lWP` of the main thread, in the closed world (the common
part of the adequacy proofs). -/
theorem init {Idx : Type} [ModelGS Idx ExGF] [TemporalGS Exp State Empty ExGF]
    [FairChoices Idx] (hs : HeapStateGS ExGF)
    (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ 0) :
    letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
    ([∗list] j ↦ e ∈ tp0, threadExpr j [] e) ⊢
      ([∗list] j ∈ List.range tp0.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      |={⊤}=>m mainRes (GF := ExGF) 0 ∗
        (mainRes 0 -∗
          |={⊤}=>m [∗list] j ↦ e ∈ tp0,
            lWP e @ j; ⊤ {{ lwp.liftTerm j mainPost }}) := by
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  iintro HT HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HG⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 hi $$ HT HA HK HG with ⟨HP, Hwp⟩
  imodintro
  iframe HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag
gets created that is `0` until it is `1` and then `1`, and a task queue gets created whose lock
makes release progress. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rQueue τ := by
  refine lwp_adequacy_temporal (GF := ExGF) σ0 tp0 (gMain 0) (rMain 0 ∧ₜ rQueue)
    (gMain_external_subset 0) τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_
  intro _ _
  refine ⟨2, ?_⟩
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplitl [Hσ]
  · iexact Hσ
  iintro - HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  imod init hs nofun $$ HT HG with ⟨HP, Hwp⟩
  imodintro
  iexists mainRes 0
  isplitr
  · iapply guar_mainRes
  iframe

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `1`. -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ := by
  refine lwp_adequacy_safety (GF := ExGF) σ0 tp0 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by decide) ?_
  intro _ _
  refine ⟨2, ?_⟩
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro - HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  imod init hs nofun $$ HT HG with ⟨HP, Hwp⟩
  iapply Hwp $$ HP

/-- Liveness and safety together, over the same fair behaviors. -/
theorem liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rQueue τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨adequacy τ hbeh hfair hpos hinit,
    safety_adequacy τ hbeh hfair hpos hinit⟩

end Adequacy

end Lantana.HeapLang.Examples.TaskQueueClient.Budgeted
