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
lock and the queue at `ℓq`; its resource `decrRes` holds the flag and the paid moves of the flag's
obligation into the queue, one for each re-enqueue, at the rank `taskRank` of the plain file.
`decrReentrant_taskQ`: the task at every argument is client code against the queue's `putTask`
(`TaskQueue.Budgeted.taskQ`), by coinduction, the task at `n - 1` being stored as the floor of
its judgment; `decrReentrant_spec` runs it from the queue's handle by linking.  The container of
the flag's obligation pays its part of the bill of `main_spec` at `ℓf`, and `mainRes` names no
measure.  See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueueClient.Budgeted

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (flagTk isFlag v1)
open Lantana.HeapLang.Examples.TicketLock (TicketLockG)
open Lantana.HeapLang.Examples.Queue (QueueG QueueName)
open Lantana.HeapLang.Examples.TaskQueue (taskQueueTrSpec)
open Lantana.HeapLang.Examples.TaskQueue.Budgeted (putCall putIface taskQ)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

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

/-! ## The task -/

section Task
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- The resource of the task at `n`: `n` paid moves of the flag's obligation `k` into the queue,
the flag's token, `k` without children, and the flag. -/
abbrev decrRes (k : OblId) (x : Loc) (n : Int) : IProp GF :=
  iprop(Budget.paid {k} ℓq.succ.succ (.steps n.toNat) ∗ flagTk x k ∗ oblKids k ∅ ∗
    isFlag x k ℓf)

variable [FullDomain GF]

/-- The reentrant task as client code against the queue `ql` (`taskQ`): with `n ≤ 0` it sets the
flag, discharging its obligation `k`; else it calls `putTask` with the task at `n - 1`, moving
`k` into the queue at the price of one of its `n` paid moves, the task being stored as the floor
of its judgment. By coinduction. -/
theorem decrReentrant_taskQ (ql : Val) (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds)
    (k : OblId) (x : Loc) (n : Int) (C : List ECtxItem) (Φ : Val → IProp GF) :
    threadExpr i C hl(v(&decrReentrant) v(&(vArg ql x n))) ∗ thKids i G ∗ thCarriers i G ∗
        Budget.unit G taskLayer decrDepth ∗ Par.kids p K ∗ ⌜{k} ⊆ K⌝ ∗ decrRes k x n ∗
        (threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗ Par.kids p (K \ {k}) -∗
          Φ hl_val(#())) ⊢
      taskQ (taskRank GF) ql ℓq decrDepth
        (i, ⊤, hl(v(&decrReentrant) v(&(vArg ql x n))), Φ) := by
  refine lwpI_cofix_indexed (s := .NotStuck) (J := putIface (taskRank GF) ql ℓq decrDepth)
    (r := ⊥) (g := ⊥) (A := ThreadId × OblIds × Parent × OblIds × OblId × Loc × Int ×
      List ECtxItem × (Val → IProp GF))
    (I := fun (i, G, p, K, k, x, n, C, Φ) =>
      iprop(threadExpr i C hl(v(&decrReentrant) v(&(vArg ql x n))) ∗ thKids i G ∗
        thCarriers i G ∗ Budget.unit G taskLayer decrDepth ∗ Par.kids p K ∗ ⌜{k} ⊆ K⌝ ∗
        decrRes k x n ∗
        (threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗ Par.kids p (K \ {k}) -∗
          Φ hl_val(#()))))
    (i := fun (i, _) => i) (E := fun _ => ⊤)
    (e := fun (_, _, _, _, _, x, n, _) => hl(v(&decrReentrant) v(&(vArg ql x n))))
    (Φ := fun (_, _, _, _, _, _, _, _, Φ) => Φ) ?_ (i, G, p, K, k, x, n, C, Φ)
  rintro g' - hl ⟨i, G, p, K, k, x, n, C, Φ⟩
  have hG : ∀ c, _ ⊢ lwpI .NotStuck (putIface (taskRank GF) ql ℓq decrDepth) (g' ⊔ ⊥)
      (g' ⊔ ⊥) _ :=
    fun c => (hl c).trans ((Lattice.pi_le_iff_entails.1 Lattice.le_sup_left _).trans
      lwpI_base_apply)
  dsimp only
  iintro ⟨HT, HKi, HG, HB, HK, %hK, ⟨Fk, Htk, Kk, #Hflag⟩, HΦ⟩
  iapply lwp_lwpI_gen_apply
  have hk : k ∈ K := hK k (LawfulSet.mem_singleton.mpr rfl)
  imod Budget.enter $$ HB with HGas
  unfold decrReentrant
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
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  by_cases hn : n ≤ 0
  · -- Set the flag.
    simp only [hn, decide_true]
    gas_step
    lwp_expr_simp
    gas_unit HB : Flag.Budgeted.setDepth
    iapply Flag.Budgeted.set_spec taskLayer i x G p K k ℓf C $$ [HT HG HB HK Kk Htk]
    · iframe HT HG HB HK Kk Htk Hflag
      ipureintro
      exact hk
    iintro ⟨HT, HG, HK, -⟩
    iapply HΦ
    iframe HT HKi HG
    rw [← OblIds.erase_eq_diff]
    iexact HK
  · -- Put the task at `n - 1`: the flag's obligation moves into the queue, and the task is
    -- stored as the floor of its judgment, proved from the coinduction hypothesis.
    simp only [hn, decide_false]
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
    have hL : Queue.Budgeted.lockLayer < taskLayer := by layer_lt
    rw [← decrReentrant.eq_def]
    iapply lwp_call (putCall (taskRank GF) ql ℓq decrDepth) (taskLayer, G, p, K, {k},
      decrReentrant, vArg ql x (n - 1), C) rfl $$ [HT HKi HG HB HK Fk1 Fk Htk Kk]
    · dsimp only
      iframe HT HKi HG HB HK Fk1
      isplitr
      · ipureintro
        exact hL
      isplitr
      · ipureintro
        exact hK
      unfold Task.Budgeted.isTask
      iexists taskLayer
      isplitr
      · ipureintro
        layer_lt
      imodintro
      unfold Task.Budgeted.taskAt
      iintro %i' %G' %p' %K' %C' ⟨HT', HKi', HG', HB', HK', %hK'⟩
      iapply hG (i', G', p', K', k, x, n - 1, C', _)
      dsimp only [decrRes]
      iframe HT' HKi' HG' HB' HK' Fk Htk Kk Hflag
      isplitr
      · ipureintro
        exact hK'
      iintro H
      iexact H
    · iintro %v ⟨%hv, HT, HKi, HG, HK⟩
      subst hv
      iapply HΦ
      iframe

end Task

/-! ## The main thread -/

section Spec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF]

/-- The persistent part of the task's argument: the flag and the task queue. -/
def isDecrReentrant (arg : Val) (γ : QueueName) (k : OblId) : IProp GF :=
  iprop(∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∧ isFlag x k ℓf ∗
    TaskQueue.Budgeted.isTaskQueue (taskRank GF) ql γ ℓq decrDepth)

instance isDecrReentrant_persistent (arg : Val) (γ : QueueName) (k : OblId) :
    Persistent (isDecrReentrant (GF := GF) arg γ k) := by
  unfold isDecrReentrant; infer_instance

variable [FullDomain GF]

/-- The reentrant task, run directly from the handle of its queue. -/
theorem decrReentrant_spec (i : ThreadId) (G : OblIds) (p : Parent) (k : OblId)
    (K : OblIds) (γ : QueueName) (arg : Val) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&decrReentrant) v(&arg)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G taskLayer decrDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗
          (∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∗
            Budget.paid {k} ℓq.succ.succ (.steps n.toNat) ∗ flagTk x k ∗
            isDecrReentrant arg γ k) }}}
        hl(v(&decrReentrant) v(&arg)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ {k}) }}} := by
  iintro %Φ !> ⟨HT, HKi, HG, HB, HK, %hk, Kk, %ql, %x, %n, %harg, Fk, Htk, #DRI⟩ HΦ
  subst harg
  iunfold isDecrReentrant at DRI
  icases DRI with ⟨%ql', %x', %n', %h, #Hflag, #ITQ⟩
  simp only [vArg, Val.pair.injEq, Val.lit.injEq, BaseLit.loc.injEq, BaseLit.int.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  iapply TaskQueue.Budgeted.taskQ_link (taskRank GF) ql γ ℓq decrDepth
  isplitr
  · iexact ITQ
  iapply decrReentrant_taskQ ql i G p K k x n C Φ
  unfold decrRes
  iframe HT HKi HG HB HK Fk Htk Kk Hflag HΦ
  ipureintro
  intro z hz
  rw [LawfulSet.mem_singleton] at hz
  subst hz
  exact hk

/-- What the main thread commits to: a flag and a task queue exist. -/
abbrev flagAndQueue : IProp GF :=
  iprop((∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) ∗
    (∃ (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth),
      TaskQueue.Budgeted.isTaskQueue (taskRank GF) ql γ ℓ d))

instance flagAndQueue_hasRank :
    HasRank (flagAndQueue (GF := GF))
      (Rank.succ (Rank.succ (Rank.succ (Rank.succ Rank.zero)))) := by
  unfold flagAndQueue
  exact HasRank.of_eq (Rank.max_of_lt (Rank.lt_succ_iff.mpr (Rank.le_succ _)))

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
  iintro %Φ !> ⟨HT, HA, HK, HG, HB, %hne, Hkl, Hkc, HFl, HFc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold main
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&TaskQueue.init) #()) HT
  gas_unit HB : TaskQueue.Budgeted.initDepth
  iapply TaskQueue.Budgeted.init_spec (taskRank GF) (fun ql => taskQ (taskRank GF) ql ℓq decrDepth)
    L i {kl, kc} ℓq (by layer_lt) decrDepth _
    (fun ql γ => TaskQueue.Budgeted.runs_taskQ (taskRank GF) ql γ ℓq decrDepth) $$ [HT HK HG HB]
  · iframe
  iintro %ql %γ ⟨HT, HK, HG, #ITQ⟩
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
  iapply Flag.Budgeted.init_spec ℓf i (({kl, kc} : OblIds).insert g0) (.obl g0) ∅ ∅ ℓf _
    $$ [HT HG HB Kg0]
  · iframe HT HG HB Kg0
    iapply Par.le_obl (ℓq := ℓf) g0 (Ordinals.Ordinal.le_refl _) $$ Wg0
  iintro %x %k ⟨HT, HG, -, Kg0, -, Hkk, Fk, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  imod finallyI_discharge (E := ⊤) (.thread i) (({kl, kc} : OblIds).insert g0)
    (fun _ _ => CoPset.mem_full) (by simp) $$ HK Hkc HFc [] with ⟨-, HK, #Dc⟩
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
  iapply lwp_chooseNat (G := ({kl} : OblIds).insert g0) (R := ∅) hi $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %n ⟨HT, ⟨HG, -⟩⟩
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
  imod Budget.seed_paid (L := ℓq.succ.succ) (by layer_lt)
    (.steps (n : Int).toNat) $$ Fk with Fk
  gas_unit HB : decrDepth at taskLayer
  iapply decrReentrant_spec i (({kl} : OblIds).insert g0) (.obl g0) k ((∅ : OblIds).insert k)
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
  iintro ⟨HT, HK, HG, Kg0⟩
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
  iapply Flag.Budgeted.wait_spec L i x {kl} k ℓf h _ $$ [HT HG HW]
  · iframe HT HG HW
    iexact Hflag
  iintro ⟨HT, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  gas_step
  gas_step
  lwp_expr_simp
  iapply lwp_value_mupd'.mpr
  imod threadExpr_terminate_finally i ⊤ hl_val(#1) kl returnN (fun _ _ => CoPset.mem_full)
    $$ HT HA HK Hkl HFl with ⟨HT, #Hd⟩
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

instance mainRes_hasRank (i : ThreadId) :
    HasRank (mainRes (GF := GF) i)
      (Rank.succ (Rank.succ (Rank.succ (Rank.succ (Rank.succ Rank.zero))))) := by
  unfold mainRes
  exact HasRank.of_eq (Rank.max_of_lt (Rank.lt_succ_iff.mpr (Rank.succ_le_iff.mpr
    (Rank.lt_succ_iff.mpr (Rank.zero_le _)))))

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
  imod Akl $$ %⊤ %returnN %iprop(True) %(exits v1 @ i) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance %inferInstance [] with Ul
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ mainLayer 1 $$ [] HK HG with
    ⟨%kc, %hkc, HK, HG, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %flagN %iprop(True) %(flagAndQueue (GF := GF)) %_ %_ %_ %inferInstance
    %inferInstance %inferInstance %inferInstance [] with Uc
  · ipureintro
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
  imod Budget.seed_unit (L := ℓf.succ) (by layer_lt) mainDepth $$ HF with HF
  imodintro
  iapply main_spec ℓf.succ (by layer_lt) i kl kc hi
    $$ [HT HA HK HG HF Hkl Hkc HFl HFc]
  · iframe
    ipureintro
    exact hne
  iintro %v ⟨-, Hd⟩
  iexact Hd

end Spec

/-! ## The guarantee -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [QueueG GF] [FairChoices Idx]

/-- A task queue exists: its value is trace-visible, its ghost names, layer and depth are not. -/
theorem guar_exists_isTaskQueue :
    ⊢@{IProp GF} iprop(∃ (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth),
      TaskQueue.Budgeted.isTaskQueue (taskRank GF) ql γ ℓ d) ⊨ₜ
        (∃ₜ ql : Val, taskQueueTrSpec ql) := by
  iapply guar_exists
  iintro %ql
  iapply guar_exists_ghost
  iintro %γ
  iapply guar_exists_ghost
  iintro %ℓ
  iapply guar_exists_ghost
  iintro %d
  iapply TaskQueue.Budgeted.guar_isTaskQueueOf

theorem guar_mainRes (i : ThreadId) : ⊢@{IProp GF} mainRes i ⊨ₜ gMain i := by
  unfold mainRes gMain
  set_option synthInstance.maxSize 1024 in
  exact (intoGuar_exists_ghost (hP := mainRes_hasRank i) (hr := ⟨Rank.le_of_eq
    (Rank.max_of_lt (Rank.lt_succ_iff.mpr (Rank.succ_le_iff.mpr
      (Rank.lt_succ_iff.mpr (Rank.zero_le _)))))⟩) _ _).into_guar

end Guarantee

/-! ## Adequacy -/

section Adequacy

/-- The initial resources and the `lWP` of the main thread, in the closed world (the common
part of the adequacy proofs). -/
theorem init {Idx : Type} [InvGS ExGF] [InvDomain ExGF] [FullDomain ExGF] [ModelGS Idx ExGF]
    [TemporalGS Exp State Empty ExGF] [FairChoices Idx] (hs : HeapStateGS ExGF)
    (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ 0) :
    letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
    ([∗list] j ↦ e ∈ tp0, threadExpr j [] e) ⊢
      ([∗list] j ∈ List.range tp0.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      |={⊤}=>m mainRes (GF := ExGF) 0 ∗
        (mainRes 0 -∗
          |={⊤}=>m [∗list] j ↦ e ∈ tp0,
            lWP e @ j; ⊤ {{ lwp.liftTerm j (mainPost (GF := ExGF)) }}) := by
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
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  imod init hs nofun $$ HT HG with ⟨HP, Hwp⟩
  imodintro
  iexists _, ⟨mainRes 0, HasRank.fits⟩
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
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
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
