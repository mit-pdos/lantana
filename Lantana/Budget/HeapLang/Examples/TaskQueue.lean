/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueue
public import Lantana.Budget.HeapLang.Examples.Task
public import Lantana.Budget.HeapLang.Examples.Queue

/-! # A task queue, run by a forked worker thread, with units

The task queue of `Lantana.HeapLang.Examples.TaskQueue` against `Queue.Budgeted`, for tasks of a
depth `d`. A task is stored as the floor of its judgment in a family `X`
(`Task.Budgeted.isTask`), and `isTaskQueueOf r X ql γ ℓ d` (rank `succ (succ r)`) is a queue of
such tasks; the specifications that run a task ask that `X` runs with the queue's handle (`Runs`).
`runTask_spec` asks a unit of the depth `d` at the queue's layer for the task, and the new
obligations that `dequeue` returns pay their part (`runTaskCost`). `worker_spec` renews the
worker's inbox on each pass (`workerCost`); `init_spec` creates it with the units of the worker
(`initCost`).

**The specification of `putTask`.** `putSpec r ql ℓ d` is `putTask ql f a` as a call
specification given by triples, at the depth `putTaskDepth`; the tasks of a queue are client code
against it, `taskQ r ql ℓ d`, and `isTaskQueue r ql γ ℓ d` is the queue of those tasks.
`putSpec_call`: the call at any specification that contains `putSpec`. `putSpec_implementedBy`:
the queue implements `putSpec` with its handle at the family of its tasks
(`lwp.CallSpec_gen.ImplementedBy`); so client code against `putSpec` with the queue's handle is a
plain `lWP` (`putSpec_close`), and `taskQ` runs (`runs_taskQ`).
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueue.Budgeted

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock (TicketLockG)
open Lantana.HeapLang.Examples.Queue (QueueG QueueName)
open Lantana.HeapLang.Examples.Task.Budgeted (isTask)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

/-- The depth of `putTask`, which calls `enqueue`. -/
abbrev putTaskDepth : Depth := Depth.above [Queue.Budgeted.enqueueDepth]

/-! ## The task queue -/

section Defs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] (r : GF.I)

/-- The elements of a task queue: tasks `(f, a)` of the depth `d` in the family `X` below the
layer `ℓ`. -/
def taskElem (X : lwp.Hyp Exp Val GF) (ℓ : Layer) (d : Depth) (v : Val) (B : OblIds) :
    IProp GF :=
  iprop(∃ f a : Val, ⌜v = hl_val((&f, &a))⌝ ∗ isTask r X ℓ d f a B)

instance taskElem_hasRank (X : lwp.Hyp Exp Val GF) (ℓ : Layer) (d : Depth) (v : Val)
    (B : OblIds) : HasRank (taskElem r X ℓ d v B) r := by
  unfold taskElem; infer_instance

variable [TicketLockG GF] [QueueG GF]

/-- A task queue whose tasks of the depth `d` are in the family `X`. -/
def isTaskQueueOf (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) :
    IProp GF :=
  Queue.Budgeted.isQueue ql γ ℓ (taskElem r X ℓ d)

instance isTaskQueueOf_hasRank (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName) (ℓ : Layer)
    (d : Depth) : HasRank (isTaskQueueOf r X ql γ ℓ d) (Rank.succ (Rank.succ r)) := by
  unfold isTaskQueueOf; infer_instance

instance isTaskQueueOf_persistent (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName)
    (ℓ : Layer) (d : Depth) : Persistent (isTaskQueueOf r X ql γ ℓ d) := by
  unfold isTaskQueueOf; infer_instance

/-- The family `X` runs with the queue's handle: what the library asks of the tasks it runs. -/
def Runs (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) : Prop :=
  ∀ (i : ThreadId) (E : CoPset) (e : Exp) (Φ : Val → IProp GF),
    isTaskQueueOf r X ql γ ℓ d ∗ X (i, E, e, Φ) ⊢ lWP e @ Stuckness.NotStuck; i; E {{ Φ }}

end Defs

/-! ## Specifications -/

/-- The depth of `runTask`, which calls `dequeue`; the task runs on a unit of its own. -/
abbrev runTaskDepth : Depth := Depth.above [Queue.Budgeted.dequeueDepth]

/-- The depth of a pass of `worker`, which calls `runTask`. -/
abbrev workerDepth : Depth := Depth.above [runTaskDepth]

/-- The depth of `init`, which calls `Queue.init`. -/
abbrev initDepth : Depth := Depth.above [Queue.Budgeted.initDepth]

/-- What `runTask` asks of a new obligation that `dequeue` returns: the gas of the rest of its
body, the unit of the task, and the cost `κ` that it returns with the new inbox. -/
abbrev runTaskCost (d : Depth) (κ : Budget.Cost) : Budget.Cost :=
  .seq (.gas (Depth.inner [Queue.Budgeted.dequeueDepth])) (.seq (.call d) κ)

/-- What a pass of `worker` asks of the new inbox: the gas of the rest of the pass and the two
units of the next pass. -/
abbrev workerCost (d : Depth) : Budget.Cost :=
  .seq (.gas (Depth.inner [runTaskDepth])) (.seq (.call workerDepth) (.call d))

/-- What `init` asks of the worker's inbox: the gas of the steps until the fork, of the depth of
the gas of `init`, and the two units of the worker. -/
abbrev initCost (d : Depth) : Budget.Cost :=
  .seq (.gas (Depth.inner [Queue.Budgeted.initDepth])) (.seq (.call workerDepth) (.call d))

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF] (r : GF.I)

/-- Putting a task in the family `X`: its obligations `B` move into the queue. -/
theorem putTask_spec (X : lwp.Hyp Exp Val GF) (L : Layer) (h : Queue.Budgeted.lockLayer < L)
    (i : ThreadId) (G : OblIds) (p : Parent) (K B : OblIds) (γ : QueueName) (ℓ : Layer)
    (d : Depth) (ql f a : Val) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L putTaskDepth ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
          Budget.seed B ℓ.succ.succ ∗ isTask r X ℓ d f a B ∗ isTaskQueueOf r X ql γ ℓ d }}}
        hl(v(&putTask) v(&ql) v(&f) v(&a)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ B) }}} := by
  iintro %Φ !> ⟨HT, HKi, HG, HB, HK, %hBK, HFB, Htask, #IQ⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold putTask
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_unit HB : Queue.Budgeted.enqueueDepth
  iapply Queue.Budgeted.enqueue_spec L h i G p K B (taskElem r X ℓ d) γ ℓ ql hl_val((&f, &a)) C
    $$ [HT HKi HG HB HK HFB Htask]
  · iframe HT HKi HG HB HK HFB
    isplitr
    · ipureintro
      exact hBK
    isplitl [Htask]
    · unfold taskElem
      iexists f, a
      iframe Htask
      ipureintro
      rfl
    · iunfold isTaskQueueOf at IQ
      iexact IQ
  iintro ⟨HT, HKi, HG, HK⟩
  iapply HΦ
  iframe

/-- Running a task, if any, of a queue whose tasks are in a family `X` that runs with the
queue's handle: the dequeued task (the floor of its judgment) runs with the unit
`Budget.unit G ℓ d` of the thread's bill, at the queue's layer; the worker (`b = true`) gets a
new inbox, which comes with the cost `κ`. -/
theorem runTask_spec (X : lwp.Hyp Exp Val GF) (L : Layer) (h : Queue.Budgeted.lockLayer < L)
    (κ : Budget.Cost) (b : Bool) (wg : OblId) (i : ThreadId) (G : OblIds) (γ : QueueName)
    (ℓ : Layer) (d : Depth) (ql : Val) (C : List ECtxItem) (hrun : Runs r X ql γ ℓ d) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&runTask) v(&ql)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L runTaskDepth ∗ Budget.unit G ℓ d ∗
          (if b then Queue.worker γ wg else iprop(True)) ∗ isTaskQueueOf r X ql γ ℓ d }}}
        hl(v(&runTask) v(&ql)) @ i
      l{{{ (rv : Val), RET rv; threadExpr i C hl(&rv) ∗
        (if b then iprop(∃ ng : OblId, thKids i (G.insert ng) ∗ thCarriers i (G.insert ng) ∗
          ⌜ng ∉ G⌝ ∗ Queue.worker γ ng ∗ oblKids wg ∅ ∗ Obl.assigned wg 1 ∗ Obl.fuel ng ℓ 1 ∗
          Budget.paid {ng} ℓ κ)
        else iprop(thKids i G ∗ thCarriers i G)) }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, Ht, HW, #IQ⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold runTask
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Queue.dequeue) v(&ql)) HT
  gas_unit HB : Queue.Budgeted.dequeueDepth
  iapply Queue.Budgeted.dequeue_spec L h (runTaskCost d κ) b wg i G (taskElem r X ℓ d) γ ℓ ql _
    $$ [HT HK HG HB HW]
  · iframe HT HK HG HB HW
    iunfold isTaskQueueOf at IQ
    iexact IQ
  iintro %x ⟨HT, Hx⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  ihave %hx := Queue.Budgeted.dequeueRes_cases _ _ _ _ _ _ _ _ x $$ Hx
  rcases hx with rfl | ⟨v, rfl⟩
  · cases b with
    | false =>
      simp only [Queue.Budgeted.dequeueRes, Bool.false_eq_true, ↓reduceIte]
      icases Hx with ⟨HK, HG⟩
      gas_step
      gas_step
      lwp_expr_simp
      gas_step
      lwp_expr_simp
      iapply lwp_value'
      iapply HΦ
      iframe
    | true =>
      simp only [Queue.Budgeted.dequeueRes, ↓reduceIte]
      icases Hx with ⟨%ng, HK, HG, %hng, HW, Kwg, Awg, Fng, Png⟩
      icases (Budget.paid_seq _ _).1 $$ Png with ⟨HGng, Png⟩
      ihave HGng := (Budget.paid_gas _).1 $$ HGng
      icases (Budget.paid_seq _ _).1 $$ Png with ⟨-, Png⟩
      gas_step
      gas_step
      lwp_expr_simp
      gas_step
      lwp_expr_simp
      iapply lwp_value'
      iapply HΦ
      iframe HT
      iexists ng
      iframe HK HG HW Kwg Awg Fng Png
      ipureintro
      exact hng
  · -- A task `f a`: the floor of its judgment in `X`; it runs with the queue's handle (`Runs`)
    -- and the units of the children of the thread, among them its container `g`.
    simp only [Queue.Budgeted.dequeueRes]
    icases Hx with ⟨%g, %B, Htask, Kg, Ag, Fg, Pg, %hg, Hb⟩
    unfold taskElem isTask
    icases Htask with ⟨%f, %a, %hv, %Lt, %hlt, Task⟩
    subst hv
    imod Task
    iunfold Task.Budgeted.taskAt at Task
    have hLt : Lt ≤ ℓ := by layer_le
    have hd : d ≤ d := by depth_le
    icases (Budget.paid_seq _ _).1 $$ Pg with ⟨HGg, Pg⟩
    ihave HGg := (Budget.paid_gas _).1 $$ HGg
    icases (Budget.paid_seq _ _).1 $$ Pg with ⟨Ug, -⟩
    ihave Ug := (Budget.paid_call _).1 $$ Ug
    imod Budget.unit_mono hLt hd $$ Ug with Ug
    imod Budget.unit_mono hLt hd $$ Ht with Ht
    ihave Ht := Budget.unit_insert g G d $$ Ug Ht
    have hgg : g ∈ G.insert g := Std.ExtTreeSet.mem_insert_self
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hb with ⟨HK, HG⟩
      gas_step
      gas_step
      lwp_expr_simp
      gas_step
      lwp_expr_simp
      gas_step
      gas_step
      lwp_expr_simp
      iapply lwp_mupd
      iapply lwp_wand $$ [HT HK HG Ht Kg Task]
      · iapply (hrun i ⊤ _ _)
        isplitr
        · iexact IQ
        iapply Task $$ %i %(G.insert g) %(Parent.obl g) %B %C
        iframe HT HK HG Ht Kg
        ipureintro
        exact fun _ h => h
      iintro %rv ⟨HT, HK, HG, Kg⟩
      imod Obl.discharge_leaf ⊤ (.thread i) (G.insert g) g hgg $$ HK [Kg] Ag with ⟨HK, #Dg⟩
      · iapply Par.kids_congr _ $$ Kg
        intro z
        rw [LawfulSet.diff_all]
      imod Th.carriers_erase_discharged ⊤ i (G.insert g) g $$ HG Dg with HG
      have hge : ∀ z, z ∈ (G.insert g).erase g ↔ z ∈ G := by
        intro z
        simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert]
        grind
      imodintro
      iapply HΦ
      iframe HT
      isplitl [HK]
      · iapply Par.kids_congr hge $$ HK
      · iapply Th.carriers_congr hge $$ HG
    | true =>
      simp only [↓reduceIte]
      icases Hb with ⟨%ng, HK, HG, %⟨hng, hgn⟩, HW, Kwg, Awg, Fng, Png⟩
      icases (Budget.paid_seq _ _).1 $$ Png with ⟨HGng, Png⟩
      ihave HGng := (Budget.paid_gas _).1 $$ HGng
      icases (Budget.paid_seq _ _).1 $$ Png with ⟨Ung, Png⟩
      ihave Ung := (Budget.paid_call _).1 $$ Ung
      imod Budget.unit_mono hLt hd $$ Ung with Ung
      ihave Ht := Budget.unit_insert ng (G.insert g) d $$ Ung Ht
      gas_step
      gas_step
      lwp_expr_simp
      gas_step
      lwp_expr_simp
      gas_step
      gas_step
      lwp_expr_simp
      iapply lwp_mupd
      iapply lwp_wand $$ [HT HK HG Ht Kg Task]
      · iapply (hrun i ⊤ _ _)
        isplitr
        · iexact IQ
        iapply Task $$ %i %((G.insert g).insert ng) %(Parent.obl g) %B %C
        iframe HT HK HG Ht Kg
        ipureintro
        exact fun _ h => h
      iintro %rv ⟨HT, HK, HG, Kg⟩
      imod Obl.discharge_leaf ⊤ (.thread i) ((G.insert g).insert ng) g
        (Std.ExtTreeSet.mem_insert.mpr (.inr hgg)) $$ HK [Kg] Ag with ⟨HK, #Dg⟩
      · iapply Par.kids_congr _ $$ Kg
        intro z
        rw [LawfulSet.diff_all]
      imod Th.carriers_erase_discharged ⊤ i ((G.insert g).insert ng) g $$ HG Dg with HG
      have hge : ∀ z, z ∈ ((G.insert g).insert ng).erase g ↔ z ∈ G.insert ng := by
        intro z
        simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert]
        grind
      imodintro
      iapply HΦ
      iframe HT
      iexists ng
      iframe HW Kwg Awg Fng Png
      isplitl [HK]
      · iapply Par.kids_congr hge $$ HK
      isplitl [HG]
      · iapply Th.carriers_congr hge $$ HG
      · ipureintro
        exact hng

/-- The worker runs tasks forever, for tasks in a family that runs with the queue's handle: with
its inbox `g` (`b = true`), whose funds are at the queue's layer, each pass renews the inbox with
the units of the next pass; without (`G = ∅`), it pays nothing. -/
theorem worker_spec (X : lwp.Hyp Exp Val GF) (b : Bool) (i : ThreadId) (G : OblIds)
    (γ : QueueName) (ℓ : Layer) (d : Depth) (ql : Val) (C : List ECtxItem)
    (hrun : Runs r X ql γ ℓ d) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&worker) v(&ql)) ∗ thKids i G ∗ thCarriers i G ∗
          (if b then iprop(∃ g : OblId, ⌜G = {g} ∧ Queue.Budgeted.lockLayer < ℓ⌝ ∧
              (Budget.unit {g} ℓ workerDepth ∗ Budget.unit {g} ℓ d ∗ Queue.worker γ g))
           else iprop(⌜G = ∅⌝)) ∗ isTaskQueueOf r X ql γ ℓ d }}}
        hl(v(&worker) v(&ql)) @ i
      l{{{ RET hl_val(#()); iprop(False) }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HW, #IQ⟩ -
  cases b with
  | true =>
    simp only [↓reduceIte]
    icases HW with ⟨%g, %⟨hG, hℓ⟩, HB, Ht, Wk⟩
    subst hG
    lwp_coind as IH generalizing %g
    imod Budget.enter $$ HB with HGas
    unfold worker
    gas_step
    lwp_expr_simp
    lwp_bind hl(v(&runTask) v(&ql)) HT
    gas_unit HB : runTaskDepth
    iapply runTask_spec r X ℓ hℓ (workerCost d) true g i {g} γ ℓ d ql _ hrun
      $$ [HT HK HG HB Ht Wk]
    · simp only [↓reduceIte]
      iframe HT HK HG HB Ht Wk IQ
    simp only [↓reduceIte]
    iintro %rv ⟨HT, %ng, HK, HG, %hng, Wk, Kg, Ag, -, Png⟩
    imod Obl.discharge_leaf ⊤ (.thread i) (({g} : OblIds).insert ng) g
      (Std.ExtTreeSet.mem_insert.mpr (.inr (LawfulSet.mem_singleton.mpr rfl))) $$ HK Kg Ag
      with ⟨HK, #Dg⟩
    imod Th.carriers_erase_discharged ⊤ i (({g} : OblIds).insert ng) g $$ HG Dg with HG
    have hng' : ∀ z, z ∈ (({g} : OblIds).insert ng).erase g ↔ z ∈ ({ng} : OblIds) := by
      intro z
      simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert, LawfulSet.mem_singleton]
      simp only [LawfulSet.mem_singleton] at hng
      grind
    ihave HK := Par.kids_congr hng' $$ HK
    ihave HG := Th.carriers_congr hng' $$ HG
    iclear HGas
    icases (Budget.paid_seq _ _).1 $$ Png with ⟨HGas, Png⟩
    ihave HGas := (Budget.paid_gas _).1 $$ HGas
    icases (Budget.paid_seq _ _).1 $$ Png with ⟨HB, Ht⟩
    ihave HB := (Budget.paid_call _).1 $$ HB
    ihave Ht := (Budget.paid_call _).1 $$ Ht
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    gas_step
    gas_step
    lwp_expr_simp
    iapply IH $$ %ng HT HK HG HB Ht Wk
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases HW with %hG
    subst hG
    lwp_coind as IH
    ihave HB := Budget.unit_empty 2 workerDepth
    imod Budget.enter $$ HB with HGas
    unfold worker
    gas_step
    lwp_expr_simp
    lwp_bind hl(v(&runTask) v(&ql)) HT
    gas_unit HB : runTaskDepth
    ihave Ht := Budget.unit_empty ℓ d
    iapply runTask_spec r X 2 (by layer_lt) (.steps 0) false 0 i ∅ γ ℓ d ql _ hrun
      $$ [HT HK HG HB Ht]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iframe HT HK HG HB Ht IQ
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro %rv ⟨HT, HK, HG⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    gas_step
    gas_step
    lwp_expr_simp
    iapply IH $$ HT HK HG

/-- Creating a task queue at a layer `ℓ` above the lock's, with its worker thread, for tasks in a
family `X ql` that may depend on the queue and runs with the queue's handle: the worker's inbox
is created at `ℓ` before the fork, which moves it to the worker. -/
theorem init_spec (X : Val → lwp.Hyp Exp Val GF) (L : Layer) (i : ThreadId) (G : OblIds)
    (ℓ : Layer) (hℓ : Queue.Budgeted.lockLayer < ℓ) (d : Depth) (C : List ECtxItem)
    (hrun : ∀ ql γ, Runs r (X ql) ql γ ℓ d) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L initDepth }}}
        hl(v(&init) #()) @ i
      l{{{ (ql : Val) (γ : QueueName), RET ql; threadExpr i C hl(&ql) ∗ thKids i G ∗
        thCarriers i G ∗ isTaskQueueOf r (X ql) ql γ ℓ d }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold init
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Queue.init) #()) HT
  gas_unit HB : Queue.Budgeted.initDepth
  iapply Queue.Budgeted.init_spec L (fun ql => taskElem r (X ql) ℓ d) i G _ $$ [HT HG HB]
  · iframe
  iintro %ql %γ ⟨HT, HG, IQI⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  imod Budget.new_paid ⊤ (.thread i) G G ℓ (initCost d) $$ [] HK HG with
    ⟨%gj, %hgj, HK, HG, Kgj, Agj, -, Pgj, #Wgj⟩
  · iapply Par.le_thread
  imod Queue.Budgeted.isQueue_initialize ⊤ ql γ ℓ (taskElem r (X ql) ℓ d) gj $$ IQI Kgj Wgj
    Agj with ⟨#IQ, Wk⟩
  icases (Budget.paid_seq _ _).1 $$ Pgj with ⟨HGj, Pgj⟩
  ihave HGj := (Budget.paid_gas _).1 $$ HGj
  icases (Budget.paid_seq _ _).1 $$ Pgj with ⟨Uw, Ut⟩
  ihave Uw := (Budget.paid_call _).1 $$ Uw
  ihave Ut := (Budget.paid_call _).1 $$ Ut
  lwp_bind hl(fork(v(&worker) v(&ql))) HT
  have hsub : ({gj} : OblIds) ⊆ G.insert gj := fun z hz => by
    rw [LawfulSet.mem_singleton] at hz
    subst hz
    exact Std.ExtTreeSet.mem_insert_self
  gas_unit HU at 0
  imod Budget.unit_fork_step hsub _ $$ HU with ⟨HF, Hmv⟩
  iapply lwp_fork (G := G.insert gj) (R := ∅) {gj}
    iprop(Budget.unit {gj} ℓ workerDepth ∗ Budget.unit {gj} ℓ d ∗ Queue.worker γ gj)
    hl(v(&worker) v(&ql)) hsub $$ [] [HT HK HG HF Hmv Uw Ut Wk]
  · iintro %j %Φ' !> ⟨HTj, -, HKj, HGj, Uw, Ut, Wk⟩ -
    iapply worker_spec r (X ql) true j {gj} γ ℓ d ql [] (hrun ql γ) $$ [HTj HKj HGj Uw Ut Wk]
    · simp only [↓reduceIte]
      iframe HTj HKj HGj
      isplitl [Uw Ut Wk]
      · iexists gj
        isplitr
        · ipureintro
          exact ⟨rfl, hℓ⟩
        iframe
      · unfold isTaskQueueOf
        iexact IQ
    iintro H
    iexfalso
    iexact H
  · iframe HT HK Uw Ut Wk Hmv
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨HG, -⟩, HK⟩
  have hdiff : ∀ z, z ∈ G.insert gj \ {gj} ↔ z ∈ G := by
    intro z
    simp only [Std.ExtTreeSet.mem_diff_iff, Std.ExtTreeSet.mem_insert, LawfulSet.mem_singleton]
    grind
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  iapply lwp_value'
  iapply HΦ
  iframe HT HK HG
  unfold isTaskQueueOf
  iexact IQ

end Specs

/-! ## The specification of `putTask`

`putTask` is a higher-order operation: its task is client code against the specification. -/

section PutSpec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF] (r : GF.I)

/-- `putTask ql f a` on the queue `ql` at layer `ℓ` for tasks of the depth `d`, called at `⊤`
with units at a layer `L` above the lock's: the precondition of `putTask_spec` without the
queue's handle, the task being in the family `W` of the caller. -/
abbrev putSpec (ql : Val) (ℓ : Layer) (d : Depth) : lwp.CallSpec Exp Val GF :=
  .triples (A := Layer × OblIds × Parent × OblIds × OblIds × Val × Val × List ECtxItem)
    (fun W (L, G, p, K, B, f, a, C) i =>
      iprop(⌜Queue.Budgeted.lockLayer < L⌝ ∗ threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗
        thKids i G ∗ thCarriers i G ∗ Budget.unit G L putTaskDepth ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
        Budget.seed B ℓ.succ.succ ∗ isTask r W ℓ d f a B))
    (fun (_, _, _, _, _, f, a, _) => hl(v(&putTask) v(&ql) v(&f) v(&a))) (fun _ => ⊤)
    (fun (_, G, p, K, B, _, _, C) i v => iprop(⌜v = hl_val(#())⌝ ∗ threadExpr i C hl(#()) ∗
      thKids i G ∗ thCarriers i G ∗ Par.kids p (K \ B)))
    fun _ _ h (_, _, _, _, _, f, a, _) _ =>
      sep_mono_right <| sep_mono_right <| sep_mono_right <| sep_mono_right <| sep_mono_right <|
        sep_mono_right <| sep_mono_right <| sep_mono_right <|
          Task.Budgeted.isTask_mono r (Lattice.pi_le_iff_entails.2 h) ℓ d f a _

omit [TicketLockG GF] [QueueG GF] in
/-- **A call of `putTask`** against any `J` that contains `putSpec r ql ℓ d`, with units at a
layer `L` above the lock's: the task is in the family of the caller's judgment at its guarded
hypothesis. -/
theorem putSpec_call (ql : Val) (ℓ : Layer) (d : Depth) {J : lwp.CallSpec Exp Val GF}
    [hJ : (putSpec r ql ℓ d).Sub J] {r₁ g₁ : lwp.Hyp Exp Val GF} (L : Layer)
    (h : Queue.Budgeted.lockLayer < L) (i : ThreadId) (G : OblIds) (p : Parent) (K B : OblIds)
    (f a : Val) (C : List ECtxItem) :
    ⊢@{IProp GF} l⟦J⟧⟨r₁, g₁⟩{{{ threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗
          thKids i G ∗ thCarriers i G ∗ Budget.unit G L putTaskDepth ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
          Budget.seed B ℓ.succ.succ ∗ isTask r (lwp.judgment .NotStuck J g₁ g₁) ℓ d f a B }}}
        hl(v(&putTask) v(&ql) v(&f) v(&a)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ B) }}} := by
  iintro %Φ !> ⟨HT, HKi, HG, HB, HK, %hBK, HFB, Htask⟩ HΦ
  iapply lwp.CallSpec_gen.lwp_call_triples hJ.le (L, G, p, K, B, f, a, C) Std.LawfulSet.subset_refl
    rfl
  isplitl [HT HKi HG HB HK HFB Htask]
  · dsimp only
    iframe
    isplitr
    · ipureintro
      exact h
    · ipureintro
      exact hBK
  · dsimp only
    iintro %v ⟨%hv, Hpost⟩
    subst hv
    iapply HΦ $$ Hpost

/-- Client code against the specification of `putTask` on `ql`: the family of the queue's
tasks. -/
abbrev taskQ (ql : Val) (ℓ : Layer) (d : Depth) : lwp.Hyp Exp Val GF :=
  lwp.client .NotStuck (putSpec r ql ℓ d)

/-- A task queue whose tasks are client code against its `putTask`. -/
abbrev isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) : IProp GF :=
  isTaskQueueOf r (taskQ r ql ℓ d) ql γ ℓ d

/-- **The queue implements `putTask`**, with the handle of a queue whose tasks are in a family
that contains the client code. -/
theorem putSpec_implementedBy (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) :
    (putSpec r ql ℓ d).ImplementedBy .NotStuck (fun X => isTaskQueueOf r X ql γ ℓ d) :=
  .triples fun W ⟨L, G, p, K, B, f, a, C⟩ i => by
    dsimp only
    iintro ⟨#IQ, %hL, HT, HKi, HG, HB, HK, %hBK, HFB, Htask⟩
    iapply putTask_spec r W L hL i G p K B γ ℓ d ql f a C $$ [HT HKi HG HB HK HFB Htask]
    · iframe
      isplitr
      · ipureintro
        exact hBK
      · iexact IQ
    iintro Hpost
    isplitr
    · ipureintro
      rfl
    iexact Hpost

/-- **Closing the specification of `putTask`**: client code against it, with the handle of the
queue whose tasks are client code against it, is a plain `lWP`. -/
theorem putSpec_close (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) {i : ThreadId}
    {E : CoPset} {e : Exp} {Φ : Val → IProp GF} :
    isTaskQueue r ql γ ℓ d ∗ lWP[putSpec r ql ℓ d] e @ i; E {{ Φ }} ⊢ lWP e @ i; E {{ Φ }} :=
  (putSpec_implementedBy r ql γ ℓ d).close_empty

/-- The tasks of a queue run with its handle. -/
theorem runs_taskQ (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) :
    Runs r (taskQ r ql ℓ d) ql γ ℓ d :=
  fun _ _ _ _ => putSpec_close r ql γ ℓ d

end PutSpec

/-! ## Temporal guarantees

A task queue guarantees what its queue does, as in `Lantana.HeapLang.Examples.TaskQueue`. -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [QueueG GF] [FairChoices Idx] (r : GF.I)

theorem guar_isTaskQueueOf (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName) (ℓ : Layer)
    (d : Depth) : ⊢@{IProp GF} isTaskQueueOf r X ql γ ℓ d ⊨ₜ taskQueueTrSpec ql :=
  Queue.Budgeted.guar_isQueue ql γ ℓ _

/-- Clients see the task queue's guarantee, not its invariant. -/
instance intoGuarAt_isTaskQueueOf (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName)
    (ℓ : Layer) (d : Depth) {s : GF.I} [RankLe (Rank.succ (Rank.succ r)) s] :
    IntoGuarAt (Expr := Exp) (State := State) s (isTaskQueueOf r X ql γ ℓ d)
      (taskQueueTrSpec ql) :=
  .mono_rank (r := Rank.succ (Rank.succ r)) ⟨guar_isTaskQueueOf r X ql γ ℓ d⟩

end Guarantee

end Lantana.HeapLang.Examples.TaskQueue.Budgeted
