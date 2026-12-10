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
depth `d`. A task queue `isTaskQueue r ql γ ℓ d` (rank `succ (succ r)`) stores each task with its
resource and the pure fact that it is in the class `queueTasks r ql ℓ d` of the contract
`Task.Budgeted.TaskContract` relative to the permission to put tasks (`putPerm`), which the
queue's handle gives (`putPerm_of_isTaskQueue`).  `runTask_spec` asks a unit of the depth `d` at
the queue's layer for the task, and the new obligations that `dequeue` returns pay their part
(`runTaskCost`).  `worker_spec` renews the worker's inbox on each pass (`workerCost`); `init_spec`
creates it with the units of the worker (`initCost`).  See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueue.Budgeted

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock (TicketLockG)
open Lantana.HeapLang.Examples.Queue (QueueG QueueName)
open Lantana.HeapLang.Examples.Task (TaskPred TaskClass isTaskOf)
open Lantana.HeapLang.Examples.Task.Budgeted (TaskContract taskAt)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depth of `putTask`, which calls `enqueue`. -/
abbrev putTaskDepth : Depth := Depth.above [Queue.Budgeted.enqueueDepth]

/-! ## The task queue -/

section Defs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] (r : GF.I)

/-- The permission to put tasks of the class `J` into the queue `ql` at layer `ℓ`: the triple of
`putTask` without the queue's handle. -/
def putPerm (ql : Val) (ℓ : Layer) (J : TaskPred GF Layer) : IProp GF :=
  iprop(∀ (L : Layer) (_ : Queue.Budgeted.lockLayer < L) (i : ThreadId) (G : OblIds)
      (p : Parent) (K B : OblIds) (f a : Val) (C : List ECtxItem),
    l{{{ threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L putTaskDepth ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
          Budget.seed B ℓ.succ.succ ∗ isTaskOf J ℓ f a B }}}
      hl(v(&putTask) v(&ql) v(&f) v(&a)) @ i
    l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
      Par.kids p (K \ B) }}})

instance putPerm_persistent (ql : Val) (ℓ : Layer) (J : TaskPred GF Layer) :
    Persistent (putPerm ql ℓ J) := by
  unfold putPerm; infer_instance

/-- A permission for a class is one for every smaller class. -/
theorem putPerm_anti (ql : Val) (ℓ : Layer) {J J' : TaskPred GF Layer}
    (h : TaskPred.Subset J J') : putPerm ql ℓ J' ⊢ putPerm ql ℓ J := by
  unfold putPerm
  iintro #H %L %hL %i %G %p %K %B %f %a %C %Φ !> ⟨HT, HKi, HG, HU, HK, %hBK, HFB, Htask⟩ HΦ
  iapply H $$ %L %hL %i %G %p %K %B %f %a %C %Φ [HT HKi HG HU HK HFB Htask] HΦ
  iframe HT HKi HG HU HK HFB
  isplitr
  · ipureintro
    exact hBK
  iapply Task.isTaskOf_mono h $$ Htask

/-- The tasks of the depth `d` of the queue `ql` at layer `ℓ`: the class of the contract relative
to the permission to put them, with resources that fit at `r`. -/
abbrev queueTasks (ql : Val) (ℓ : Layer) (d : Depth) : TaskPred GF Layer :=
  TaskClass (TaskContract r (putPerm ql ℓ) d)

theorem taskContract_putPerm_mono (ql : Val) (ℓ : Layer) (d : Depth) :
    TaskPred.Mono (TaskContract r (putPerm (GF := GF) ql ℓ) d) :=
  Task.Budgeted.taskContract_mono fun _ _ h => putPerm_anti ql ℓ h

/-- The elements of a task queue: tasks `(f, a)` of the class `queueTasks r ql ℓ d` below the
layer `ℓ`, with their resources. -/
def taskElem (ql : Val) (ℓ : Layer) (d : Depth) (v : Val) (B : OblIds) : IProp GF :=
  iprop(∃ f a : Val, ⌜v = hl_val((&f, &a))⌝ ∗ isTaskOf (queueTasks r ql ℓ d) ℓ f a B)

instance taskElem_hasRank (ql : Val) (ℓ : Layer) (d : Depth) (v : Val) (B : OblIds) :
    HasRank (taskElem r ql ℓ d v B) r :=
  ⟨Fits.exists fun _ => Fits.exists fun _ => fits_pure_sep fun _ =>
    Task.fits_isTaskOf (fun _ _ _ _ _ h => Task.TaskClass.fits (fun _ _ _ _ _ _ h' => h'.1) h)
      _ _ _ _⟩

variable [TicketLockG GF] [QueueG GF]

/-- A task queue: a queue of tasks of the class `queueTasks r ql ℓ d`. -/
def isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) : IProp GF :=
  Queue.Budgeted.isQueue ql γ ℓ (taskElem r ql ℓ d)

instance isTaskQueue_hasRank (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) :
    HasRank (isTaskQueue r ql γ ℓ d) (Rank.succ (Rank.succ r)) := by
  unfold isTaskQueue; infer_instance

instance isTaskQueue_persistent (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) :
    Persistent (isTaskQueue r ql γ ℓ d) := by
  unfold isTaskQueue; infer_instance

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
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF] [FullDomain GF] (r : GF.I)

/-- Putting a task: its obligations `B` move into the queue. -/
theorem putTask_spec (L : Layer) (h : Queue.Budgeted.lockLayer < L) (i : ThreadId)
    (G : OblIds) (p : Parent) (K B : OblIds) (γ : QueueName) (ℓ : Layer) (d : Depth)
    (ql f a : Val) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L putTaskDepth ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
          Budget.seed B ℓ.succ.succ ∗ isTaskOf (queueTasks r ql ℓ d) ℓ f a B ∗
          isTaskQueue r ql γ ℓ d }}}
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
  iapply Queue.Budgeted.enqueue_spec L h i G p K B (taskElem r ql ℓ d) γ ℓ ql hl_val((&f, &a)) C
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
    · iunfold isTaskQueue at IQ
      iexact IQ
  iintro ⟨HT, HKi, HG, HK⟩
  iapply HΦ
  iframe

/-- The handle of a task queue gives the permission to put tasks of its class. -/
theorem putPerm_of_isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) :
    isTaskQueue r ql γ ℓ d ⊢@{IProp GF} putPerm ql ℓ (queueTasks r ql ℓ d) := by
  unfold putPerm
  iintro #IQ %L %hL %i %G %p %K %B %f %a %C %Φ !> ⟨HT, HKi, HG, HU, HK, %hBK, HFB, Htask⟩ HΦ
  iapply putTask_spec r L hL i G p K B γ ℓ d ql f a C $$ %Φ [HT HKi HG HU HK HFB Htask] HΦ
  iframe HT HKi HG HU HK HFB Htask IQ
  ipureintro
  exact hBK

/-- Running a task, if any.  The task runs with the unit `Budget.unit G ℓ d` of the thread's bill,
at the queue's layer; the worker (`b = true`) gets a new inbox, which comes with the cost `κ`. -/
theorem runTask_spec (L : Layer) (h : Queue.Budgeted.lockLayer < L)
    (κ : Budget.Cost) (b : Bool) (wg : OblId) (i : ThreadId) (G : OblIds) (γ : QueueName)
    (ℓ : Layer) (d : Depth) (ql : Val) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&runTask) v(&ql)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L runTaskDepth ∗ Budget.unit G ℓ d ∗
          (if b then Queue.worker γ wg else iprop(True)) ∗ isTaskQueue r ql γ ℓ d }}}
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
  iapply Queue.Budgeted.dequeue_spec L h (runTaskCost d κ) b wg i G (taskElem r ql ℓ d) γ ℓ ql _
    $$ [HT HK HG HB HW]
  · iframe HT HK HG HB HW
    iunfold isTaskQueue at IQ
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
  · simp only [Queue.Budgeted.dequeueRes]
    icases Hx with ⟨%g, %B, Htask, Kg, Ag, Fg, Pg, %hg, Hb⟩
    unfold taskElem isTaskOf
    icases Htask with ⟨%f, %a, %hv, %Lt, %P, %hlt, %hJ, HP⟩
    subst hv
    have hTask := (TaskClass.contract (taskContract_putPerm_mono r ql ℓ d) hJ).2
    ihave #Task := hTask $$ [IQ]
    · iapply putPerm_of_isTaskQueue r ql γ ℓ d $$ IQ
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
    iunfold taskAt at Task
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
      iapply Task $$ %i %(G.insert g) %(Parent.obl g) %B %C [HT HK HG Ht Kg HP]
      · iframe HT HK HG Ht Kg HP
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
      iapply Task $$ %i %((G.insert g).insert ng) %(Parent.obl g) %B %C [HT HK HG Ht Kg HP]
      · iframe HT HK HG Ht Kg HP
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

/-- The worker runs tasks forever: with its inbox `g` (`b = true`), whose funds are at the queue's
layer, each pass renews the inbox with the units of the next pass; without (`G = ∅`), it pays
nothing. -/
theorem worker_spec (b : Bool) (i : ThreadId) (G : OblIds) (γ : QueueName) (ℓ : Layer)
    (d : Depth) (ql : Val) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&worker) v(&ql)) ∗ thKids i G ∗ thCarriers i G ∗
          (if b then iprop(∃ g : OblId, ⌜G = {g} ∧ Queue.Budgeted.lockLayer < ℓ⌝ ∧
              (Budget.unit {g} ℓ workerDepth ∗ Budget.unit {g} ℓ d ∗ Queue.worker γ g))
           else iprop(⌜G = ∅⌝)) ∗ isTaskQueue r ql γ ℓ d }}}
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
    iapply runTask_spec r ℓ hℓ (workerCost d) true g i {g} γ ℓ d ql _ $$ [HT HK HG HB Ht Wk]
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
    ihave HB := Budget.unit_empty (GF := GF) 2 workerDepth
    imod Budget.enter $$ HB with HGas
    unfold worker
    gas_step
    lwp_expr_simp
    lwp_bind hl(v(&runTask) v(&ql)) HT
    gas_unit HB : runTaskDepth
    ihave Ht := Budget.unit_empty (GF := GF) ℓ d
    iapply runTask_spec r 2 (by layer_lt) (.steps 0) false 0 i ∅ γ ℓ d ql _ $$ [HT HK HG HB Ht]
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

/-- Creating a task queue at a layer `ℓ` above the lock's, with its worker thread: the worker's
inbox is created at `ℓ` before the fork, which moves it to the worker. -/
theorem init_spec (L : Layer) (i : ThreadId) (G : OblIds) (ℓ : Layer)
    (hℓ : Queue.Budgeted.lockLayer < ℓ) (d : Depth) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L initDepth }}}
        hl(v(&init) #()) @ i
      l{{{ (ql : Val) (γ : QueueName), RET ql; threadExpr i C hl(&ql) ∗ thKids i G ∗
        thCarriers i G ∗ isTaskQueue r ql γ ℓ d }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold init
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Queue.init) #()) HT
  gas_unit HB : Queue.Budgeted.initDepth
  iapply Queue.Budgeted.init_spec L (fun ql => taskElem r ql ℓ d) i G _ $$ [HT HG HB]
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
  imod Queue.Budgeted.isQueue_initialize ⊤ ql γ ℓ (taskElem r ql ℓ d) gj $$ IQI Kgj Wgj Agj
    with ⟨#IQ, Wk⟩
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
    iapply worker_spec r true j {gj} γ ℓ d ql [] $$ [HTj HKj HGj Uw Ut Wk]
    · simp only [↓reduceIte]
      iframe HTj HKj HGj
      isplitl [Uw Ut Wk]
      · iexists gj
        isplitr
        · ipureintro
          exact ⟨rfl, hℓ⟩
        iframe
      · unfold isTaskQueue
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
  unfold isTaskQueue
  iexact IQ

end Specs

/-! ## Temporal guarantees

A task queue guarantees what its queue does, as in `Lantana.HeapLang.Examples.TaskQueue`. -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [QueueG GF] [FairChoices Idx] (r : GF.I)

theorem guar_isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) :
    ⊢@{IProp GF} isTaskQueue r ql γ ℓ d ⊨ₜ taskQueueTrSpec ql :=
  Queue.Budgeted.guar_isQueue ql γ ℓ _

/-- Clients see the task queue's guarantee, not its invariant. -/
instance intoGuar_isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (d : Depth) :
    IntoGuar (Expr := Exp) (State := State) (isTaskQueue r ql γ ℓ d) (taskQueueTrSpec ql) :=
  ⟨guar_isTaskQueue r ql γ ℓ d⟩

end Guarantee

end Lantana.HeapLang.Examples.TaskQueue.Budgeted
