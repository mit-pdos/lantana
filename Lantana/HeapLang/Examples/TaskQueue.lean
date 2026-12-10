/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Coind
public import Lantana.HeapLang.Examples.Queue
public import Lantana.HeapLang.Examples.Task

/-! # A task queue, run by a forked worker thread

The task queue of §7.3 of the paper: a queue (`Lantana.HeapLang.Examples.Queue`) of tasks
`(f, a)`, with `putTask q f a`, `runTask q` and a worker thread running `runTask` forever, forked
by `init`. A task queue `isTaskQueue r ql γ ℓ` (rank `succ (succ r)`) stores each task with its
resource and the pure fact that the task is in the class `queueTasks r ql ℓ` (`Task.TaskClass`):
its resource fits at `r`, and its triple holds from the permission to put tasks of the class
(`putPerm`), which the queue's handle gives (`putPerm_of_isTaskQueue`). `runTask` runs a dequeued
task with the fuel of its container, lifted to the task's layer, then discharges the container.
Guarantee: `taskQueueTrSpec`, `guar_isTaskQueue`, `release_progress`.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueue

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock (TicketLockG vLock releaseProgress)
open Lantana.HeapLang.Examples.Queue (QueueG QueueName isQueue isQueueInit queueTrSpec dequeueRes
  vQueue)
open Lantana.HeapLang.Examples.Task (TaskPred TaskClass TaskContract isTaskOf taskAt)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The program -/

/-- `λ q f a, enqueue q (f, a)`. -/
def putTask : Val := hl_val(λ q f a, v(&Queue.enqueue) q (f, a))

/-- `λ q, match dequeue q with none => () | some fa => (fst fa) (snd fa)`. -/
def runTask : Val :=
  hl_val(λ q, match v(&Queue.dequeue) q with | none() => #() | some(fa) => (fst(fa)) (snd(fa)))

/-- `rec loop q := runTask q; loop q`. -/
def worker : Val := hl_val(rec loop q := v(&runTask) q; loop q)

/-- `λ _, let q := Queue.init (); fork (worker q); q`. -/
def init : Val := hl_val(λ _, let q := v(&Queue.init) #(); fork(v(&worker) q); q)

/-! ## The task queue -/

section Defs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] (r : GF.I)

/-- The permission to put tasks of the class `J` into the queue `ql` at layer `ℓ`: the triple of
`putTask` without the queue's handle, at the measure `μp`. -/
def putPerm (ql : Val) (ℓ : Layer) (μp : Measure) (J : TaskPred GF Layer) : IProp GF :=
  iprop(∀ (i : ThreadId) (G : OblIds) (p : Parent) (K B : OblIds) (f a : Val)
      (C : List ECtxItem),
    l{{{ threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 1 μp) ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
          ([∗set] b ∈ B, Obl.fuel b ℓ.succ.succ 1) ∗ isTaskOf J ℓ f a B }}}
      hl(v(&putTask) v(&ql) v(&f) v(&a)) @ i
    l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
      Par.kids p (K \ B) }}})

instance putPerm_persistent (ql : Val) (ℓ : Layer) (μp : Measure) (J : TaskPred GF Layer) :
    Persistent (putPerm ql ℓ μp J) := by
  unfold putPerm; infer_instance

/-- A permission for a class is one for every smaller class. -/
theorem putPerm_anti (ql : Val) (ℓ : Layer) (μp : Measure) {J J' : TaskPred GF Layer}
    (h : TaskPred.Subset J J') : putPerm ql ℓ μp J' ⊢ putPerm ql ℓ μp J := by
  unfold putPerm
  iintro #H %i %G %p %K %B %f %a %C %Φ !> ⟨HT, HKi, HG, HF, HK, %hBK, HFB, Htask⟩ HΦ
  iapply H $$ %i %G %p %K %B %f %a %C %Φ [HT HKi HG HF HK HFB Htask] HΦ
  iframe HT HKi HG HF HK HFB
  isplitr
  · ipureintro
    exact hBK
  iapply Task.isTaskOf_mono h $$ Htask

/-- The tasks of the queue `ql` at layer `ℓ`: the class of the contract relative to the
permission to put them, with resources that fit at `r`. -/
abbrev queueTasks (ql : Val) (ℓ : Layer) : TaskPred GF Layer :=
  TaskClass (TaskContract r (putPerm ql ℓ))

theorem taskContract_putPerm_mono (ql : Val) (ℓ : Layer) :
    TaskPred.Mono (TaskContract r (putPerm (GF := GF) ql ℓ)) :=
  Task.taskContract_mono fun μp _ _ h => putPerm_anti ql ℓ μp h

/-- The elements of a task queue: tasks `(f, a)` of the class `queueTasks r ql ℓ` below the
layer `ℓ`, with their resources. -/
def taskElem (ql : Val) (ℓ : Layer) (v : Val) (B : OblIds) : IProp GF :=
  iprop(∃ f a : Val, ⌜v = hl_val((&f, &a))⌝ ∗ isTaskOf (queueTasks r ql ℓ) ℓ f a B)

instance taskElem_hasRank (ql : Val) (ℓ : Layer) (v : Val) (B : OblIds) :
    HasRank (taskElem r ql ℓ v B) r :=
  ⟨Fits.exists fun _ => Fits.exists fun _ => fits_pure_sep fun _ =>
    Task.fits_isTaskOf (fun _ _ _ _ _ h => Task.TaskClass.fits (fun _ _ _ _ _ _ h' => h'.1) h)
      _ _ _ _⟩

variable [TicketLockG GF] [QueueG GF]

/-- A task queue: a queue of tasks of the class `queueTasks r ql ℓ`. -/
def isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) : IProp GF :=
  isQueue ql γ ℓ (taskElem r ql ℓ)

instance isTaskQueue_hasRank (ql : Val) (γ : QueueName) (ℓ : Layer) :
    HasRank (isTaskQueue r ql γ ℓ) (Rank.succ (Rank.succ r)) := by
  unfold isTaskQueue; infer_instance

instance isTaskQueue_persistent (ql : Val) (γ : QueueName) (ℓ : Layer) :
    Persistent (isTaskQueue r ql γ ℓ) := by
  unfold isTaskQueue; infer_instance

end Defs

/-! ## Specifications -/

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF] [FullDomain GF] (r : GF.I)

/-- Putting a task: its obligations `B` move into the queue. -/
theorem putTask_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (p : Parent)
    (K B : OblIds) (γ : QueueName) (ℓ : Layer) (ql f a : Val) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
          ([∗set] b ∈ B, Obl.fuel b ℓ.succ.succ 1) ∗ isTaskOf (queueTasks r ql ℓ) ℓ f a B ∗
          isTaskQueue r ql γ ℓ }}}
        hl(v(&putTask) v(&ql) v(&f) v(&a)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ B) }}} := by
  obtain ⟨μe, he⟩ := Queue.enqueue_spec (GF := GF)
  refine ⟨100 + μe, fun i G p K B γ ℓ ql f a C => ?_⟩
  iintro %Φ !> ⟨HT, HKi, HG, HF, HK, %hBK, HFB, Htask, #IQ⟩ HΦ
  icases (Obl.fuel_add_set G _ 100 μe).mp $$ HF with ⟨HF, Fe⟩
  ihave HF := Obl.fuels_init G 100 _ $$ HF
  unfold putTask
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  iapply he i G p K B (taskElem r ql ℓ) γ ℓ ql hl_val((&f, &a)) C $$ [HT HKi HG Fe HK HFB Htask]
  · iframe HT HKi HG Fe HK HFB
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
theorem putPerm_of_isTaskQueue : ∃ μ : Measure, ∀ (ql : Val) (γ : QueueName) (ℓ : Layer),
    isTaskQueue r ql γ ℓ ⊢@{IProp GF} putPerm ql ℓ μ (queueTasks r ql ℓ) := by
  obtain ⟨μ, hp⟩ := putTask_spec (GF := GF) r
  refine ⟨μ, fun ql γ ℓ => ?_⟩
  unfold putPerm
  iintro #IQ %i %G %p %K %B %f %a %C %Φ !> ⟨HT, HKi, HG, HF, HK, %hBK, HFB, Htask⟩ HΦ
  iapply hp i G p K B γ ℓ ql f a C $$ %Φ [HT HKi HG HF HK HFB Htask] HΦ
  iframe HT HKi HG HF HK HFB Htask IQ
  ipureintro
  exact hBK

/-- Running a task, if any: the dequeued task runs with one unit of fuel at layer `ℓ` of each
child of the thread (lifted to the task's layer), then its container is discharged. The worker
(`b = true`) renews its inbox. -/
theorem runTask_spec : ∃ μ : Measure, ∀ (m : Measure) (b : Bool) (wg : OblId)
    (i : ThreadId) (G : OblIds) (γ : QueueName) (ℓ : Layer) (ql : Val) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&runTask) v(&ql)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ ([∗set] g ∈ G, Obl.fuel g ℓ 1) ∗
          (if b then Queue.worker γ wg else iprop(True)) ∗ isTaskQueue r ql γ ℓ }}}
        hl(v(&runTask) v(&ql)) @ i
      l{{{ (rv : Val), RET rv; threadExpr i C hl(&rv) ∗
        (if b then iprop(∃ ng : OblId, thKids i (G.insert ng) ∗ thCarriers i (G.insert ng) ∗
          ⌜ng ∉ G⌝ ∗ Queue.worker γ ng ∗ oblKids wg ∅ ∗ Obl.assigned wg 1 ∗ Obl.fuel ng ℓ m)
        else iprop(thKids i G ∗ thCarriers i G)) }}} := by
  obtain ⟨μd, hd⟩ := Queue.dequeue_spec (GF := GF)
  obtain ⟨μp, hput⟩ := putPerm_of_isTaskQueue (GF := GF) r
  refine ⟨100 + μd, fun m b wg i G γ ℓ ql C => ?_⟩
  iintro %Φ !> ⟨HT, HK, HG, HF, Ft, HW, #IQ⟩ HΦ
  icases (Obl.fuel_add_set G _ 100 μd).mp $$ HF with ⟨HF, Fd⟩
  ihave HF := Obl.fuels_init G 100 _ $$ HF
  unfold runTask
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Queue.dequeue) v(&ql)) HT
  iapply hd (m + ((99 : Nat) : Measure) + 1) b wg i G (taskElem r ql ℓ) γ ℓ ql _ $$
    [HT HK HG Fd HW]
  · iframe HT HK HG Fd HW
    iunfold isTaskQueue at IQ
    iexact IQ
  iintro %x ⟨HT, Hx⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  ihave %hx := Queue.dequeueRes_cases _ _ _ _ _ _ _ _ x $$ Hx
  rcases hx with rfl | ⟨v, rfl⟩
  · -- No task.
    cases b with
    | false =>
      simp only [dequeueRes, Bool.false_eq_true, ↓reduceIte]
      icases Hx with ⟨HK, HG⟩
      lwp_step HT HG HF
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_step HT HG HF
      lwp_expr_simp
      iapply lwp_value'
      iapply HΦ
      iframe
    | true =>
      simp only [dequeueRes, ↓reduceIte]
      icases Hx with ⟨%ng, HK, HG, %hng, HW, Kwg, Awg, Fng⟩
      icases (Obl.fuel_add ng ℓ _ 1).mp $$ Fng with ⟨Fng, -⟩
      icases (Obl.fuel_add ng ℓ m _).mp $$ Fng with ⟨Fng, Fng99⟩
      ihave HF := Obl.fuels_insert G ng ℓ _ $$ Fng99 HF
      lwp_step HT HG HF
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_step HT HG HF
      lwp_expr_simp
      iapply lwp_value'
      iapply HΦ
      iframe HT
      iexists ng
      iframe
      ipureintro
      exact hng
  · -- A task `f a` of the class: its triple comes from the permission that the handle gives,
    -- and it runs with the fuel of the children of the thread, among them its container `g`.
    simp only [dequeueRes]
    icases Hx with ⟨%g, %B, Htask, Kg, Ag, Fg, %hg, Hb⟩
    unfold taskElem isTaskOf
    icases Htask with ⟨%f, %a, %hv, %ℓt, %P, %hlt, %hJ, HP⟩
    subst hv
    obtain ⟨μt, hTask⟩ := (TaskClass.contract (taskContract_putPerm_mono r ql ℓ) hJ).2 μp
    ihave #Hput := hput ql γ ℓ $$ IQ
    ihave #Task := hTask $$ Hput
    icases (Obl.fuel_add g ℓ _ 1).mp $$ Fg with ⟨Fg, Fg1⟩
    icases (Obl.fuel_add g ℓ m _).mp $$ Fg with ⟨-, Fg99⟩
    ihave HF := Obl.fuels_insert G g ℓ _ $$ Fg99 HF
    ihave Ft := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g ℓ 1) hg).mpr $$ [Fg1 Ft]
    · iframe Fg1 Ft
    have hgg : g ∈ G.insert g := Std.ExtTreeSet.mem_insert_self
    iunfold taskAt at Task
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hb with ⟨HK, Hb⟩
      lwp_step HT Hb HF
      lwp_step HT Hb HF
      lwp_expr_simp
      lwp_step HT Hb HF
      lwp_expr_simp
      lwp_step HT Hb HF
      lwp_step HT Hb HF
      lwp_expr_simp
      imod Obl.fuel_extend_set (G.insert g) hlt μt $$ Ft with Ft
      iapply lwp_mupd
      iapply Task $$ %i %(G.insert g) %(Parent.obl g) %B %C [HT HK Hb Ft Kg HP]
      · iframe HT HK Hb Ft Kg HP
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
      icases Hb with ⟨%ng, HK, HG, %⟨hng, hgn⟩, HW, Kwg, Awg, Fng⟩
      have hng' : ng ∉ G.insert g := by
        simp only [Std.ExtTreeSet.mem_insert]
        grind
      icases (Obl.fuel_add ng ℓ _ 1).mp $$ Fng with ⟨Fng, Fng1⟩
      icases (Obl.fuel_add ng ℓ m _).mp $$ Fng with ⟨Fng, Fng99⟩
      ihave HF := Obl.fuels_insert (G.insert g) ng ℓ _ $$ Fng99 HF
      ihave Ft := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g ℓ 1) hng').mpr $$ [Fng1 Ft]
      · iframe Fng1 Ft
      lwp_step HT HG HF
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_step HT HG HF
      lwp_step HT HG HF
      lwp_expr_simp
      imod Obl.fuel_extend_set ((G.insert g).insert ng) hlt μt $$ Ft with Ft
      iapply lwp_mupd
      iapply Task $$ %i %((G.insert g).insert ng) %(Parent.obl g) %B %C [HT HK HG Ft Kg HP]
      · iframe HT HK HG Ft Kg HP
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
      iframe HW Kwg Awg Fng
      isplitl [HK]
      · iapply Par.kids_congr hge $$ HK
      isplitl [HG]
      · iapply Th.carriers_congr hge $$ HG
      · ipureintro
        exact hng

/-- The worker runs tasks forever (it never returns: the postcondition is `False`). With its
inbox `g` (`b = true`), each iteration renews the inbox, whose fuel pays for the iteration;
without (`G = ∅`), it pays nothing. By coinduction. -/
theorem worker_spec : ∃ μ : Measure, ∀ (b : Bool) (i : ThreadId) (G : OblIds) (γ : QueueName)
    (ℓ : Layer) (ql : Val) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&worker) v(&ql)) ∗ thKids i G ∗ thCarriers i G ∗
          (if b then iprop(∃ g : OblId, ⌜G = {g} ∧ 1 ≤ ℓ⌝ ∧ (Obl.fuel g ℓ μ ∗ Queue.worker γ g))
           else iprop(⌜G = ∅⌝)) ∗ isTaskQueue r ql γ ℓ }}}
        hl(v(&worker) v(&ql)) @ i
      l{{{ RET hl_val(#()); iprop(False) }}} := by
  obtain ⟨μr, hr⟩ := runTask_spec (GF := GF) r
  refine ⟨((10 : Nat) : Measure) + (μr + 1), fun b i G γ ℓ ql C => ?_⟩
  iintro %Φ !> ⟨HT, HK, HG, HW, #IQ⟩ -
  cases b with
  | true =>
    simp only [↓reduceIte]
    icases HW with ⟨%g, %⟨hG, hℓ⟩, Fg, Wk⟩
    subst hG
    lwp_coind as IH generalizing %g
    icases (Obl.fuel_add g ℓ _ _).mp $$ Fg with ⟨Fs, Fr⟩
    ihave Fs : Obl.fuels {g} ((10 : Nat) : Measure) $$ [Fs]
    · unfold Obl.fuels
      iapply BigSepS.bigSepS_singleton.mpr
      iexists ℓ
      iexact Fs
    unfold worker
    lwp_step HT HG Fs
    lwp_expr_simp
    lwp_bind hl(v(&runTask) v(&ql)) HT
    icases (Obl.fuel_add g ℓ μr 1).mp $$ Fr with ⟨Fmr, F1⟩
    imod Obl.fuel_layer_mono (ℓ₁ := 1) g μr hℓ $$ Fmr with Fmr
    iapply hr (((2 : Nat) : Measure) + (((10 : Nat) : Measure) + (μr + 1))) true g i {g} γ ℓ
      ql _ $$ [HT HK HG Fmr F1 Wk]
    · simp only [↓reduceIte]
      iframe HT HK HG Wk IQ
      isplitl [Fmr]
      · iapply BigSepS.bigSepS_singleton.mpr
        iexact Fmr
      · iapply BigSepS.bigSepS_singleton.mpr
        iexact F1
    simp only [↓reduceIte]
    iintro %rv ⟨HT, %ng, HK, HG, %hng, Wk, Kg, Ag, Fng⟩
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
    icases (Obl.fuel_add ng ℓ _ _).mp $$ Fng with ⟨F2, Fng⟩
    ihave F2 : Obl.fuels {ng} ((2 : Nat) : Measure) $$ [F2]
    · unfold Obl.fuels
      iapply BigSepS.bigSepS_singleton.mpr
      iexists ℓ
      iexact F2
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    lwp_step HT HG F2
    lwp_step HT HG F2
    lwp_expr_simp
    iapply IH $$ %ng HT HK HG Fng Wk
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases HW with %hG
    subst hG
    lwp_coind as IH
    unfold worker
    ihave HF := Obl.fuels_empty (GF := GF) ((1 : Nat) : Measure)
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_bind hl(v(&runTask) v(&ql)) HT
    iapply hr 0 false 0 i ∅ γ ℓ ql _ $$ [HT HK HG]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iframe HT HK HG IQ
      isplitl []
      · iapply BigSepS.bigSepS_empty.mpr
        iempintro
      iapply BigSepS.bigSepS_empty.mpr
      iempintro
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro %rv ⟨HT, HK, HG⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    ihave HF := Obl.fuels_empty (GF := GF) ((2 : Nat) : Measure)
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    iapply IH $$ HT HK HG

/-- Creating a task queue at layer `ℓ ≥ 1`, with its worker thread. The worker's inbox is created
below this thread before the fork, and the fork moves it to the worker. -/
theorem init_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (ℓ : Layer)
    (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ ⌜1 ≤ ℓ⌝ }}}
        hl(v(&init) #()) @ i
      l{{{ (ql : Val) (γ : QueueName), RET ql; threadExpr i C hl(&ql) ∗ thKids i G ∗
        thCarriers i G ∗ isTaskQueue r ql γ ℓ }}} := by
  obtain ⟨μi, hi⟩ := Queue.init_spec (GF := GF)
  obtain ⟨μw, hw⟩ := worker_spec (GF := GF) r
  refine ⟨100 + μi, fun i G ℓ C => ?_⟩
  iintro %Φ !> ⟨HT, HK, HG, HF, %hℓ⟩ HΦ
  icases (Obl.fuel_add_set G _ 100 μi).mp $$ HF with ⟨HF, Fi⟩
  ihave HF := Obl.fuels_init G 100 _ $$ HF
  unfold init
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Queue.init) #()) HT
  iapply hi (fun ql => taskElem r ql ℓ) i G _ $$ [HT HG Fi]
  · iframe
  iintro %ql %γ ⟨HT, HG, IQI⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- The worker's inbox, at the queue's layer: a child of this thread until the fork moves it
  -- to the worker. It pays the fork step, its move, and the worker.
  imod Obl.new ⊤ (.thread i) G G ℓ (((1 : Nat) : Measure) + (((1 : Nat) : Measure) + μw))
    $$ [] HK HG with ⟨%gj, %hgj, HK, HG, Kgj, Agj, Fgj, #Wgj⟩
  · iapply Par.le_thread
  imod Queue.isQueue_initialize ⊤ ql γ ℓ (taskElem r ql ℓ) gj $$ IQI Kgj Wgj Agj with ⟨#IQ, Wk⟩
  icases (Obl.fuel_add gj _ _ _).mp $$ Fgj with ⟨F1, Fgj⟩
  icases (Obl.fuel_add gj _ _ _).mp $$ Fgj with ⟨Fmv, Fw⟩
  icases Obl.fuels_add 1 96 _ $$ HF with ⟨HF1, HF⟩
  ihave HF1 := Obl.fuels_insert _ gj ℓ _ $$ F1 HF1
  lwp_bind hl(fork(v(&worker) v(&ql))) HT
  have hsub : ({gj} : OblIds) ⊆ G.insert gj := fun z hz => by
    rw [LawfulSet.mem_singleton] at hz
    subst hz
    exact Std.ExtTreeSet.mem_insert_self
  iapply lwp_fork (G := G.insert gj) (R := ∅) {gj}
    iprop(Obl.fuel gj ℓ μw ∗ Queue.worker γ gj) hl(v(&worker) v(&ql)) hsub $$ []
    [HT HK HG HF1 Fmv Fw Wk]
  · -- The worker thread runs forever.
    iintro %j %Φ' !> ⟨HTj, -, HKj, HGj, Fw, Wk⟩ -
    iapply hw true j {gj} γ ℓ ql [] $$ [HTj HKj HGj Fw Wk]
    · simp only [↓reduceIte]
      iframe HTj HKj HGj
      isplitl [Fw Wk]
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
  · iframe HT HK Fw Wk
    isplitl [HG HF1]
    · iapply stepPre_nil $$ HG HF1
    · unfold Obl.fuels
      iapply BigSepS.bigSepS_singleton.mpr
      iexists _
      iexact Fmv
  iintro ⟨HT, ⟨HG, -⟩, HK⟩
  have hdiff : ∀ z, z ∈ G.insert gj \ {gj} ↔ z ∈ G := by
    intro z
    simp only [Std.ExtTreeSet.mem_diff_iff, Std.ExtTreeSet.mem_insert, LawfulSet.mem_singleton]
    grind
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  iapply lwp_value'
  iapply HΦ
  iframe HT HK HG
  unfold isTaskQueue
  iexact IQ

end Specs

/-! ## Temporal guarantees

A task queue guarantees what its queue does: the tasks are ghost resources with pure facts. That
every task runs is expressed by obligations. -/

section Guarantee

/-- The guarantee of a task queue: that of its queue. -/
def taskQueueTrSpec (ql : Val) : TrProp (EventCfg Exp State Empty) := queueTrSpec ql

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [QueueG GF] [FairChoices Idx] (r : GF.I)

theorem guar_isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) :
    ⊢@{IProp GF} isTaskQueue r ql γ ℓ ⊨ₜ taskQueueTrSpec ql :=
  Queue.guar_isQueue ql γ ℓ _

instance intoGuar_isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) :
    IntoGuar (Expr := Exp) (State := State) (isTaskQueue r ql γ ℓ) (taskQueueTrSpec ql) :=
  ⟨guar_isTaskQueue r ql γ ℓ⟩

end Guarantee

/-! ## Progress of the task queue's lock, at the level of traces -/

/-- Every `putTask` or `runTask` that takes the queue's lock eventually releases it. -/
theorem release_progress (ql : Val) (τ : Trace (EventCfg Exp State Empty))
    (h : taskQueueTrSpec ql τ) :
    ∃ lhptr ltptr next curr : Loc,
      ql = vQueue lhptr ltptr (vLock next curr) ∧ releaseProgress next curr τ :=
  Queue.release_progress ql τ h

end Lantana.HeapLang.Examples.TaskQueue
