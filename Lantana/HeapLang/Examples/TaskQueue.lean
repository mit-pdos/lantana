/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Closing
public import Lantana.ProgramLogic.Coind
public import Lantana.HeapLang.Examples.Queue
public import Lantana.HeapLang.Examples.Task

/-! # A task queue, run by a forked worker thread

The task queue of §7.3 of the paper: a queue (`Lantana.HeapLang.Examples.Queue`) of tasks
`(f, a)`, with `putTask q f a`, `runTask q` and a worker thread running `runTask` forever, forked
by `init`. A task is stored as the floor of its judgment in a family `X` (`Task.isTask`), and
`isTaskQueueOf r X ql γ ℓ` (rank `succ (succ r)`) is a queue of such tasks. The specifications
hold for every `X`; those that run a task ask that `X` runs with the queue's handle (`Runs`).
`runTask` runs a dequeued task with the fuel of its container, lifted to the task's layer, then
discharges the container.

**The specification of `putTask`.** `putSpec r ql ℓ` is `putTask ql f a` as a call
specification given by triples, at the measure `putMeasure r` of `putTask_spec`; its task is in
the family of the caller. The tasks of a queue are client code against it, `taskQ r ql ℓ`, and
`isTaskQueue r ql γ ℓ` is the queue of those tasks. `putSpec_call`: the call at any
specification that contains `putSpec`. `putSpec_implementedBy`: the queue implements `putSpec`
with its handle at the family of its tasks (`lwp.CallSpec_gen.ImplementedBy`); so client code
against `putSpec` with the queue's handle is a plain `lWP` (`putSpec_close`), and `taskQ` runs
(`runs_taskQ`). Guarantee: `taskQueueTrSpec`, `guar_isTaskQueueOf`, `release_progress`.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueue

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock (TicketLockG vLock releaseProgress)
open Lantana.HeapLang.Examples.Queue (QueueG QueueName isQueue isQueueInit queueTrSpec dequeueRes
  vQueue)
open Lantana.HeapLang.Examples.Task (isTask)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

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
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] (r : GF.I)

/-- The elements of a task queue: tasks `(f, a)` in the family `X` below the layer `ℓ`. -/
def taskElem (X : lwp.Hyp Exp Val GF) (ℓ : Layer) (v : Val) (B : OblIds) : IProp GF :=
  iprop(∃ f a : Val, ⌜v = hl_val((&f, &a))⌝ ∗ isTask r X ℓ f a B)

instance taskElem_hasRank (X : lwp.Hyp Exp Val GF) (ℓ : Layer) (v : Val) (B : OblIds) :
    HasRank (taskElem r X ℓ v B) r := by
  unfold taskElem; infer_instance

variable [TicketLockG GF] [QueueG GF]

/-- A task queue whose tasks are in the family `X`. -/
def isTaskQueueOf (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName) (ℓ : Layer) : IProp GF :=
  isQueue ql γ ℓ (taskElem r X ℓ)

instance isTaskQueueOf_hasRank (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName)
    (ℓ : Layer) : HasRank (isTaskQueueOf r X ql γ ℓ) (Rank.succ (Rank.succ r)) := by
  unfold isTaskQueueOf; infer_instance

instance isTaskQueueOf_persistent (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName)
    (ℓ : Layer) : Persistent (isTaskQueueOf r X ql γ ℓ) := by
  unfold isTaskQueueOf; infer_instance

/-- The family `X` runs with the queue's handle: what the library asks of the tasks it runs. -/
def Runs (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName) (ℓ : Layer) : Prop :=
  ∀ (i : ThreadId) (E : CoPset) (e : Exp) (Φ : Val → IProp GF),
    isTaskQueueOf r X ql γ ℓ ∗ X (i, E, e, Φ) ⊢ lWP e @ Stuckness.NotStuck; i; E {{ Φ }}

end Defs

/-! ## Specifications -/

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF] (r : GF.I)

/-- Putting a task in the family `X`: its obligations `B` move into the queue. -/
theorem putTask_spec : ∃ μ : Measure, ∀ (X : lwp.Hyp Exp Val GF) (i : ThreadId) (G : OblIds)
    (p : Parent) (K B : OblIds) (γ : QueueName) (ℓ : Layer) (ql f a : Val) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
          ([∗set] b ∈ B, Obl.fuel b ℓ.succ.succ 1) ∗ isTask r X ℓ f a B ∗
          isTaskQueueOf r X ql γ ℓ }}}
        hl(v(&putTask) v(&ql) v(&f) v(&a)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ B) }}} := by
  obtain ⟨μe, he⟩ := Queue.enqueue_spec (GF := GF)
  refine ⟨100 + μe, fun X i G p K B γ ℓ ql f a C => ?_⟩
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
  iapply he i G p K B (taskElem r X ℓ) γ ℓ ql hl_val((&f, &a)) C $$ [HT HKi HG Fe HK HFB Htask]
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
    · iunfold isTaskQueueOf at IQ
      iexact IQ
  iintro ⟨HT, HKi, HG, HK⟩
  iapply HΦ
  iframe

/-- Running a task, if any, of a queue whose tasks are in a family `X` that runs with the
queue's handle: the dequeued task (the floor of its judgment) runs with one unit of fuel at layer
`ℓ` of each child of the thread (lifted to the task's layer), then its container is discharged.
The worker (`b = true`) renews its inbox. -/
theorem runTask_spec : ∃ μ : Measure, ∀ (X : lwp.Hyp Exp Val GF) (m : Measure) (b : Bool)
    (wg : OblId) (i : ThreadId) (G : OblIds) (γ : QueueName) (ℓ : Layer) (ql : Val)
    (C : List ECtxItem), Runs r X ql γ ℓ →
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&runTask) v(&ql)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ ([∗set] g ∈ G, Obl.fuel g ℓ 1) ∗
          (if b then Queue.worker γ wg else iprop(True)) ∗ isTaskQueueOf r X ql γ ℓ }}}
        hl(v(&runTask) v(&ql)) @ i
      l{{{ (rv : Val), RET rv; threadExpr i C hl(&rv) ∗
        (if b then iprop(∃ ng : OblId, thKids i (G.insert ng) ∗ thCarriers i (G.insert ng) ∗
          ⌜ng ∉ G⌝ ∗ Queue.worker γ ng ∗ oblKids wg ∅ ∗ Obl.assigned wg 1 ∗ Obl.fuel ng ℓ m)
        else iprop(thKids i G ∗ thCarriers i G)) }}} := by
  obtain ⟨μd, hd⟩ := Queue.dequeue_spec (GF := GF)
  refine ⟨100 + μd, fun X m b wg i G γ ℓ ql C hrun => ?_⟩
  iintro %Φ !> ⟨HT, HK, HG, HF, Ft, HW, #IQ⟩ HΦ
  icases (Obl.fuel_add_set G _ 100 μd).mp $$ HF with ⟨HF, Fd⟩
  ihave HF := Obl.fuels_init G 100 _ $$ HF
  unfold runTask
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Queue.dequeue) v(&ql)) HT
  iapply hd (m + ((99 : Nat) : Measure) + 1) b wg i G (taskElem r X ℓ) γ ℓ ql _ $$
    [HT HK HG Fd HW]
  · iframe HT HK HG Fd HW
    iunfold isTaskQueueOf at IQ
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
  · -- A task `f a`: the floor of its judgment in `X`; it runs with the queue's handle
    -- (`Runs`) and the fuel of the children of the thread, among them its container `g`.
    simp only [dequeueRes]
    icases Hx with ⟨%g, %B, Htask, Kg, Ag, Fg, %hg, Hb⟩
    unfold taskElem Task.isTask
    icases Htask with ⟨%f, %a, %hv, %ℓt, %hlt, %μt, Task⟩
    subst hv
    imod Task
    iunfold Task.taskAt at Task
    icases (Obl.fuel_add g ℓ _ 1).mp $$ Fg with ⟨Fg, Fg1⟩
    icases (Obl.fuel_add g ℓ m _).mp $$ Fg with ⟨-, Fg99⟩
    ihave HF := Obl.fuels_insert G g ℓ _ $$ Fg99 HF
    ihave Ft := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g ℓ 1) hg).mpr $$ [Fg1 Ft]
    · iframe Fg1 Ft
    have hgg : g ∈ G.insert g := Std.ExtTreeSet.mem_insert_self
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
      iapply lwp_wand $$ [HT HK Hb Ft Kg Task]
      · iapply (hrun i ⊤ _ _)
        isplitr
        · iexact IQ
        iapply Task $$ %i %(G.insert g) %(Parent.obl g) %B %C
        iframe HT HK Hb Ft Kg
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
      iapply lwp_wand $$ [HT HK HG Ft Kg Task]
      · iapply (hrun i ⊤ _ _)
        isplitr
        · iexact IQ
        iapply Task $$ %i %((G.insert g).insert ng) %(Parent.obl g) %B %C
        iframe HT HK HG Ft Kg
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

/-- The worker runs tasks forever (it never returns: the postcondition is `False`), for tasks in
a family that runs with the queue's handle. With its inbox `g` (`b = true`), each iteration
renews the inbox, whose fuel pays for the iteration; without (`G = ∅`), it pays nothing. By
coinduction. -/
theorem worker_spec : ∃ μ : Measure, ∀ (X : lwp.Hyp Exp Val GF) (b : Bool) (i : ThreadId)
    (G : OblIds) (γ : QueueName) (ℓ : Layer) (ql : Val) (C : List ECtxItem), Runs r X ql γ ℓ →
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&worker) v(&ql)) ∗ thKids i G ∗ thCarriers i G ∗
          (if b then iprop(∃ g : OblId, ⌜G = {g} ∧ 1 ≤ ℓ⌝ ∧ (Obl.fuel g ℓ μ ∗ Queue.worker γ g))
           else iprop(⌜G = ∅⌝)) ∗ isTaskQueueOf r X ql γ ℓ }}}
        hl(v(&worker) v(&ql)) @ i
      l{{{ RET hl_val(#()); iprop(False) }}} := by
  obtain ⟨μr, hr⟩ := runTask_spec (GF := GF) r
  refine ⟨((10 : Nat) : Measure) + (μr + 1), fun X b i G γ ℓ ql C hrun => ?_⟩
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
    iapply hr X (((2 : Nat) : Measure) + (((10 : Nat) : Measure) + (μr + 1))) true g i {g} γ ℓ
      ql _ hrun $$ [HT HK HG Fmr F1 Wk]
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
    ihave HF := Obl.fuels_empty ((1 : Nat) : Measure)
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_bind hl(v(&runTask) v(&ql)) HT
    iapply hr X 0 false 0 i ∅ γ ℓ ql _ hrun $$ [HT HK HG]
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
    ihave HF := Obl.fuels_empty ((2 : Nat) : Measure)
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    iapply IH $$ HT HK HG

/-- Creating a task queue at layer `ℓ ≥ 1`, with its worker thread, for tasks in a family
`X ql` that may depend on the queue and runs with the queue's handle. The worker's inbox is
created below this thread before the fork, and the fork moves it to the worker. -/
theorem init_spec : ∃ μ : Measure, ∀ (X : Val → lwp.Hyp Exp Val GF) (i : ThreadId) (G : OblIds)
    (ℓ : Layer) (C : List ECtxItem), (∀ ql γ, Runs r (X ql) ql γ ℓ) →
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ ⌜1 ≤ ℓ⌝ }}}
        hl(v(&init) #()) @ i
      l{{{ (ql : Val) (γ : QueueName), RET ql; threadExpr i C hl(&ql) ∗ thKids i G ∗
        thCarriers i G ∗ isTaskQueueOf r (X ql) ql γ ℓ }}} := by
  obtain ⟨μi, hi⟩ := Queue.init_spec (GF := GF)
  obtain ⟨μw, hw⟩ := worker_spec (GF := GF) r
  refine ⟨100 + μi, fun X i G ℓ C hrun => ?_⟩
  iintro %Φ !> ⟨HT, HK, HG, HF, %hℓ⟩ HΦ
  icases (Obl.fuel_add_set G _ 100 μi).mp $$ HF with ⟨HF, Fi⟩
  ihave HF := Obl.fuels_init G 100 _ $$ HF
  unfold init
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Queue.init) #()) HT
  iapply hi (fun ql => taskElem r (X ql) ℓ) i G _ $$ [HT HG Fi]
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
  imod Queue.isQueue_initialize ⊤ ql γ ℓ (taskElem r (X ql) ℓ) gj $$ IQI Kgj Wgj Agj
    with ⟨#IQ, Wk⟩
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
    iapply hw (X ql) true j {gj} γ ℓ ql [] (hrun ql γ) $$ [HTj HKj HGj Fw Wk]
    · simp only [↓reduceIte]
      iframe HTj HKj HGj
      isplitl [Fw Wk]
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
  unfold isTaskQueueOf
  iexact IQ

end Specs

/-! ## The specification of `putTask`

`putTask` is a higher-order operation: its task is client code against the specification. -/

section PutSpec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF] (r : GF.I)

/-- The measure of `putTask` (`putTask_spec`). -/
def putMeasure : Measure := Classical.choose (putTask_spec (GF := GF) r)

/-- `putTask_spec` at its measure `putMeasure r`. -/
theorem putTask_spec_putMeasure : ∀ (X : lwp.Hyp Exp Val GF) (i : ThreadId) (G : OblIds)
    (p : Parent) (K B : OblIds) (γ : QueueName) (ℓ : Layer) (ql f a : Val) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 (putMeasure r)) ∗ Par.kids p K ∗
          ⌜B ⊆ K⌝ ∗ ([∗set] b ∈ B, Obl.fuel b ℓ.succ.succ 1) ∗ isTask r X ℓ f a B ∗
          isTaskQueueOf r X ql γ ℓ }}}
        hl(v(&putTask) v(&ql) v(&f) v(&a)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ B) }}} :=
  Classical.choose_spec (putTask_spec (GF := GF) r)

/-- `putTask ql f a` on the queue `ql` at layer `ℓ`, called at `⊤`: the precondition of
`putTask_spec` at `putMeasure r` without the queue's handle, the task being in the family `W` of
the caller. -/
abbrev putSpec (ql : Val) (ℓ : Layer) : lwp.CallSpec Exp Val GF :=
  .triples (A := OblIds × Parent × OblIds × OblIds × Val × Val × List ECtxItem)
    (fun W (G, p, K, B, f, a, C) i =>
      iprop(threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
        ([∗set] g ∈ G, Obl.fuel g 1 (putMeasure r)) ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
        ([∗set] b ∈ B, Obl.fuel b ℓ.succ.succ 1) ∗ isTask r W ℓ f a B))
    (fun (_, _, _, _, f, a, _) => hl(v(&putTask) v(&ql) v(&f) v(&a))) (fun _ => ⊤)
    (fun (G, p, K, B, _, _, C) i v => iprop(⌜v = hl_val(#())⌝ ∗ threadExpr i C hl(#()) ∗
      thKids i G ∗ thCarriers i G ∗ Par.kids p (K \ B)))
    fun _ _ h (_, _, _, _, f, a, _) _ =>
      sep_mono_right <| sep_mono_right <| sep_mono_right <| sep_mono_right <| sep_mono_right <|
        sep_mono_right <| sep_mono_right <|
          Task.isTask_mono r (Lattice.pi_le_iff_entails.2 h) ℓ f a _

/-- **A call of `putTask`** against any `J` that contains `putSpec r ql ℓ`: the task is in the
family of the caller's judgment at its guarded hypothesis. -/
theorem putSpec_call (ql : Val) (ℓ : Layer) {J : lwp.CallSpec Exp Val GF}
    [hJ : (putSpec r ql ℓ).Sub J] {r₁ g₁ : lwp.Hyp Exp Val GF} (i : ThreadId) (G : OblIds)
    (p : Parent) (K B : OblIds) (f a : Val) (C : List ECtxItem) :
    ⊢@{IProp GF} l⟦J⟧⟨r₁, g₁⟩{{{ threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗
          thKids i G ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 (putMeasure r)) ∗
          Par.kids p K ∗ ⌜B ⊆ K⌝ ∗ ([∗set] b ∈ B, Obl.fuel b ℓ.succ.succ 1) ∗
          isTask r (lwp.judgment .NotStuck J g₁ g₁) ℓ f a B }}}
        hl(v(&putTask) v(&ql) v(&f) v(&a)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ B) }}} := by
  iintro %Φ !> ⟨HT, HKi, HG, HF, HK, %hBK, HFB, Htask⟩ HΦ
  iapply lwp.CallSpec_gen.lwp_call_triples hJ.le (G, p, K, B, f, a, C) Std.LawfulSet.subset_refl rfl
  isplitl [HT HKi HG HF HK HFB Htask]
  · dsimp only
    iframe
    ipureintro
    exact hBK
  · dsimp only
    iintro %v ⟨%hv, Hpost⟩
    subst hv
    iapply HΦ $$ Hpost

/-- Client code against the specification of `putTask` on `ql`: the family of the queue's
tasks. -/
abbrev taskQ (ql : Val) (ℓ : Layer) : lwp.Hyp Exp Val GF :=
  lwp.client .NotStuck (putSpec r ql ℓ)

/-- A task queue whose tasks are client code against its `putTask`. -/
abbrev isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) : IProp GF :=
  isTaskQueueOf r (taskQ r ql ℓ) ql γ ℓ

/-- **The queue implements `putTask`**, with the handle of a queue whose tasks are in a family
that contains the client code. -/
theorem putSpec_implementedBy (ql : Val) (γ : QueueName) (ℓ : Layer) :
    (putSpec r ql ℓ).ImplementedBy .NotStuck (fun X => isTaskQueueOf r X ql γ ℓ) :=
  .triples fun W ⟨G, p, K, B, f, a, C⟩ i => by
    dsimp only
    iintro ⟨#IQ, HT, HKi, HG, HF, HK, %hBK, HFB, Htask⟩
    iapply putTask_spec_putMeasure r W i G p K B γ ℓ ql f a C $$ [HT HKi HG HF HK HFB Htask]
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
theorem putSpec_close (ql : Val) (γ : QueueName) (ℓ : Layer) {i : ThreadId} {E : CoPset}
    {e : Exp} {Φ : Val → IProp GF} :
    isTaskQueue r ql γ ℓ ∗ lWP[putSpec r ql ℓ] e @ i; E {{ Φ }} ⊢ lWP e @ i; E {{ Φ }} :=
  (putSpec_implementedBy r ql γ ℓ).close_empty

/-- The tasks of a queue run with its handle. -/
theorem runs_taskQ (ql : Val) (γ : QueueName) (ℓ : Layer) : Runs r (taskQ r ql ℓ) ql γ ℓ :=
  fun _ _ _ _ => putSpec_close r ql γ ℓ

end PutSpec

/-! ## Temporal guarantees

A task queue guarantees what its queue does: the tasks are ghost resources with pure facts. That
every task runs is expressed by obligations. -/

section Guarantee

/-- The guarantee of a task queue: that of its queue. -/
def taskQueueTrSpec (ql : Val) : TrProp (EventCfg Exp State Empty) := queueTrSpec ql

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [QueueG GF] [FairChoices Idx] (r : GF.I)

theorem guar_isTaskQueueOf (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName) (ℓ : Layer) :
    ⊢@{IProp GF} isTaskQueueOf r X ql γ ℓ ⊨ₜ taskQueueTrSpec ql :=
  Queue.guar_isQueue ql γ ℓ _

instance intoGuarAt_isTaskQueueOf (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : QueueName)
    (ℓ : Layer) {s : GF.I} [RankLe (Rank.succ (Rank.succ r)) s] :
    IntoGuarAt (Expr := Exp) (State := State) s (isTaskQueueOf r X ql γ ℓ)
      (taskQueueTrSpec ql) :=
  .mono_rank (r := Rank.succ (Rank.succ r)) ⟨guar_isTaskQueueOf r X ql γ ℓ⟩

end Guarantee

/-! ## Progress of the task queue's lock, at the level of traces -/

/-- Every `putTask` or `runTask` that takes the queue's lock eventually releases it. -/
theorem release_progress (ql : Val) (τ : Trace (EventCfg Exp State Empty))
    (h : taskQueueTrSpec ql τ) :
    ∃ lhptr ltptr next curr : Loc,
      ql = vQueue lhptr ltptr (vLock next curr) ∧ releaseProgress next curr τ :=
  Queue.release_progress ql τ h

end Lantana.HeapLang.Examples.TaskQueue
