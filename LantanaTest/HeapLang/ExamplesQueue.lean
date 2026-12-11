/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana
public import Lantana.HeapLang.Examples.Queue
public import Lantana.HeapLang.Examples.TaskQueue
public import Lantana.HeapLang.Examples.TaskQueueClient
public import Lantana.HeapLang.Examples.TaskQueueFlagStableClient
public import Lantana.HeapLang.Examples.World

/-! Tests of the queue, the task queue and its reentrant clients: the lists of sets, the programs,
the cameras of the closed world, the ranks of the queue at elements of any rank, the trace-level
corollaries, the end-to-end statements of the clients and the axioms. -/

namespace LantanaTest.HeapLang.ExamplesQueue

open Iris.Std Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open scoped Lantana.TrProp

/-! ## Lists of sets -/

/-- A list of sets is disjoint when its sets at distinct positions are disjoint. -/
example (L : List OblIds) :
    DisjointList L ↔ ∀ (j₁ j₂ : Nat) (s₁ s₂ : OblIds), j₁ ≠ j₂ → L[j₁]? = some s₁ →
      L[j₂]? = some s₂ → s₁ ## s₂ :=
  disjointList_iff_lookup

/-- Appending a set disjoint from the union keeps the list disjoint. -/
example (L : List OblIds) (B : OblIds) (h : DisjointList L) (hB : unionList L ## B) :
    DisjointList (L ++ [B]) := by
  refine disjointList_append_disjoint_iff.mpr ⟨h, disjointList_singleton B, ?_⟩
  rwa [unionList_singleton]

/-! ## The programs -/

/-- `enqueue` appends a cell under the lock. -/
example : Queue.enqueue = hl_val(λ q x, let lock := snd(q); v(&TicketLock.acquire) lock;
    let tptr := snd(fst(q)); let t := !tptr; let newt := ref(none()); t ← some((x, newt));
    tptr ← newt; v(&TicketLock.release) lock) := rfl

/-- The queue is the triple `((hptr, tptr), lock)`, nested to the left. -/
example (lhptr ltptr : Loc) (tl : Val) :
    Queue.vQueue lhptr ltptr tl = .pair (.pair (.lit (.loc lhptr)) (.lit (.loc ltptr))) tl :=
  rfl

/-- The worker runs `runTask` forever. -/
example : TaskQueue.worker = hl_val(rec loop q := v(&TaskQueue.runTask) q; loop q) := rfl

/-- The client creates a task queue and a flag, and runs the reentrant task. -/
example : TaskQueueClient.main = hl_val(λ _, let q := v(&TaskQueue.init) #();
    let x := v(&Flag.init) #(); let n := chooseNat(); v(&TaskQueueClient.decrReentrant) ((q, x), n);
    let r := v(&Flag.wait) x; r) := rfl

/-! ## The closed world and the ranks -/

/-- The world of the examples has the cameras of the queue. -/
noncomputable example (Idx : Type) : Queue.QueueG (ExFairGF Idx) := inferInstance

section Ranks
variable {GF : WorldSig} {Idx : Type} [InvGS GF]
  [ModelGS Idx GF] [HeapGS GF] [TicketLock.TicketLockG GF] [FairChoices Idx] [Queue.QueueG GF]

/-- A queue whose elements' resources have rank `s` has rank `s + 2`, at a variable `s`. -/
example (ql : Val) (γ : Queue.QueueName) (ℓ : Layer) (φ : Val → OblIds → IProp GF) {s : GF.I}
    [∀ v B, HasRank (φ v B) s] :
    HasRank (Queue.isQueue ql γ ℓ φ) (Rank.succ (Rank.succ s)) :=
  inferInstance

/-- Elements of the shape of the task queue's (`∃ f a, ⌜v = (f, a)⌝ ∗ P f a B`, with `P` of
rank `r`) are ranked by instance search, and the queue has rank `r + 2`. -/
example (ql : Val) (γ : Queue.QueueName) (ℓ : Layer) (P : Val → Val → OblIds → IProp GF)
    {r : GF.I} [∀ f a B, HasRank (P f a B) r] :
    HasRank (Queue.isQueue ql γ ℓ
      (fun v B => iprop(∃ f a : Val, ⌜v = hl_val((&f, &a))⌝ ∗ P f a B)))
      (Rank.succ (Rank.succ r)) :=
  inferInstance

/-- A task queue of tasks of rank `rt` has rank `rt + 2`, whatever their family. -/
example [InvDomain GF] (rt : GF.I) (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : Queue.QueueName)
    (ℓ : Layer) :
    HasRank (TaskQueue.isTaskQueueOf rt X ql γ ℓ) (Rank.succ (Rank.succ rt)) :=
  inferInstance

/-- So does a task queue whose tasks are client code against it. -/
example [InvDomain GF] [FullDomain GF] (rt : GF.I) (ql : Val) (γ : Queue.QueueName)
    (ℓ : Layer) :
    HasRank (TaskQueue.isTaskQueue rt ql γ ℓ) (Rank.succ (Rank.succ rt)) :=
  inferInstance

end Ranks

/-! ## Traces -/

/-- The lock of a queue makes release progress. -/
example (ql : Val) (τ : Trace (EventCfg Exp State Empty)) (h : Queue.queueTrSpec ql τ) :
    ∃ lhptr ltptr next curr : Loc,
      ql = Queue.vQueue lhptr ltptr (TicketLock.vLock next curr) ∧
        TicketLock.releaseProgress next curr τ :=
  Queue.release_progress ql τ h

/-- The lock of a task queue makes release progress. -/
example (ql : Val) (τ : Trace (EventCfg Exp State Empty)) (h : TaskQueue.taskQueueTrSpec ql τ) :
    ∃ lhptr ltptr next curr : Loc,
      ql = Queue.vQueue lhptr ltptr (TicketLock.vLock next curr) ∧
        TicketLock.releaseProgress next curr τ :=
  TaskQueue.release_progress ql τ h

/-- The end-to-end statement of `TaskQueueClient`, liveness and safety. -/
example (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (TaskQueueClient.tp0, TaskQueueClient.σ0)) :
    (TaskQueueClient.rMain 0 τ ∧ TaskQueueClient.rQueue τ) ∧
      safetyIris 0 (fun _ v => v = Flag.v1) τ :=
  TaskQueueClient.liveness_safety τ hbeh hfair hpos hinit

/-- Over the stable flag, the flag stays set once set. -/
example (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (TaskQueueClient.tp0, TaskQueueClient.σ0)) :
    (◇ₜ (∃ₜ x : Loc, FlagStable.flagStaysTr x)) τ :=
  TaskQueueFlagStableClient.taskQueueClient_flag_stays τ hbeh hfair hpos hinit

/-! The specifications and the end-to-end corollaries depend only on the standard axioms. -/

/--
info: 'Lantana.HeapLang.Examples.Queue.enqueue_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Queue.enqueue_spec

/--
info: 'Lantana.HeapLang.Examples.Queue.dequeue_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Queue.dequeue_spec

/--
info: 'Lantana.HeapLang.Examples.TaskQueue.init_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TaskQueue.init_spec

/--
info: 'Lantana.HeapLang.Examples.TaskQueueClient.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TaskQueueClient.liveness_safety

/--
info: 'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.taskQueueClient_liveness_safety' depends
 on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TaskQueueFlagStableClient.taskQueueClient_liveness_safety

/--
info: 'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.taskQueueClient_flag_stays' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TaskQueueFlagStableClient.taskQueueClient_flag_stays

end LantanaTest.HeapLang.ExamplesQueue
