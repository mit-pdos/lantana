/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.World
public import Lantana.HeapLang.Examples.TaskQueueClient
public import Lantana.HeapLang.Examples.QueueClaimsClient
public import Lantana.HeapLang.Examples.QueueProviders

/-! # Tests of the queue, the task queue and its clients

The programs, the cameras of the queue at the world of the examples, the ranks of the queue at
elements of any rank and of the task queue at tasks of any rank, and the statements of the
routes of the client (`QueueClaimsClient`, `QueueProviders`), which are those of the library's
client (`TaskQueueClient`). -/

namespace LantanaTest.HeapLang.Examples.Queue

open Iris.Std Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open scoped Lantana.TrProp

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
example (rt : GF.I) (X : lwp.Hyp Exp Val GF) (ql : Val) (γ : Queue.QueueName)
    (ℓ : Layer) :
    HasRank (TaskQueue.isTaskQueueOf rt X ql γ ℓ) (Rank.succ (Rank.succ rt)) :=
  inferInstance

/-- So does a task queue whose tasks are client code against it. -/
example (rt : GF.I) (ql : Val) (γ : Queue.QueueName)
    (ℓ : Layer) :
    HasRank (TaskQueue.isTaskQueue rt ql γ ℓ) (Rank.succ (Rank.succ rt)) :=
  inferInstance

end Ranks

/-! ## The routes of the client -/

/-- The joint theorems of the routes have the statement of the library client's. -/
example : type_of% @QueueClaimsClient.liveness_safety =
    type_of% @TaskQueueClient.liveness_safety := rfl

example : type_of% @QueueProviders.liveness_safety =
    type_of% @TaskQueueClient.liveness_safety := rfl

end LantanaTest.HeapLang.Examples.Queue
