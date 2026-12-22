/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.World
public import Lantana.HeapLang.Examples.TaskQueueClient
public import Lantana.HeapLang.Examples.QueueClaimsClient
public import Lantana.HeapLang.Examples.QueueProviders

/-! # Tests of the task queue and its clients

The programs, the ranks of the task queue at tasks of any rank, and that the two other routes of
the client (`QueueClaimsClient`, `QueueProviders`) prove the statement of `TaskQueueClient`.
See `docs/program-logic.md`, §2.6. -/

namespace LantanaTest.HeapLang.Examples.Queue

open Iris.Std Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open scoped Lantana.TrProp

/-! ## The programs -/

/-- The worker runs `runTask` forever. -/
example : TaskQueue.worker = hl_val(rec loop q := v(&TaskQueue.runTask) q; loop q) := rfl

/-- The client creates a task queue and a flag, and runs the reentrant task. -/
example : TaskQueueClient.main = hl_val(λ _, let q := v(&TaskQueue.init) #();
    let x := v(&Flag.init) #(); let n := chooseNat(); v(&TaskQueueClient.decrReentrant) ((q, x), n);
    let r := v(&Flag.wait) x; r) := rfl

/-! ## The ranks -/

section Ranks
variable {GF : WorldSig} {Idx : Type} [InvGS GF]
  [ModelGS Idx GF] [HeapGS GF] [TicketLock.TicketLockG GF] [FairChoices Idx] [Queue.QueueG GF]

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
