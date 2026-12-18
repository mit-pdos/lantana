module

public import NoStepIndex.HeapLang.Lib.SpinLock
public import NoStepIndex.HeapLang.Lib.LockedQueue
public import NoStepIndex.HeapLang.Lib.Mailbox
public import NoStepIndex.Examples.TaskQueue.Clients

/-! # The clients of a task queue, closed at two implementations

The clients of `Examples/TaskQueue/Clients.lean`, written once against the interface of a task
queue as triples at every generated knowledge, closed by the adequacy of a triple at what is known
from every state at two signatures, each chosen once with the instance of its implementation:
- `queueSig`, the standard signature with the tokens of the spin lock, whose task queue is the
  queue on the spin lock (`HeapLang.LockedQueue.instTaskQueue`);
- `heapSig`, the standard signature, whose task queue is the mailbox
  (`HeapLang.Mailbox.instTaskQueue`), which needs nothing beside the core.

## Main statements
`queueSig`, `application_adequate_queue`, `application_adequate_mailbox`,
`pairMain_adequate_queue`, `pairMain_adequate_mailbox` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.TaskQueue.Closed
open Iris Iris.ProgramLogic
open Iris.HeapLang (Val State)
open HeapLangNotation
open HeapLang
open Clients

/-! ## On the queue protected by the spin lock -/

/-- The standard signature with the tokens of the spin lock. -/
abbrev queueSig : Sig := heapSig (ExtRes := GenMap TokenR)

/-- The lock of `queueSig`: the spin lock. -/
instance : Lock queueSig := SpinLock.instLock

/-- The task queue of `queueSig`: the queue protected by its lock. -/
instance : TaskQueue queueSig := LockedQueue.instTaskQueue

/-- The application on the queue is safe from every state and returns `#37`. -/
theorem application_adequate_queue (σ : State) :
    Adequate (application queueSig) σ (fun v => v = hl_val(#37)) :=
  Sig.triple_adequacy application_spec σ

/-- The pair on the queue is safe from every state. -/
theorem pairMain_adequate_queue (σ : State) : Adequate (pairMain queueSig) σ fun _ => True :=
  Sig.triple_adequacy pairMain_spec σ

/-! ## On the mailbox -/

/-- The task queue of the standard signature: the mailbox. -/
instance : TaskQueue heapSig := Mailbox.instTaskQueue

/-- The application on the mailbox is safe from every state and returns `#37`. -/
theorem application_adequate_mailbox (σ : State) :
    Adequate (application heapSig) σ (fun v => v = hl_val(#37)) :=
  Sig.triple_adequacy application_spec σ

/-- The pair on the mailbox is safe from every state. -/
theorem pairMain_adequate_mailbox (σ : State) : Adequate (pairMain heapSig) σ fun _ => True :=
  Sig.triple_adequacy pairMain_spec σ

end Examples.TaskQueue.Closed
end NoStepIndex

end
