module

public import NoStepIndex.HeapLang.Lib.SpinLock
public import NoStepIndex.HeapLang.Lib.LockedQueue
public import NoStepIndex.HeapLang.Lib.Mailbox
public import NoStepIndex.Examples.TaskQueue.Clients

/-! # The clients of a task queue, closed at two implementations

The clients of `Examples/TaskQueue/Clients.lean`, written once against the interface of a task
queue, closed by adequacy from every state at two signatures, each chosen once with the instance
of its implementation:
- `queueSig`, the standard signature with the tokens of the spin lock, whose task queue is the
  queue on the spin lock (`HeapLang.LockedQueue.instTaskQueue`);
- `mailboxSig`, the standard signature with the node of the mailboxes, whose task queue is the
  mailbox (`HeapLang.Mailbox.instTaskQueue`): a user names the node of a library as they name its
  ghost state, and the signature finds its algebra.

## Main statements
`queueSig`, `mailboxSig`, `application_adequate_queue`, `application_adequate_mailbox`,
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
  Sig.wp_adequacy application_wp σ

/-- The pair on the queue is safe from every state. -/
theorem pairMain_adequate_queue (σ : State) : Adequate (pairMain queueSig) σ fun _ => True :=
  Sig.wp_adequacy pairMain_wp σ

/-! ## On the mailbox -/

/-- The standard signature with the node of the mailboxes. -/
abbrev mailboxSig : Sig := heapSig (extNodes := .single Mailbox.mailboxes)

/-- The task queue of `mailboxSig`: the mailbox. -/
instance : TaskQueue mailboxSig := Mailbox.instTaskQueue

/-- The application on the mailbox is safe from every state and returns `#37`. -/
theorem application_adequate_mailbox (σ : State) :
    Adequate (application mailboxSig) σ (fun v => v = hl_val(#37)) :=
  Sig.wp_adequacy application_wp σ

/-- The pair on the mailbox is safe from every state. -/
theorem pairMain_adequate_mailbox (σ : State) : Adequate (pairMain mailboxSig) σ fun _ => True :=
  Sig.wp_adequacy pairMain_wp σ

end Examples.TaskQueue.Closed
end NoStepIndex

end
