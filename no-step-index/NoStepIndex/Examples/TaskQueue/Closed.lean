module

public import NoStepIndex.HeapLang.Lib.SpinLock
public import NoStepIndex.HeapLang.Lib.LockedQueue
public import NoStepIndex.HeapLang.Lib.Mailbox
public import NoStepIndex.Examples.TaskQueue.Clients

/-! # The clients of a task queue, closed at two implementations

The clients of `Examples/TaskQueue/Clients.lean`, closed from every state at two signatures, each
chosen once with the instance of its implementation: `queueSig`, whose task queue is the queue on
the spin lock, and `heapSig`, whose task queue is the mailbox. -/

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

instance : Lock queueSig := SpinLock.instLock

instance : TaskQueue queueSig := LockedQueue.instTaskQueue

theorem application_adequate_queue (σ : State) :
    Adequate (application queueSig) σ (fun v => v = hl_val(#37)) :=
  Sig.triple_adequacy application_spec σ

theorem pairMain_adequate_queue (σ : State) : Adequate (pairMain queueSig) σ fun _ => True :=
  Sig.triple_adequacy pairMain_spec σ

/-! ## On the mailbox -/

instance : TaskQueue heapSig := Mailbox.instTaskQueue

theorem application_adequate_mailbox (σ : State) :
    Adequate (application heapSig) σ (fun v => v = hl_val(#37)) :=
  Sig.triple_adequacy application_spec σ

theorem pairMain_adequate_mailbox (σ : State) : Adequate (pairMain heapSig) σ fun _ => True :=
  Sig.triple_adequacy pairMain_spec σ

end Examples.TaskQueue.Closed
end NoStepIndex

end
