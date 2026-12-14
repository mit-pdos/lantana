import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # The facade of the jobs

A library that combines the queue's `Send` (`Examples/ProgramLogic/Modules/Contracts.lean`) with
the three providers (`Pump`, `Counter`, `Adapter`) into the facade `Jobs`, the two ordinary
weakest preconditions that a client uses to schedule a counter and a pump (`packageJobs`). It sees
only the contracts: no weakest precondition (`W` is abstract), no decoder, no queue, no callback
body. The proof is a composition of entailments, with no rule of the program logic. The same
theorem packages the jobs of the queue by knowledge
(`Examples/ProgramLogic/Modules/QueueLink.lean`) and those of the mailbox
(`Examples/ProgramLogic/Modules/MailboxLink.lean`). -/

noncomputable section

namespace NoStepIndex
namespace Modules.Facade
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Modules.Contracts

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {W : Wp PROP} {H : Handle PROP} {T : Contracts.Task PROP} {put run : Val}

/-- **The facade from the providers.** Scheduling the counter puts the task that `Counter` makes
from the cell; scheduling the pump puts the task that `Adapter` makes from the cell and the task
of `Pump`. -/
theorem packageJobs (send : Send W H T put) (pump : Pump H T run)
    (counter : Counter H T put) (adapter : Adapter T) : Jobs W H put run where
  scheduleCounter q y Φ := by
    iintro ⟨#Hq,Hy,HΦ⟩
    iapply send.send q (repeatInc put) (pair q y) Φ
    isplitl []
    · iexact Hq
    isplitl [Hy]
    · iapply counter.ready
      isplitl []
      · iexact Hq
      · iexists (0 : Int)
        iexact Hy
    · iexact HΦ
  schedulePump q x Φ := by
    iintro ⟨#Hq,Hx,HΦ⟩
    iapply send.send q through (indirect x q) Φ
    isplitl []
    · iexact Hq
    isplitl [Hx]
    · iapply adapter.wrap x (twice run) q
      isplitl [Hx]
      · iexact Hx
      · iapply pump.ready q
        iexact Hq
    · iexact HΦ

end Modules.Facade
end NoStepIndex
