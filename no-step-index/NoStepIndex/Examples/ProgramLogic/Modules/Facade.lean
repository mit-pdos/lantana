module

public import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # The facade of the jobs

A library that combines the queue's `Send` with the three providers into the facade `Jobs`, the
two ordinary weakest preconditions that a client uses to schedule a counter and a pump
(`packageJobs`; `docs/two-foundations.md` §5, "What a user gets"). It sees only the contracts, and
the proof is a composition of entailments, with no rule of the program logic. The same theorem
packages the jobs of the queue by knowledge and those of the mailbox. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Modules.Facade
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Modules.Contracts

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {W : Wp PROP} {H : Handle PROP} {T : Contracts.Task PROP} {put run : Val}

/-- The facade from the providers: the counter is the task of `Counter`, the pump the task that
`Adapter` makes from the cell and the task of `Pump`. -/
theorem packageJobs (send : Send W H T put) (pump : Pump H T run)
    (counter : Counter H T put) (adapter : Adapter T) : Jobs W H put run where
  scheduleCounter q l Φ := by
    iintro ⟨#Hq,Hl,HΦ⟩
    iapply send.send q (repeatInc put) (counterArg q l) Φ
    isplitl []
    · iexact Hq
    isplitl [Hl]
    · iapply counter.ready
      isplitl []
      · iexact Hq
      · iexists (0 : Int)
        iexact Hl
    · iexact HΦ
  schedulePump q l Φ := by
    iintro ⟨#Hq,Hl,HΦ⟩
    iapply send.send q through (adapterArg l q) Φ
    isplitl []
    · iexact Hq
    isplitl [Hl]
    · iapply adapter.wrap l (twice run) q
      isplitl [Hl]
      · iexact Hl
      · iapply pump.ready q
        iexact Hq
    · iexact HΦ

end Modules.Facade
end NoStepIndex

end
