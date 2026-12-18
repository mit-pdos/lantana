module

public import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # The facade of the jobs

A library that combines the queue's `Send` with the three providers into the facade `Jobs`, the
two ordinary weakest preconditions that a client uses to schedule a counter and a pump
(`packageJobs`; `docs/two-foundations.md` §5, "What a user gets"). It sees only the contracts, and
the proof is a composition of entailments, with no rule of the program logic. The same theorem
packages the jobs of the queue by knowledge and those of the mailbox. -/

@[expose] public section

namespace NoStepIndex
namespace Modules.Facade
open Iris
open Iris.HeapLang (Loc Val)
open Modules.Contracts

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [HeapIn Loc (Option Val) B]
  {W : Wp (iProp B GF)} {H : Handle (iProp B GF)} {T : TaskPred (iProp B GF)} {put run : Val}

/-- The facade from the providers: the counter is the task of `Counter`, the pump the task that
`Adapter` makes from the cell and the task of `Pump`. -/
theorem packageJobs (send : Send W H T put) (pump : Pump H T run)
    (counter : Counter H T put) (adapter : Adapter T) : Jobs W H put run where
  schedule_counter q l Φ := by
    iintro ⟨#Hq,Hl,HΦ⟩
    iapply send.send q (repeatInc put) (counterArg q l) Φ
    iframe Hq HΦ
    iapply counter.ready
    isplitl []
    · iexact Hq
    iexists (0 : Int)
    iexact Hl
  schedule_pump q l Φ := by
    iintro ⟨#Hq,Hl,HΦ⟩
    iapply send.send q through (adapterArg l q) Φ
    iframe Hq HΦ
    iapply adapter.wrap l (twice run) q
    iframe Hl
    iapply pump.ready q $$ Hq

end Modules.Facade
end NoStepIndex

end
