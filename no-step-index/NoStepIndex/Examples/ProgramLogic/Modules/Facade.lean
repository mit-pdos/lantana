module

public import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # The facade of the jobs

A library that combines the queue's `Send` with the three providers into the facade `Jobs`, the
two ordinary weakest preconditions that a client uses to schedule a counter and a pump
(`packageJobs`; `docs/two-foundations.md` §5, "What a user gets"). It sees only the contracts, and
the proof is a composition of entailments, with no rule of the program logic. The same theorem
packages the jobs of the queue by knowledge and those of the mailbox. -/

@[expose] public noncomputable section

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

/-- The facade from the providers: the counter is the task of `Counter`, the pump the task that
`Adapter` makes from the cell and the task of `Pump`. -/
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

end
