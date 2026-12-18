module

public import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # An application of the queue

The ordinary client (`docs/two-foundations.md` §5, "What a user gets"): a program that creates a
queue, schedules a counter and a pump through the facade, runs the queue and returns `#37`
(`application_wp`). It sees only `Start`, `Jobs` and `Poll`, at the plain weakest precondition of
any registry, domain, decoder and call specification: no task predicate, no knowledge, no rank.
It does not import the facade (`Examples/ProgramLogic/Modules/Facade.lean`): it sees the contract
`Jobs` alone, and a link gives it. The queue by knowledge and the mailbox link this same proof.
The theorem is one of safety: `#37` is a literal of the program. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Modules.Application
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Modules.Contracts

/-- The application, over the operations `init`, `put` and `run` of a queue: create a queue,
allocate the cell of the counter and the cell of the pump, schedule the counter and the pump
behind the adapter, run the queue, return `#37`. -/
def application (init put run : Val) : Exp :=
  hl(let q := v(&init) #(); let y := ref(#0); let x := ref(v(&(twice run)));
    v(&put) q (v(&(repeatInc put)), (q, y));
    v(&put) q (v(&through), (x, q));
    v(&run) q; #37)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {Nm K : Type _} [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP}
  {J : CallSpec PROP Nm Exp Val} {H : Handle PROP} {init put run : Val}

/-- The application returns `#37`, at every instance of the program logic at which the queue
starts, the jobs are scheduled and the queue runs. -/
theorem application_wp (start : Start (plain S d J) H init)
    (jobs : Jobs (plain S d J) H put run) (poll : Poll (plain S d J) H run) :
    ⊢ plain S d J (application init put run) (fun v => iprop(⌜v = hl_val(#37)⌝)) := by
  unfold application
  hl_bind
  iapply start.start
  iintro %q #Hq
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %l' Hl'
  hl_pures
  iapply pwp_seq
  iapply jobs.schedule_counter q l
  isplitl []
  · iexact Hq
  isplitl [Hl]
  · iexact Hl
  hl_pures
  iapply pwp_seq
  iapply jobs.schedule_pump q l'
  isplitl []
  · iexact Hq
  isplitl [Hl']
  · iexact Hl'
  hl_pures
  iapply pwp_seq
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply poll.poll q
    iexact Hq
  iintro %v -
  hl_value
  ipureintro; rfl

end Modules.Application
end NoStepIndex

end
