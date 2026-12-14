import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # An application of the queue

The ordinary client: a program that creates a queue, allocates two private cells, schedules a
counter and a pump through the facade, runs the queue, and returns `#37`. It is written by a user of
the queue who writes no callback of its own, and it sees only `Start`, `Jobs` and `Poll`
(`NoStepIndex/Examples/ProgramLogic/Modules/Contracts.lean`), at the plain weakest precondition of
any registry, domain, decoder and interface: no task predicate, no knowledge, no rank. The proof
uses the ordinary rules of the program logic, and the implementation of the queue is chosen after it
is checked.

| Statement | Here |
|---|---|
| the application returns `#37`, from `Start`, `Jobs` and `Poll` | `application_wp` |

Two implementations link this same proof: the queue by knowledge
(`NoStepIndex/Examples/ProgramLogic/Modules/QueueLink.lean`), and the mailbox
(`NoStepIndex/Examples/ProgramLogic/Modules/MailboxLink.lean`). The `#37` is a literal of the
program: the theorem is one of safety. -/

noncomputable section

namespace NoStepIndex
namespace Modules
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

/-- The application, over the operations `init`, `put` and `run` of a queue: create a queue,
allocate the counter `y` and the cell `x` of the pump, schedule the counter and the pump behind
the adapter, run the queue, return `#37`. -/
def application (init put run : Val) : Exp :=
  hl(let q := v(&init) #(); let y := ref(#0); let x := ref(v(&(twice run)));
    v(&put) q (v(&(repeatInc put)), (q, y));
    v(&put) q (v(&through), (x, q));
    v(&run) q; #37)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {Nm K : Type _} [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP}
  {J : Iface PROP Nm Exp Val} {H : Handle PROP} {init put run : Val}

/-- **The application returns `#37`**, at every instance of the program logic at which the
queue starts, the jobs are scheduled and the queue runs. -/
theorem application_wp (start : Start (plainWp S d J) H init)
    (jobs : Jobs (plainWp S d J) H put run) (poll : Poll (plainWp S d J) H run) :
    ⊢ plainWp S d J (application init put run) (fun v => iprop(⌜v = hl_val(#37)⌝)) := by
  unfold plainWp application
  hl_bind
  iapply start.start
  iintro %q #Hq
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %y Hy
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %x Hx
  hl_pures
  iapply pwp_seq
  iapply jobs.scheduleCounter q y
  isplitl []
  · iexact Hq
  isplitl [Hy]
  · iexact Hy
  hl_pures
  iapply pwp_seq
  iapply jobs.schedulePump q x
  isplitl []
  · iexact Hq
  isplitl [Hx]
  · iexact Hx
  hl_pures
  iapply pwp_seq
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply poll.poll q
    iexact Hq
  iintro %v -
  hl_value
  ipureintro; rfl

end Modules
end NoStepIndex
