module

public import NoStepIndex.Examples.ProgramLogic.Modules.Contracts

/-! # An application of the queue

The ordinary client (`docs/two-foundations.md` §5, "What a user gets"): a program that creates a
queue, schedules a counter and a pump through the facade, runs the queue and returns `#37`
(`application_wp`). It sees only `Start`, `Jobs` and `Poll`, at the plain weakest precondition under
every bound, at every decoder and call specification: it names no task predicate, invariant or
knowledge. It does not import the facade (`Examples/ProgramLogic/Modules/Facade.lean`): it sees the
contract `Jobs` alone, and a link gives it. The queue by knowledge and the mailbox link this same
proof. The theorem is one of safety: `#37` is a literal of the program. -/

@[expose] public section

namespace NoStepIndex
namespace Modules.Application
open Iris Iris.BI
open Iris.HeapLang (Loc Exp Val)
open Modules.Contracts

/-- The application, over the operations `init`, `put` and `run` of a queue: create a queue,
allocate the cell of the counter and the cell of the pump, schedule the counter and the pump
behind the adapter, run the queue, return `#37`. -/
def application (init put run : Val) : Exp :=
  hl(let q := v(&init) #(); let y := ref(#0); let x := ref(v(&(twice run)));
    v(&put) q (v(&(repeatInc put)), (q, y));
    v(&put) q (v(&through), (x, q));
    v(&run) q; #37)

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  [HeapG (IProp I B GF) Loc (Option Val)] {β : Bound I} {d : Label I B GF U → IProp I B GF}
  {J : CallSpec (IProp I B GF) Exp Val}
  {H : Handle (IProp I B GF)} {init put run : Val}

/-- The application returns `#37`, under every bound, at every decoder and call specification at
which the queue starts, the jobs are scheduled and the queue runs. -/
theorem application_wp (start : Start (plain β d J) H init)
    (jobs : Jobs (plain β d J) H put run) (poll : Poll (plain β d J) H run) :
    ⊢ plain β d J (application init put run) (fun v => iprop(⌜v = hl_val(#37)⌝)) := by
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
  iframe Hq Hl
  hl_pures
  iapply pwp_seq
  iapply jobs.schedule_pump q l'
  iframe Hq Hl'
  hl_pures
  iapply pwp_seq
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply poll.poll q $$ Hq
  iintro %v -
  hl_value
  ipureintro; rfl

end Modules.Application
end NoStepIndex

end
