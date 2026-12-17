module

public import NoStepIndex.Examples.ProgramLogic.Modules.Application
public import NoStepIndex.Examples.ProgramLogic.Modules.Facade
public import NoStepIndex.Examples.ProgramLogic.Modules.Providers
public import NoStepIndex.Examples.ProgramLogic.Modules.QueueRegistration
public import NoStepIndex.Examples.ProgramLogic.Formula.Link

/-! # The application on the queue by knowledge

The links of the modules verified apart with the queue by knowledge and its registration rule:
the facade is `packageJobs` at the queue's `send` and the three providers made by registration
(`jobs`), and the application is `application_wp`, safe from the empty heap
(`application_safe`), as on the mailbox (`Examples/ProgramLogic/Modules/MailboxLink.lean`).
Beyond registration, the queue takes a task that registration cannot admit
(`docs/two-foundations.md` §5, "The limits"): the proof of a registered body has no rule to open
an invariant that it names, while `exchange l`, which opens the invariant of its cell, is a known
task from the handle of that cell (`Formula.Link.exchange_known`), put into a queue by `Send`
(`scheduleExchange`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Modules.QueueLink
open Formula
open Formula.World (WProp level theory domain full)
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Modules.Contracts Modules.Application Modules.Facade Modules.Providers Modules.Queue
open Modules.QueueRegistration
open QueueLibrary.Programs (put runTask init)
open Foundations.Callback (exchange)

theorem jobs : Jobs (theory.wp full) (isQueue level) put runTask :=
  packageJobs (send theory) (registerPump registration) (registerCounter registration)
    (registerAdapter registration)

/-- From the empty heap no thread of the application on the queue by knowledge gets stuck, and a
value of the main thread is `#37`. -/
theorem application_safe (es' : List Exp) (σ' : State)
    (hsteps : ([application init put runTask], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → v = hl_val(#37)) :=
  pwp_adequacy_heap (S := domain) (φ := fun v => v = hl_val(#37))
    (application_wp (start theory) jobs (poll theory)) es' σ' hsteps

/-- Put the callback that stores itself in a cell into a queue, from the handle of its cell: a
task admitted directly, not by registration. -/
theorem scheduleExchange (q : Val) (l : Loc) (Φ : Val → WProp) :
    iprop(□ isQueue level q ∗ (Link.taskCell l).handle NSet.univ ∗ Φ hl_val(#())) ⊢
      theory.wp full hl(v(&put) v(&q) v((&(exchange l), #()))) Φ :=
  (sep_mono_right (sep_mono_left (Link.exchange_known l))).trans
    ((send theory).send q (exchange l) hl_val(#()) Φ)

end Modules.QueueLink
end NoStepIndex

end
