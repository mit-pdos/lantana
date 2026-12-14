import NoStepIndex.Examples.ProgramLogic.Modules.Application
import NoStepIndex.Examples.ProgramLogic.Modules.Facade
import NoStepIndex.Examples.ProgramLogic.Modules.Providers
import NoStepIndex.Examples.ProgramLogic.Modules.QueueRegistration
import NoStepIndex.Examples.ProgramLogic.Formula.Cells

/-! # The application on the queue by knowledge

The links of the modules verified apart with the queue by knowledge of
`NoStepIndex/Examples/ProgramLogic/Modules/Queue.lean` and its registration rule
(`NoStepIndex/Examples/ProgramLogic/Modules/QueueRegistration.lean`): the clients and the
providers, proved against the contracts alone, meet the implementation here. The proofs are the
same as on the mailbox (`NoStepIndex/Examples/ProgramLogic/Modules/MailboxLink.lean`): the facade is
`packageJobs` of `NoStepIndex/Examples/ProgramLogic/Modules/Facade.lean`, here at the queue's `send`
and at the three providers made by its registration rule
(`NoStepIndex/Examples/ProgramLogic/Modules/Providers.lean`), and the application is
`application_wp` (`NoStepIndex/Examples/ProgramLogic/Modules/Application.lean`), at the queue's
`start`, that facade and `poll`. It is safe from the empty heap, with the same result
(`application_safe`).

The queue by knowledge admits more than the mailbox, which admits no registration
(`NoStepIndex/Examples/ProgramLogic/Modules/MailboxLimit.lean`):

* **A callback that opens an invariant of its own.** Registration quantifies over every decoder,
  so the body of a registered callback cannot open an invariant of its own. Such a callback is
  proved against the global knowledge directly, as a known claim, and put into the queue by
  `Send`: `exchange x`, which stores itself in the cell `x`, is a known task from the handle of
  its cell (`FormulaWorld.Cells.exchange_known`, at the same world,
  `NoStepIndex/Examples/ProgramLogic/Formula/Cells.lean`: the callback proved once at an abstract
  signature, `NoStepIndex/Examples/ProgramLogic/Formula/Client.lean`, at the level of the world),
  and it is put into a queue from that handle (`scheduleExchange`).

| Statement | Here |
|---|---|
| the facade of the jobs on the queue, from the providers by registration | `jobs` |
| the application on the queue is safe, and returns `#37` | `application_safe` |
| put the callback that stores itself in a cell into a queue | `scheduleExchange` | -/

noncomputable section

namespace NoStepIndex
namespace Modules.Queue
open Formula FormulaWorld
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (putV runTaskV initV)
open Foundations.Callback (exchange)

/-- **The facade of the jobs on the queue**: `packageJobs`, at the queue's `send` and at the
three providers made by its registration rule. -/
theorem jobs : Jobs closedWp isQueue putV runTaskV :=
  packageJobs send (registerPump registration) (registerCounter registration)
    (registerAdapter registration)

/-- **The application on the queue by knowledge is safe** from the empty heap: no thread gets
stuck, and a value of the main thread is `#37`. -/
theorem application_safe (es : List Exp) (σ : State)
    (steps : ([application initV putV runTaskV], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ e ∈ es, NotStuck (e, σ)) ∧
      (∀ v, es.head? = some (ofVal v) → v = hl_val(#37)) :=
  pwp_adequacy_heap (S := domain) (d := claims.dec FormulaWorld.known)
    (φ := fun v => v = hl_val(#37)) (application_wp start jobs poll) es σ steps

/-- **Put the callback that stores itself in a cell into a queue**, from the handle of its cell:
`exchange x` is a known task, proved against the global knowledge directly
(`FormulaWorld.Cells.exchange_known`), and `send` takes it. -/
theorem scheduleExchange (q : Val) (x : Loc) (Φ : Val → Logic) :
    iprop(□ isQueue q ∗ (Cells.taskCell x).handle NSet.univ ∗ Φ hl_val(#())) ⊢
      closedWp hl(v(&putV) v(&q) v((&(exchange x), #()))) Φ :=
  (sep_mono_right (sep_mono_left (Cells.exchange_known x))).trans
    (send.send q (exchange x) hl_val(#()) Φ)

end Modules.Queue
end NoStepIndex

end
