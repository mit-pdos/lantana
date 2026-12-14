import NoStepIndex.Examples.ProgramLogic.Modules.Application
import NoStepIndex.Examples.ProgramLogic.Modules.Facade
import NoStepIndex.Examples.ProgramLogic.Modules.MailboxRun

/-! # The application on the mailbox

The link of the application of `Examples/ProgramLogic/Modules/Application.lean` with the mailbox
of `Examples/ProgramLogic/Modules/Mailbox.lean` (its operations `Poll` and `Call` in
`Examples/ProgramLogic/Modules/MailboxRun.lean`): the application is safe from the empty heap and
returns `#37` (`application_safe`). The proofs are those linked on the queue by knowledge
(`Examples/ProgramLogic/Modules/QueueLink.lean`): the facade is `packageJobs` of
`Examples/ProgramLogic/Modules/Facade.lean`, at the mailbox's `send` and its three providers, and
the application is `application_wp`, at the mailbox's `start`, that facade and `poll`. No
registration is assumed: the mailbox gives its jobs directly. -/

noncomputable section

namespace NoStepIndex
namespace Modules.MailboxLink
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Modules.Application Modules.Facade Modules.Mailbox Modules.MailboxRun

/-- **The application on the mailbox is safe** from the empty heap: no thread gets stuck, and a
value of the main thread is `#37`. -/
theorem application_safe (es : List Exp) (σ : State)
    (steps : ([application init put run], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ e ∈ es, NotStuck (e, σ)) ∧
      (∀ v, es.head? = some (ofVal v) → v = hl_val(#37)) :=
  pwp_adequacy_heap (S := domain) (d := dec slotDec) (φ := fun v => v = hl_val(#37))
    (application_wp start (packageJobs send pump counter adapter) poll) es σ steps

end Modules.MailboxLink
end NoStepIndex
