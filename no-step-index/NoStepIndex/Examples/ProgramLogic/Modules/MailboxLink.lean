import NoStepIndex.Examples.ProgramLogic.Modules.Application
import NoStepIndex.Examples.ProgramLogic.Modules.Facade
import NoStepIndex.Examples.ProgramLogic.Modules.MailboxRun

/-! # The application on the mailbox

The link of the application of `NoStepIndex/Examples/ProgramLogic/Modules/Application.lean` with the
mailbox of `NoStepIndex/Examples/ProgramLogic/Modules/Mailbox.lean` (its operations `Poll` and
`Call` in `NoStepIndex/Examples/ProgramLogic/Modules/MailboxRun.lean`). This is the only module that
imports both the application and the mailbox. The proofs are the same as on the queue by knowledge
(`NoStepIndex/Examples/ProgramLogic/Modules/QueueLink.lean`): the facade is `packageJobs` of
`NoStepIndex/Examples/ProgramLogic/Modules/Facade.lean`, at the mailbox's `send` and its three
providers, and the application is `application_wp`, at the mailbox's `start`, that facade and
`poll`. Neither registration nor the indexed rule is assumed: the mailbox gives its jobs directly.

| Statement | Here |
|---|---|
| the application on the mailbox is safe, and returns `#37` | `application_safe` | -/

noncomputable section

namespace NoStepIndex
namespace Modules.Mailbox
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- **The application on the mailbox is safe** from the empty heap: no thread gets stuck, and a
value of the main thread is `#37`. -/
theorem application_safe (es : List Exp) (σ : State)
    (steps : ([application init put run], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ e ∈ es, NotStuck (e, σ)) ∧
      (∀ v, es.head? = some (ofVal v) → v = hl_val(#37)) :=
  pwp_adequacy_heap (S := domain) (d := dec slotDec) (φ := fun v => v = hl_val(#37))
    (application_wp start (packageJobs send pump counter adapter) poll) es σ steps

end Modules.Mailbox
end NoStepIndex
