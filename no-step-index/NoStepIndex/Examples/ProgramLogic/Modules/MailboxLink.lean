module

public import NoStepIndex.Examples.ProgramLogic.Modules.Application
public import NoStepIndex.Examples.ProgramLogic.Modules.Facade
public import NoStepIndex.Examples.ProgramLogic.Modules.MailboxRun

/-! # The application on the mailbox

The link of the application of `Examples/ProgramLogic/Modules/Application.lean` with the mailbox:
the facade `packageJobs` at the mailbox's `send` and its three providers, and the application at its
`start` and `poll`, the same proofs that `Examples/ProgramLogic/Modules/QueueLink.lean` links on the
queue by knowledge. The application is safe from the empty heap (`application_safe`). No
registration is assumed: the mailbox gives its jobs directly. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Modules.MailboxLink
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Modules.Application Modules.Facade Modules.Mailbox Modules.MailboxRun

/-- From the empty heap no thread of the application on the mailbox gets stuck, and a value of
the main thread is `#37`. -/
theorem application_safe (es' : List Exp) (σ' : State)
    (hsteps : ([application init put run], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → v = hl_val(#37)) :=
  pwp_adequacy_heap (S := domain) (φ := fun v => v = hl_val(#37))
    (application_wp start (packageJobs send pump counter adapter) poll) es' σ' hsteps

end Modules.MailboxLink
end NoStepIndex

end
