module

public import NoStepIndex.Examples.ProgramLogic.Modules.Application
public import NoStepIndex.Examples.ProgramLogic.Modules.Facade
public import NoStepIndex.Examples.ProgramLogic.Modules.Mailbox

/-! # The application on the mailbox

The link of the application of `Examples/ProgramLogic/Modules/Application.lean` with the mailbox:
the facade `packageJobs` at the mailbox's `send` and its three providers, and the application at its
`start` and `poll`, the same proofs that `Examples/ProgramLogic/Modules/QueueLink.lean` links on the
queue by knowledge. The application is safe from the empty heap (`application_safe`). No
registration is assumed: the mailbox gives its jobs directly. A link is a module of its own: it
imports the client and the backend, and neither imports the other. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Modules.MailboxLink
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Modules.Application Modules.Facade Modules.Mailbox

/-- From the empty heap no thread of the application on the mailbox gets stuck, and a value of
the main thread is `#37`. -/
theorem application_safe :
    Adequate (application init put run) default (fun v => v = hl_val(#37)) :=
  pwp_adequacy_heap (S := domain)
    (application_wp start (packageJobs send pump counter adapter) poll)

end Modules.MailboxLink
end NoStepIndex

end
