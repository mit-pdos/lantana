module

public import NoStepIndex.Examples.ProgramLogic.Modules.Application
public import NoStepIndex.Examples.ProgramLogic.Modules.Facade
public import NoStepIndex.Examples.ProgramLogic.Modules.Mailbox

/-! # The application on the mailbox

The link of the application of `Examples/ProgramLogic/Modules/Application.lean` with the mailbox:
the facade `packageJobs` at the mailbox's `send` and its three providers, and the application at its
`start` and `poll`, the same proofs that `Examples/ProgramLogic/Modules/QueueLink.lean` links on the
queue by knowledge. The application is safe from every state, with the operations of the mailbox
under the top, where HeapLang's adequacy takes them (`application_safe`): no bound is written. No
registration is assumed: the mailbox gives its jobs directly. A link is a module of its own: it
imports the client and the backend, and neither imports the other. -/

@[expose] public section

namespace NoStepIndex
namespace Modules.MailboxLink
open Iris.HeapLang (Val State)
open Modules.Application Modules.Facade Modules.Mailbox

/-- From every state no thread of the application on the mailbox gets stuck, and a value of
the main thread is `#37`: the operations under the top, which contains every rank. -/
theorem application_safe (σ : State) :
    Adequate (application init put run) σ (fun v => v = hl_val(#37)) :=
  pwp_adequacy_heap (β := ⊤)
    (application_wp start (packageJobs send pump counter adapter) poll)

end Modules.MailboxLink
end NoStepIndex

end
