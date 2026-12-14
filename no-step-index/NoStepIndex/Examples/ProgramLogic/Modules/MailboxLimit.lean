import NoStepIndex.Examples.ProgramLogic.Modules.MailboxRun
import NoStepIndex.Examples.ProgramLogic.Modules.Registration

/-! # The mailbox admits no registration

A separating example (`docs/two-foundations.md`, §5). The mailbox gives every contract of a queue
and every published job (`Examples/ProgramLogic/Modules/Mailbox.lean`,
`Examples/ProgramLogic/Modules/MailboxRun.lean`), and links the application
(`Examples/ProgramLogic/Modules/MailboxLink.lean`); its tasks are a closed grammar of jobs. So it
rejects a safe callback that uses no resource, `skip = λ _, #()`: `isTask skip #()` is not
provable. Hence neither the registration rule (`Examples/ProgramLogic/Modules/Registration.lean`)
nor a general conversion from a weakest precondition to a task follows from the contracts of the
jobs: a client that only schedules named jobs asks less of an implementation than an author of
callbacks of its own, and the two interfaces are given apart.

| Statement | Here |
|---|---|
| `skip #()` is safe | `skip_wp` |
| no job has the function `skip` | `skip_ne` |
| `isTask skip #()` entails `False` | `skip_rejected` |
| `isTask skip #()` is not provable (by adequacy) | `skip_unprovable` |
| a safe call is not always a task | `no_conversion` |
| the mailbox gives no registration rule | `no_registration` |

The proof uses adequacy of the tower, so the module uses ranks; it uses no knowledge. -/

noncomputable section

namespace NoStepIndex
namespace Modules.MailboxLimit
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Modules.Contracts Modules.Mailbox Modules.MailboxRun

/-- The callback that does nothing. -/
def skip : Val := hl_val(λ _, #())

/-- The unit value, the argument of `skip`. -/
abbrev unitV : Val := hl_val(#())

/-- `skip #()` is safe. -/
theorem skip_wp : ⊢ closedWp hl(v(&skip) #()) ok := by
  unfold closedWp plainWp
  hl_rec
  hl_value
  itrivial

/-- No job has the function `skip`. -/
theorem skip_ne (j : Job) : skip ≠ func j := by
  cases j <;> intro h <;> cases h

/-- `skip` on `#()` is not a task: its ownership entails `False`. -/
theorem skip_rejected : isTask skip unitV ⊢ False := by
  iintro ⟨%j,%h,-⟩
  exact (skip_ne j h.1).elim

/-- `isTask skip #()` is not provable: otherwise a program that ends in a value would satisfy
the postcondition `False`, against adequacy. -/
theorem skip_unprovable : ¬ (⊢ isTask skip unitV) := by
  intro h
  have contradiction : ⊢ pwp domain (dec slotDec) ∅ ⊥ domain hl(#()) (fun _ => iprop(⌜False⌝)) :=
    (h.trans skip_rejected).trans false_elim
  exact (pwp_adequacy_heap (S := domain) (d := dec slotDec) (φ := fun _ => False)
    contradiction [hl(#())] (default : State) .refl).2 unitV rfl

/-- **A safe call is not always a task** of the mailbox. -/
theorem no_conversion :
    ¬ (∀ f a : Val, closedWp hl(v(&f) v(&a)) ok ⊢ isTask f a) :=
  fun convert => skip_unprovable (skip_wp.trans (convert skip unitV))

/-- **The mailbox gives no registration rule**: registration would make `skip` a task from
`emp`, by one pure step and a body that is a value. -/
theorem no_registration : ¬ Registration isQueue isTask put run := by
  intro r
  apply skip_unprovable
  apply r.register _ _ _ hl(#()) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
  intro Nm K reg S' d J U send poll call embed self
  iintro -
  unfold plainWp
  hl_value
  itrivial

end Modules.MailboxLimit
end NoStepIndex
