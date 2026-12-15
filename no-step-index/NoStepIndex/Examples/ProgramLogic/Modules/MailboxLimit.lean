module

public import NoStepIndex.Examples.ProgramLogic.Modules.MailboxRun
public import NoStepIndex.Examples.ProgramLogic.Modules.Registration

/-! # The mailbox admits no registration

A separating example (`docs/two-foundations.md` §5): the mailbox gives every contract of a queue
and every published job, and links the application, but its tasks are a closed grammar of jobs,
so it rejects the safe callback `skip = λ _, #()` (`skip_unprovable`, by adequacy). Hence neither
the registration rule nor a general conversion from a weakest precondition to a task follows from
the contracts of the jobs (`no_registration`, `no_conversion`): a client that only schedules named
jobs asks less of an implementation than an author of callbacks, so the two interfaces are given
apart.

Main statements: `no_conversion`, `no_registration`. -/

@[expose] public noncomputable section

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

theorem skip_wp : ⊢ closedWp hl(v(&skip) #()) ok := by
  unfold closedWp plainWp
  hl_rec
  hl_value
  itrivial

theorem skip_ne (j : Job) : skip ≠ func j := by
  cases j <;> intro h <;> cases h

theorem skip_rejected : isTask skip unitV ⊢ False := by
  iintro ⟨%j,%h,-⟩
  exact (skip_ne j h.1).elim

/-- `isTask skip #()` is not provable: a program that ends in a value would satisfy the
postcondition `False`, against adequacy. -/
theorem skip_unprovable : ¬ (⊢ isTask skip unitV) := by
  intro h
  have contradiction : ⊢ pwp domain (dec slotDec) ∅ ⊥ domain hl(#()) (fun _ => iprop(⌜False⌝)) :=
    (h.trans skip_rejected).trans false_elim
  exact (pwp_adequacy_heap (S := domain) (d := dec slotDec) (φ := fun _ => False)
    contradiction [hl(#())] (default : State) .refl).2 unitV rfl

/-- A safe call is not always a task of the mailbox. -/
theorem no_conversion :
    ¬ (∀ f a : Val, closedWp hl(v(&f) v(&a)) ok ⊢ isTask f a) :=
  fun convert => skip_unprovable (skip_wp.trans (convert skip unitV))

/-- The mailbox gives no registration rule: registration would make `skip` a task from `emp`. -/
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

end
