module

public import NoStepIndex.Tests.ProgramLogic.Modules.Mailbox
public import NoStepIndex.Tests.ProgramLogic.Modules.Registration

/-! # The mailbox admits no registration

A separating example (`docs/two-foundations.md` §5): the mailbox
(`Tests/ProgramLogic/Modules/Mailbox.lean`) gives every contract of a queue and every published job,
under every bound that contains the rank of its invariants, but its tasks are a closed grammar of
jobs, so it rejects the callback
`skip = λ _, #()`, safe under every bound (`skip_wp`), by adequacy under the top
(`skip_unprovable`). Hence neither the registration rule nor a general conversion from a weakest
precondition to a task follows from the contracts of the jobs (`no_registration`,
`no_conversion`): a client that only schedules named jobs asks less of an implementation than an
author of callbacks, so the two are given as separate contracts (`Jobs`, `Registration`).

Main statements: `no_conversion`, `no_registration`. -/

@[expose] public section

namespace NoStepIndex
namespace Limits.ProgramLogic.MailboxLimit
open Iris.BI
open Iris.HeapLang (Val)
open Ordinals (Ordinal)
open Tests.ProgramLogic.Modules (Registration)
open Tests.ProgramLogic.Modules.Contracts Tests.ProgramLogic.Modules.Mailbox

/-- The callback that does nothing. -/
def skip : Val := hl_val(λ _, #())

variable {β : Bound Ordinal.{0}}

/-- `skip` is safe under every bound. -/
theorem skip_wp : ⊢ closedWp β hl(v(&skip) #()) ok := by
  wp_rec
  itrivial

theorem skip_ne (j : Job) : skip ≠ func j := by
  cases j <;> intro h <;> cases h

theorem skip_rejected : isTask skip hl_val(#()) ⊢ False := by
  iintro ⟨%j,%h,-⟩
  exact (skip_ne j h.1).elim

/-- `isTask skip #()` is not provable: a program that ends in a value would satisfy the
postcondition `False` under the top, against adequacy. -/
theorem skip_unprovable : ¬ (⊢ isTask skip hl_val(#())) := by
  intro h
  have contradiction : ⊢ closedWp ⊤ hl(#()) (fun _ => iprop(⌜False⌝)) :=
    (h.trans skip_rejected).trans false_elim
  exact (pwp_adequacy_heap (σ := default) (φ := fun _ => False) contradiction).result .refl

/-- A safe call is not always a task of the mailbox, under every bound. -/
theorem no_conversion :
    ¬ (∀ f a : Val, closedWp β hl(v(&f) v(&a)) ok ⊢ isTask f a) :=
  fun convert => skip_unprovable (skip_wp.trans (convert skip hl_val(#())))

/-- The mailbox gives no registration rule: registration would make `skip` a task from `emp`. -/
theorem no_registration : ¬ Registration isQueue isTask put run := by
  intro r
  apply skip_unprovable
  apply r.register _ _ _ hl(#()) purePrimStep_beta
  intro β d J T' send poll call embed self
  iintro -
  wp_value
  itrivial

end Limits.ProgramLogic.MailboxLimit
end NoStepIndex

end
