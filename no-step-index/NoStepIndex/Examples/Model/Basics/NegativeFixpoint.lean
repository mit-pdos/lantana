module

public import Iris.BI
public import Iris.ProofMode

/-! # A proposition cannot assume itself

A lock whose resource `P` holds code that may acquire that same lock asks for a proposition
defined in terms of itself with `P` to the left of a wand: the stored code is safe *assuming*
that `acquire` hands it `P`. Written out, with `Θ J` the resource whose stored judgments are
against the interface `J`,

    P  =  Θ (J₀ ∪ lockIface l P)

where `lockIface l ·` is antitone at `acquire` (which hands `P` to its caller). The unknown
occurs negatively, so Knaster–Tarski does not apply; and the ranks of the tower do not help,
because both sides have the same rank.

This file shows that the circle cannot be closed by a cleverer definition. A proposition
equivalent to the persistent statement that it entails `Q` proves `Q` (`curry`, Curry's
paradox); so in a consistent logic no proposition is equivalent to the persistent statement
that it entails falsity (`no_negative_fixpoint`), which is the simplest specification of the
circular kind: persistent code that is safe assuming it is handed itself, and then fails. A
step-indexed logic writes the same equation with a later on the inner occurrence and solves it
by contractiveness.

Here a resource refers to code in one of the ways that are monotone:

* through the family of an interface, which occurs only positively (`Iface`, a monotone
  operator; `ProgramLogic/Judgment/WeakestPre.lean`): the stored code calls an operation and does not hold
  the resource of its implementation;
* through a token of a code table, which is first-order (`Examples/ProgramLogic/Tokens/Closures.lean`,
  `Examples/ProgramLogic/Tokens/TokenQueue.lean`): the resource holds a name of the code, and the one table holds
  the judgments;
* through a floor, when the code uses only what has a rank at most that of the store
  (`Model/Tower/Floor.lean`): then the resource does not mention an interface at all. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode

variable {PROP : Type _} [BI PROP] [BIAffine PROP]

/-- **Curry's paradox.** A proposition that is equivalent to the persistent statement that it
entails `Q` proves `Q`: it may be used twice, once as the implication and once as its
premise. -/
theorem curry {P Q : PROP} (h : P ⊣⊢ iprop(□ (P -∗ Q))) : ⊢ Q := by
  have h1 : P ⊢ Q := by
    have hand : P ⊢ iprop(□ (P -∗ Q) ∧ P) := and_intro h.1 .rfl
    refine hand.trans ?_
    iintro ⟨#H, HP⟩
    iapply H $$ HP
  refine Entails.trans ?_ (h.2.trans h1)
  iintro - !> HP
  iapply h1 $$ HP

/-- In a consistent affine logic no proposition is equivalent to the persistent statement that
it entails falsity. -/
theorem no_negative_fixpoint (hcons : ¬ ((iprop(True) : PROP) ⊢ iprop(False))) :
    ¬ ∃ P : PROP, P ⊣⊢ iprop(□ (P -∗ False)) := by
  rintro ⟨P, hP⟩
  exact hcons (true_emp.1.trans (curry hP))

end NoStepIndex

end
