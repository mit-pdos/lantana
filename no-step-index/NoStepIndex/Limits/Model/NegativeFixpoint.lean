module

public import Iris.BI
public import Iris.ProofMode

/-! # A proposition cannot assume itself

In a consistent affine logic no proposition is equivalent to the persistent statement that it
entails falsity (`no_negative_fixpoint`), by Curry's paradox (`curry`). The equation comes from an
invariant that stores a program which opens it, whose meaning occurs negatively in it at its own
rank; the core does not solve it (`docs/consistent-knowledge.md` §2.1). -/

@[expose] public section

namespace NoStepIndex
namespace Limits.Model.NegativeFixpoint
open Iris Iris.BI Iris.ProofMode

variable {PROP : Type _} [BI PROP] [BIAffine PROP]

theorem curry {P Q : PROP} (h : P ⊣⊢ iprop(□ (P -∗ Q))) : ⊢ Q := by
  have h1 : P ⊢ Q := by
    have hand : P ⊢ iprop(□ (P -∗ Q) ∧ P) := and_intro h.1 .rfl
    refine hand.trans ?_
    iintro ⟨#H, HP⟩
    iapply H $$ HP
  refine Entails.trans ?_ (h.2.trans h1)
  iintro - !> HP
  iapply h1 $$ HP

theorem no_negative_fixpoint (hcons : ¬ ((iprop(True) : PROP) ⊢ iprop(False))) :
    ¬ ∃ P : PROP, P ⊣⊢ iprop(□ (P -∗ False)) := by
  rintro ⟨P, hP⟩
  exact hcons (true_emp.1.trans (curry hP))

end Limits.Model.NegativeFixpoint
end NoStepIndex

end
