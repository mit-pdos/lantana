module

public import Iris.BI
public import Iris.ProofMode

/-! # A proposition cannot assume itself

The witness of a limit (`docs/consistent-knowledge.md` §2.1): in a consistent logic no
proposition is equivalent to the persistent statement that it entails falsity
(`no_negative_fixpoint`, from Curry's paradox `curry`). The circle comes from a lock whose
resource holds code that acquires it, `P = Θ (J₀ ∪ lockIface l P)` with `lockIface l ·` antitone
at `acquire`: the unknown occurs negatively, and both sides have the same rank. The theory does
not solve the equation; consistent knowledge keeps the claims justified at every knowledge the
specification generates (`docs/two-foundations.md` §3).

Main statements: `curry`, `no_negative_fixpoint`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Limits.NegativeFixpoint
open Iris Iris.BI Iris.ProofMode

variable {PROP : Type _} [BI PROP] [BIAffine PROP]

/-- Curry's paradox: a proposition equivalent to the persistent statement that it entails `Q`
proves `Q`, used once as the implication and once as its premise. -/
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

end Limits.NegativeFixpoint
end NoStepIndex

end
