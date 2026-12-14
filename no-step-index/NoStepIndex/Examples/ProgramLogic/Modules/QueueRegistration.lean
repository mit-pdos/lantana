import NoStepIndex.Examples.ProgramLogic.Modules.Queue
import NoStepIndex.Examples.ProgramLogic.Modules.Registration

/-! # The queue by knowledge admits registration

The registration rule (`NoStepIndex/Examples/ProgramLogic/Modules/Registration.lean`) for the queue
by knowledge of `NoStepIndex/Examples/ProgramLogic/Modules/Queue.lean`, proved by the coinduction of
what is known: the queue discharges here what the authors of callbacks assumed. The indexed rule is
proved once (`groupRegistration`), and the single rule is its family of one member (`registration`,
`GroupRegistration.registration`).

**The proof.** The callbacks `f i` on `a i` are admitted from `D i`. The family of claims to
establish is the image of the resources along the indices: the claim `task (f i) (a i)` from
`D i`, for some index `i` (two indices may name the same claim, with different resources). By
coinduction (`Claims.known_coind`), it is enough that each of them be valid at every global
knowledge `G` that contains the family. That is the body of the callback at the instance of the
program logic at `G`: the domain of the level, the decoder at `G`, the interface of `G`, and the
tasks `isTask G`. There the operations of the queue hold (`sendAt`, `pollAt`, `callAt`), the tasks
of what is known embed because what is known is below every global knowledge
(`Claims.Global.le`), and every `D j` admits its callback because `G` contains the family, which
is the hypothesis of coinduction. The β-step of the call is the guard of validity
(`Claims.valid_of_pure_step`).

The proof of a body sees none of this: it is given the instance as parameters
(`NoStepIndex/Examples/ProgramLogic/Modules/Registration.lean`).

| Statement | Here |
|---|---|
| the indexed rule, by the coinduction of what is known | `groupRegistration` |
| the single rule, its family of one member | `registration` | -/

noncomputable section

namespace NoStepIndex
namespace Modules.Queue
open Formula FormulaWorld
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open TaskQueue (putV runTaskV)

/-- **The indexed registration rule of the queue by knowledge**, by coinduction on the family of
the claims of the callbacks, each from its resource: at every global knowledge that contains the
family, the body of each callback is safe at the instance of the knowledge. -/
theorem groupRegistration :
    GroupRegistration isQueue (isTask FormulaWorld.known) putV runTaskV where
  register I D f a e beta body i := by
    let X : Know := fun c => iprop(∃ j : I, ⌜c = task (f j) (a j)⌝ ∗ D j)
    have mem (j : I) : D j ⊢ X (task (f j) (a j)) := by
      iintro HD
      iexists j
      isplitl []
      · ipureintro; rfl
      · iexact HD
    refine (mem i).trans (Claims.known_coind (A := claims) (S := domain) (J := ∅) (X := X)
      (fun G hG hX c => ?_) _)
    have each := body domain (claims.dec G) (claims.iface ∅ G) (isTask G)
      (sendAt hG _) (pollAt hG _ (callAt G)) (callAt G)
      (fun g b => Claims.Global.le (A := claims) hG (task g b))
      (fun j => (mem j).trans (hX _))
    iintro ⟨%j, %hc, HD⟩
    subst hc
    iapply (each j).trans (Claims.valid_of_pure_step (A := claims) (S := domain) (J := ∅)
      (G := G) (c := task (f j) (a j)) (beta j))
    iexact HD

/-- **The registration rule of the queue by knowledge**: the indexed rule at one member. -/
theorem registration : Registration isQueue (isTask FormulaWorld.known) putV runTaskV :=
  groupRegistration.registration

end Modules.Queue
end NoStepIndex

end
