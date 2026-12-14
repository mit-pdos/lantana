import NoStepIndex.Examples.ProgramLogic.Modules.Queue
import NoStepIndex.Examples.ProgramLogic.Modules.Registration

/-! # The queue by knowledge admits registration

The registration rule (`Examples/ProgramLogic/Modules/Registration.lean`) for the queue by
knowledge of `Examples/ProgramLogic/Modules/Queue.lean` (`docs/two-foundations.md`, §5): the queue
discharges here what the authors of callbacks assumed. The indexed rule is proved once
(`groupRegistration`), and the single rule is its family of one member (`registration`).

The proof is the coinduction of what is known (`Claims.known_coind`) on the claims of the
callbacks, each from its resource. At a global knowledge `G` that contains them, the body of each
callback is given the instance of `G`: its decoder and its interface, the tasks `isTask G`, the
operations of the queue there (`sendAt`, `pollAt`, `callAt`), the tasks of what is known embedded
(`Claims.Global.le`), and the hypothesis of coinduction. The β-step of the call is the guard of
validity (`Claims.valid_of_pure_step`). -/

noncomputable section

namespace NoStepIndex
namespace Modules.QueueRegistration
open Formula Formula.World
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open QueueLibrary.Code (putV runTaskV)
open Modules.Queue Modules.Registration

/-- **The indexed registration rule of the queue by knowledge**, by coinduction on the family of
the claims of the callbacks, each from its resource: at every global knowledge that contains the
family, the body of each callback is safe at the instance of the knowledge. -/
theorem groupRegistration :
    GroupRegistration isQueue (isTask Formula.World.known) putV runTaskV where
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
theorem registration : Registration isQueue (isTask Formula.World.known) putV runTaskV :=
  groupRegistration.registration

end Modules.QueueRegistration
end NoStepIndex

end
