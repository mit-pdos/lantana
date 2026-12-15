module

public import NoStepIndex.Examples.ProgramLogic.Modules.Queue
public import NoStepIndex.Examples.ProgramLogic.Modules.Registration

/-! # The queue by knowledge admits registration

The registration rule of `Examples/ProgramLogic/Modules/Registration.lean` for the queue of
`Examples/ProgramLogic/Modules/Queue.lean` (`docs/two-foundations.md` §5). The indexed rule is
proved once, by the coinduction of what is known on the claims of the callbacks
(`Lattice.known_coind`): at a global knowledge that contains them, each body is given the
instance of that knowledge and the hypothesis of coinduction, and the β-step of the call is the
guard of validity (`Claims.valid_of_pure_step`). -/

@[expose] public noncomputable section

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

/-- The indexed registration rule of the queue by knowledge, by coinduction on the family of the
claims of the callbacks, each from its resource. -/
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
    refine (mem i).trans (Lattice.known_coind (V := claims.valid domain ∅) (x := X)
      (fun G hG hX c => ?_) _)
    have each := body domain (claims.dec G) (claims.iface ∅ G) (isTask G)
      (sendAt hG _) (pollAt hG _ (callAt G)) (callAt G)
      (fun g b => hG.known_le (task g b))
      (fun j => (mem j).trans (hX _))
    change X c ⊢ _
    iintro ⟨%j, %hc, HD⟩
    subst hc
    iapply (each j).trans (Claims.valid_of_pure_step (A := claims) (S := domain)
      (G := G) (c := task (f j) (a j)) (beta j))
    iexact HD

theorem registration : Registration isQueue (isTask Formula.World.known) putV runTaskV :=
  groupRegistration.registration

end Modules.QueueRegistration
end NoStepIndex

end

end
