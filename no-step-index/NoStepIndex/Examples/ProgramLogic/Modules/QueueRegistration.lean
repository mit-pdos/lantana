import NoStepIndex.Examples.ProgramLogic.Modules.Queue
import NoStepIndex.Examples.ProgramLogic.Modules.Registration

/-! # The queue by knowledge admits registration

The registration rule of `Examples/ProgramLogic/Modules/Registration.lean` for the queue of
`Examples/ProgramLogic/Modules/Queue.lean` (`docs/two-foundations.md` §5). The indexed rule is
proved once, by the coinduction of what is known in the theory on the claims of the callbacks
(`Theory.known_cofix_map`): at a generated knowledge that contains them, each body is given the
instance of that knowledge and the hypothesis of coinduction, and the β-step of the call is the
guard of validity (`Theory.valid_of_pure_step`). -/

noncomputable section

namespace NoStepIndex
namespace Modules.QueueRegistration
open Formula
open Formula.World (level theory domain masks full known)
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open QueueLibrary.Programs (putV runTaskV)
open Modules.Queue Modules.Registration

/-- The indexed registration rule of the queue by knowledge, by coinduction on the family of the
claims of the callbacks, each from its resource. -/
theorem groupRegistration :
    GroupRegistration (isQueue level) (isTask level known) putV runTaskV where
  register _ _ f a _ beta body :=
    theory.known_cofix_map (fun j => task level (f j) (a j)) fun G hG hD j =>
      (body domain (level.dec G) (callsRelative level masks ∅ G) (isTask level G) (sendAt G _)
        (pollAt G _ (callAt G ∅)) (callAt G ∅) (fun g b => hG.known_le (task level g b))
        hD j).trans (theory.valid_of_pure_step (E := full)
          (p := fun _ => Code.pure True) (beta j))

theorem registration : Registration (isQueue level) (isTask level known) putV runTaskV :=
  groupRegistration.registration

end Modules.QueueRegistration
end NoStepIndex

end
