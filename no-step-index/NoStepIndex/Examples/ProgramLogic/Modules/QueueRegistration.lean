module

public import NoStepIndex.Examples.ProgramLogic.Modules.Queue
public import NoStepIndex.Examples.ProgramLogic.Modules.Registration

/-! # The queue by knowledge admits registration

The registration rule of `Examples/ProgramLogic/Modules/Registration.lean` for the queue of
`Examples/ProgramLogic/Modules/Queue.lean` (`docs/two-foundations.md` §5). The indexed rule is
proved once, by the coinduction of what is known in the theory on the claims of the callbacks
(`Theory.known_cofix_map`): at a generated knowledge that contains them, each body is given the
instance of that knowledge and the hypothesis of coinduction, and the β-step of the call is the
guard of validity (`Theory.valid_of_pure_step`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Modules.QueueRegistration
open Formula
open Formula.World (level theory domain masks full known)
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open QueueLibrary.Programs (put runTask)
open Modules.Queue Modules.Registration

/-- The indexed registration rule of the queue by knowledge, by coinduction on the family of the
claims of the callbacks, each from its resource. -/
theorem groupRegistration :
    GroupRegistration (isQueue level) (isTask level known) put runTask where
  register _ _ f a _ hstep hbody := by
    refine theory.known_cofix_map (fun i => task level (f i) (a i)) fun G hG hP i => ?_
    refine .trans ?_ (theory.valid_of_pure_step (hstep i))
    exact hbody domain (level.dec G) (callsRelative level masks ∅ G) (isTask level G)
      (sendAt G _) (pollAt G _ (callAt G ∅)) (callAt G ∅)
      (fun f' a' => hG.known_le (task level f' a')) hP i

theorem registration : Registration (isQueue level) (isTask level known) put runTask :=
  groupRegistration.registration

end Modules.QueueRegistration
end NoStepIndex

end
