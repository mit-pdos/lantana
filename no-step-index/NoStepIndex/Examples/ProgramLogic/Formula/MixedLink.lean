module

public import NoStepIndex.Examples.ProgramLogic.Formula.Client
public import NoStepIndex.Examples.ProgramLogic.Formula.MixedWorld

/-! # The callback at the world of two libraries

The callback of `Examples/ProgramLogic/Formula/Client.lean`, proved once over every theory with the
calls installed, at the world that also has the stored updates
(`Examples/ProgramLogic/Formula/MixedWorld.lean`), by the proof terms that
`Examples/ProgramLogic/Formula/Link.lean` uses at the world of the calls alone: they never mention
the stored updates. See `docs/two-foundations.md` §5. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.HeapLang (Loc State)
open Knowledge.Callback (exchange demo)

namespace Formula.MixedLink

/-- The callback is a known task at the world of the two libraries. -/
example (l : Loc) :
    (Client.taskCell MixedWorld.level l).handle NSet.univ ⊢
      MixedWorld.known (Client.unitClaim MixedWorld.level (exchange l) ()) :=
  Client.exchange_known MixedWorld.level MixedWorld.theory l

/-- The program is safe from every state at the world of the two libraries. -/
example (σ : State) : Adequate demo σ fun _ => True :=
  Client.exchange_safe MixedWorld.level MixedWorld.theory σ

end Formula.MixedLink
end NoStepIndex

end
