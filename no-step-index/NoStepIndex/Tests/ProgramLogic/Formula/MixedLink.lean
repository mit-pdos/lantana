module

public import NoStepIndex.Tests.ProgramLogic.Formula.Client
public import NoStepIndex.Tests.ProgramLogic.Formula.MixedWorld

/-! # The callback at the world of two libraries

A test of linking by instantiation at a theory with a second library of claims. The callback of
`Tests/ProgramLogic/Formula/Client.lean`, proved once over every theory with the calls installed, at
the world that also has the stored updates (`Tests/ProgramLogic/Formula/MixedWorld.lean`), by the
proof terms that `Tests/ProgramLogic/Formula/Link.lean` uses at the world of the calls alone: they
never mention the stored updates. See `docs/two-foundations.md` §5. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.HeapLang (Loc State)
open Tests.ProgramLogic.Knowledge.Callback (exchange demo)

namespace Tests.ProgramLogic.Formula.MixedLink
open NoStepIndex.Formula

/-- The callback is a known task at the world of the two libraries. -/
example (l : Loc) :
    (Client.taskCell MixedWorld.level l).handle NSet.univ ⊢
      MixedWorld.known (Client.unitClaim MixedWorld.level (exchange l) ()) :=
  Client.exchange_known MixedWorld.level MixedWorld.theory l

/-- The program is safe from every state at the world of the two libraries. -/
example (σ : State) : Adequate demo σ fun _ => True :=
  Client.exchange_safe MixedWorld.level MixedWorld.theory σ

end Tests.ProgramLogic.Formula.MixedLink
end NoStepIndex

end
