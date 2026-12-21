module

public import NoStepIndex.Tests.ProgramLogic.Formula.Client
public import NoStepIndex.Tests.ProgramLogic.Formula.MixedWorld

/-! # The callback at the world of two libraries

Linking by instantiation: the callback of `Client.lean`, proved over every theory with the calls
installed, at the world that also has the stored updates (`MixedWorld.lean`), by proof terms that
never mention them. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.HeapLang (Loc State)
open Tests.ProgramLogic.Knowledge.Callback (exchange demo)

namespace Tests.ProgramLogic.Formula.MixedLink
open NoStepIndex.Formula

/-- The callback is a known task at the world of the two libraries. -/
example (l : Loc) :
    (Client.taskCell MixedWorld.level l).handle ⊤ ⊢
      MixedWorld.known (Client.unitClaim MixedWorld.level (exchange l) ()) :=
  Client.exchange_known MixedWorld.level MixedWorld.theory l

/-- The program is safe from every state at the world of the two libraries. -/
example (σ : State) : Adequate demo σ fun _ => True :=
  Client.exchange_safe MixedWorld.level MixedWorld.theory σ

end Tests.ProgramLogic.Formula.MixedLink
end NoStepIndex

end
