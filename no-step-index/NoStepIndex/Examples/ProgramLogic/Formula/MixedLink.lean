import NoStepIndex.Examples.ProgramLogic.Formula.Client
import NoStepIndex.Examples.ProgramLogic.Formula.MixedWorld

/-! # The callback at the world of the calls alone and at the world of two libraries

The callback of `Examples/ProgramLogic/Formula/Client.lean`, proved once over every theory with the
calls installed, at the world of the calls alone (`Examples/ProgramLogic/Formula/World.lean`) and
at the world that also has the stored updates (`Examples/ProgramLogic/Formula/MixedWorld.lean`):
the same proof term at both, which never mentions the stored updates. See
`docs/two-foundations.md` §5. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.HeapLang (Loc)
open Foundations.Callback (exchange)
open Formula.World (full)

namespace Formula.MixedLink

/-- The callback is a known task at the world of the calls alone. -/
example (l : Loc) :
    (Client.taskCell World.level full l).handle NSet.univ ⊢
      World.known (Claim.inject (Client.unitCall World.level full (exchange l) ())) :=
  Client.exchange_known World.level full World.theory World.masks rfl l

/-- The callback is a known task at the world of the two libraries. -/
example (l : Loc) :
    (Client.taskCell MixedWorld.level full l).handle NSet.univ ⊢
      MixedWorld.known (Claim.inject (Client.unitCall MixedWorld.level full (exchange l) ())) :=
  Client.exchange_known MixedWorld.level full MixedWorld.theory MixedWorld.masks rfl l

/-- The program is safe from the empty heap at the world of the calls alone. -/
example : Client.Safe :=
  Client.exchange_safe World.level full World.theory World.masks rfl

/-- The program is safe from the empty heap at the world of the two libraries. -/
example : Client.Safe :=
  Client.exchange_safe MixedWorld.level full MixedWorld.theory MixedWorld.masks rfl

end Formula.MixedLink
end NoStepIndex

end
