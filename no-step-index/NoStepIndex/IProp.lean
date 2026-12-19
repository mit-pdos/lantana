module

public import NoStepIndex.Model.Inv.Ordinals

/-! # The propositions of the program logic

The model is general in the type of the ranks and in the logic; the program logic, `Lib/` and
HeapLang fix both, as Iris states its weakest precondition at `iProp Σ`. The ranks are the
ordinals `Ordinal.{0}`, chosen for their limit ranks: a proposition over resources of unboundedly
many finite ranks fits at `ω`, where at the naturals it fits at no rank. The logic is the tower's
propositions `iProp B GF`, in `Type 1`, the universe of the ranks, and every other type of the
model is written at `Ordinal.{0}` (`Bound Ordinal.{0}`). The file imports the model only, as
Iris-Lean's `Iris/Instances/IProp.lean`, so that `Lib/` reaches no module of `ProgramLogic/`. -/

@[expose] public section

namespace NoStepIndex
open Iris
open Ordinals (Ordinal)

/-- The propositions of the program logic: those of the tower at the ordinal ranks, over the base
`B` and the ghost state `GF`. -/
abbrev iProp (B : Type) [UCMRA B] (GF : Type 1 → Type 1) [∀ X, UCMRA (GF X)] : Type 1 :=
  IProp Ordinal.{0} B GF

end NoStepIndex

end
