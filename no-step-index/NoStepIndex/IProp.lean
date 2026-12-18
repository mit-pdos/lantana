module

public import NoStepIndex.Model.Inv.Ordinals

/-! # The propositions of the program logic

The model is general in the type of the ranks and in the logic (`docs/two-foundations.md` §2,
§3). The program logic (`ProgramLogic/`), the libraries on the theory (`Lib/`) and HeapLang
(`HeapLang/`) fix both, as Iris fixes its step index and states its weakest precondition at
`iProp Σ`:

- the ranks are the ordinals `Ordinal.{0}`. Every rule of the model holds at every rank type; the
  ordinals are chosen for their limit ranks: a proposition over resources of unboundedly many
  finite ranks fits at `ω`, where at the naturals it fits at no rank. Instance search compares
  their numerals by `Model/Inv/Ordinals.lean`;
- the logic is the tower's propositions over the base `B` and the ghost state `GF`, `iProp B GF`:
  the weakest preconditions, call specifications, configurations and program parameters are at
  it. The base is in `Type`; the propositions, and so the ghost state and the families of labels,
  are in `Type 1`, the universe of the ranks.

Every other type of the model is written with `Ordinal.{0}` for the ranks (`Bound Ordinal.{0}`,
`Label Ordinal.{0} B GF U`). The theory of knowledge (`Model/Knowledge/`) keeps its logic open, and
the program logic uses it at `iProp B GF`.

This file is a layer of its own, as Iris-Lean's `Iris/Instances/IProp.lean`: it imports the model
only, and the libraries of `Lib/`, the program logic and HeapLang are stated at its propositions,
so that `Lib/` reaches no module of `ProgramLogic/` (rule R1 of `scripts/check-layers.py`). -/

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
