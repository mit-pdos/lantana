/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import NoStepIndex.Model.Inv.Ordinals

/-! # The numeral zero below every ordinal rank

The package compares ranks by their syntax (`NoStepIndex/Model/Tower/HasRank.lean`,
`NoStepIndex/Model/Inv/Ordinals.lean`). The least rank is below every rank at `Rank.zero`
(`RankLe.zero`), and a numeral is below a rank that is finite by its syntax
(`RankLe.of_ordNat`): neither compares the numeral `0` with a rank that is a variable, as the
level of a handle that a library takes as a parameter is. Under the package's binders and in
its namespace.

## Main statements
`RankLe.zero_ordinal` -/

@[expose] public section

namespace NoStepIndex
open Ordinals (Ordinal)

universe w

/-- The numeral `0` is below every ordinal rank. -/
instance RankLe.zero_ordinal (r : Ordinal.{w}) : RankLe (0 : Ordinal.{w}) r :=
  ⟨Ordinal.zero_le r⟩

end NoStepIndex

end
