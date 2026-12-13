/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Harts
public import Lantana.ToyMach.Ranks.EraRegistry

/-! # The ranks of the harts' assertions

In the tower, a quarter of the stores and the content of the invariant on the flag own ghost
state in the base: they have the least rank (`storesQuarter_hasRank`, `storeContent_hasRank`). -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris NoStepIndex

variable {GF : WorldSig} [ToyGS_gen GF.G]

instance storesQuarter_hasRank (γs : EraNames) (l : List Nat) :
    HasRank (storesQuarter (PROP := IProp GF) γs l) Rank.zero := by
  unfold storesQuarter
  infer_instance

instance storeContent_hasRank (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId) :
    HasRank (storeContent (PROP := IProp GF) g γs γr k) Rank.zero := by
  unfold storeContent
  infer_instance

end Lantana.ToyMach
