/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.MonoZ
public import Lantana.BaseLogic.Ranks.Ghost.Lib.MonoNat

/-! # The ranks of monotone integers

In the tower, `MonoZ.auth_own` and `MonoZ.lb_own` own ghost state in the base: they have the least
rank. -/

@[expose] public noncomputable section

namespace Lantana
open Iris BI NoStepIndex Ghost

universe u
namespace MonoZ

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}
  [MonoZG_gen G]

variable {γ : GName}
/-- The authority has the least rank. -/
instance auth_own_hasRank (γ : GName) (dq : DFrac) (n : Int) :
    HasRank (MonoZ.auth_own γ dq n : IProp I (GRes G) F) Rank.zero := by
  unfold MonoZ.auth_own; infer_instance

/-- A lower bound has the least rank. -/
instance lb_own_hasRank (γ : GName) (n : Int) :
    HasRank (MonoZ.lb_own γ n : IProp I (GRes G) F) Rank.zero := by
  unfold MonoZ.lb_own; infer_instance

end MonoZ

end Lantana
end
