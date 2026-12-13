/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.MonoNat
public import Lantana.BaseLogic.Ranks.Ghost.Own

/-! # The ranks of monotone naturals

In the tower, `MonoNat.auth_own` and `MonoNat.lb_own` own ghost state in the base: they have the
least rank. -/

@[expose] public noncomputable section

namespace Lantana
open Iris Auth BI MonoNat NoStepIndex Ghost

universe u
namespace MonoNat

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}
  [MonoNatG_gen G]

open MonoNatG_gen

variable {γ : GName}

/-- The authority has the least rank. -/
instance auth_own_hasRank (γ : GName) (dq : DFrac) (n : MaxNat) :
    HasRank (MonoNat.auth_own γ dq n : IProp I (GRes G) F) Rank.zero := by
  unfold MonoNat.auth_own; infer_instance

/-- A lower bound has the least rank. -/
instance lb_own_hasRank (γ : GName) (n : MaxNat) :
    HasRank (MonoNat.lb_own γ n : IProp I (GRes G) F) Rank.zero := by
  unfold MonoNat.lb_own; infer_instance

end MonoNat

end Lantana
end
