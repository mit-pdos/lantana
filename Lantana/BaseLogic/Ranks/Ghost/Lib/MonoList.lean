/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.MonoList
public import Lantana.BaseLogic.Ranks.Ghost.Own

/-! # The ranks of append-only lists

In the tower, `MonoList.auth_own`, `MonoList.lb_own` and `MonoList.idx_own` own ghost state in the
base: they have the least rank. -/

@[expose] public noncomputable section

namespace Lantana
open Iris BI MonoList NoStepIndex Ghost

universe u
namespace MonoList

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}} {α : Type _}
  [MonoListG_gen G α]

/-- The authority has the least rank. -/
instance auth_own_hasRank (γ : GName) (dq : DFrac) (l : List α) :
    HasRank (MonoList.auth_own γ dq l : IProp I (GRes G) F) Rank.zero := by
  unfold MonoList.auth_own; infer_instance

/-- A prefix has the least rank. -/
instance lb_own_hasRank (γ : GName) (l : List α) :
    HasRank (MonoList.lb_own γ l : IProp I (GRes G) F) Rank.zero := by
  unfold MonoList.lb_own; infer_instance

/-- An entry has the least rank. -/
instance idx_own_hasRank (γ : GName) (i : Nat) (a : α) :
    HasRank (MonoList.idx_own γ i a : IProp I (GRes G) F) Rank.zero := by
  unfold MonoList.idx_own; infer_instance

end MonoList

end Lantana
end
