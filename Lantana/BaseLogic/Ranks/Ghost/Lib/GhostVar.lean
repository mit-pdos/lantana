/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.GhostVar
public import Lantana.BaseLogic.Ranks.Ghost.Own

/-! # The ranks of ghost variables

In the tower, `ghost_var` own ghost state in the base: they have the least rank. -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.Std DFrac DFracAgree ProofMode NoStepIndex Ghost

universe u w
variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}} {A : Type w}
  [GhostVarG_gen G A]

/-- A ghost variable has the least rank. -/
instance HasRank.ghost_var (γ : GName) (dq : DFrac) (a : A) :
    HasRank (Lantana.ghost_var γ dq a : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.ghost_var; infer_instance

end Lantana

end
