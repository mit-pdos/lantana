/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Own
public import Lantana.BaseLogic.Ranks.Logic

/-! # The rank of ghost ownership

In the tower, `iOwn γ a` is ownership of the base, so it fits at every rank (`fits_iOwn`) and has
the least rank (`iOwn_hasRank`). -/

@[expose] public noncomputable section

namespace Lantana.Ghost
open Iris NoStepIndex

universe u v

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)]
  {G : GSig.{u}} {A : Type v} [ORA A] [E : ElemG G A]

theorem fits_iOwn (r : I) (γ : GName) (a : A) :
    Fits r (iOwn γ a : NoStepIndex.IProp I (GRes G) F) := by
  unfold iOwn; exact fits_ownM (livesBelow_base r _)

/-- Ownership of ghost state has the least rank. -/
instance iOwn_hasRank (γ : GName) (a : A) :
    HasRank (iOwn γ a : NoStepIndex.IProp I (GRes G) F) Rank.zero :=
  ⟨fits_iOwn _ γ a⟩

end Lantana.Ghost

end
