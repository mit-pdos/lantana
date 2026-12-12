module

public import NoStepIndex.Model.Tower.World
public import NoStepIndex.Model.Logic.Own

/-! # The propositions of the tower

`IProp I B GF` is the one type of propositions of the tower: the upward-closed predicates on the
whole world. It carries no rank. This file fixes what it means for a resource to live below a
rank. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris

universe u v

section
variable (I : Type u) [Rank I] (B : Type v) [UCMRA B] (GF : Type (max u v) → Type (max u v))
  [∀ X, UCMRA (GF X)]

/-- The propositions of the tower: predicates on the whole world. -/
abbrev IProp : Type (max u v) := Pred (World I B GF)

end

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The resource `a` lives below rank `r`: it is the unit at the ghost state of every rank not
below `r`. Ownership of such a resource only observes the world below `r`. -/
def LivesBelow (r : I) (a : World I B GF) : Prop := sect r (proj r a) = a

end

end NoStepIndex

end
