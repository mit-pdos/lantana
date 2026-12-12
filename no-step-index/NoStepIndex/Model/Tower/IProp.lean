import NoStepIndex.Model.Tower.World
import NoStepIndex.Model.Logic.Own
import NoStepIndex.Model.Inv.Registry

/-! # The propositions, names and labels of the tower

`IProp I B U` is the one type of propositions of the tower: the upward-closed predicates on the
whole world. It carries no rank. This file fixes the vocabulary shared by the rest of `Tower/`:
invariant names, labels, cuts, and what it means for a resource to live below a rank. -/

namespace NoStepIndex
open Iris

universe u v

section
variable (I : Type u) [Rank I] (B : Type v) [UCMRA B] (U : Type (max u v) → Type (max u v))

/-- The propositions of the tower: predicates on the whole world. -/
abbrev IProp : Type (max u v) := Pred (World I B U)

/-- An invariant name: a rank and a name local to that rank. -/
abbrev IName : Type u := I × Name

/-- A label: a rank `r` and, at that rank, either a raw predicate on the world below `r`
(native storage) or an application label in `U (Carrier B U r)` (interpreted by a decoder), which
may carry raw predicates on the world below `r`. -/
abbrev Label : Type (max u v) := (r : I) × LabelAt B U r

end

section
variable {I : Type u} [Rank I]

/-- The cut at `b`: the names of rank below `b`. It is the domain of the world satisfaction that
a proposition fitting at rank `b` may mention. -/
def cut (b : I) : NSet (IName I) := fun k => k.1 < b

theorem cut_mono {a b : I} (h : a ≤ b) : NSet.Subset (cut a) (cut b) :=
  fun _ hk => Rank.lt_of_lt_of_le hk h

end

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}

/-- The resource `a` lives below rank `r`: it is the unit at every registry of rank not below
`r`. Ownership of such a resource only observes the world below `r`. -/
def LivesBelow (r : I) (a : World I B U) : Prop := sect r (proj r a) = a

end

end NoStepIndex
