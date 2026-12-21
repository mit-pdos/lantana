module

public import NoStepIndex.Model.Formula.Connectives

/-! # Open type codes

A library of type codes for the connectives (`Ty Ops`): types of data one universe below the
carrier, the types of data, the carrier, functions, lists, and the type constructors that a
development adds (`TyOps`). The quantifiers over a type of data in a lower universe hide its
liftings to the universe of the carrier (`Code.existsData`, `Code.forallData`). -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe d e

/-! ## The type codes -/

/-- The type constructors that a development adds to the type codes. -/
structure TyOps : Type (d + 2) where
  /-- The type constructors. -/
  Op : Type (d + 1)
  /-- The positions of the arguments of a type constructor. -/
  Pos : Op → Type (d + 1)
  /-- The type that a type constructor makes from the types of its arguments, at the carrier. -/
  act : (o : Op) → (Pos o → Type (d + 1)) → Type (d + 1) → Type (d + 1)

/-- No added type constructor. -/
def TyOps.none : TyOps.{d} := ⟨PEmpty, nofun, nofun⟩

/-- The type codes, with the type constructors `Ops` added. -/
inductive Ty (Ops : TyOps.{d}) : Type (d + 1) where
  /-- A type of data, one universe below the carrier. -/
  | data (α : Type d)
  /-- The types of data themselves. -/
  | types
  /-- The carrier: one element per proposition that fits at the rank (`lift_repr`). -/
  | carrier
  /-- The functions between the elements of two type codes. -/
  | arr (a b : Ty Ops)
  /-- The lists of the elements of a type code. -/
  | list (a : Ty Ops)
  /-- An added type constructor, applied to type codes. -/
  | app (o : Ops.Op) (ts : Ops.Pos o → Ty Ops)

/-- The elements of a type code at the carrier `X`. -/
def Ty.El {Ops : TyOps.{d}} (X : Type (d + 1)) : Ty Ops → Type (d + 1)
  | .data α => ULift.{d + 1} α
  | .types => Type d
  | .carrier => X
  | .arr a b => Ty.El X a → Ty.El X b
  | .list a => List (Ty.El X a)
  | .app o ts => Ops.act o (fun i => Ty.El X (ts i)) X

/-! ## The quantifiers over a type of data

Data in a concrete universe above `Type`, equal to that of the level's data, leave `d` open
(`max ?d 1 =?= 1`), so that a use gives it: `Code.existsData.{1}`. -/

section Data
variable {I : Type (max d e + 1)} [Rank I] {S A : Signature.{max d e + 1}} {B : Type (max d e)}
  [UCMRA B] {GF : Type (max d e + 1) → Type (max d e + 1)} [∀ X, UCMRA (GF X)] {r : I}
  {Ops : TyOps.{max d e}} {L : Level.{max d e + 1, max d e} S A B GF r}
  [Connectives L (Ty.El (Ops := Ops))]

private theorem exists_uLift {α : Type e} (Φ : α → IProp I B GF) :
    iprop(∃ i : ULift.{max d e + 1} (ULift.{d} α), Φ i.down.down) = iprop(∃ x : α, Φ x) :=
  Pred.ext fun _ => by
    rw [Pred.exists_holds, Pred.exists_holds]
    exact ⟨fun ⟨i, h⟩ => ⟨i.down.down, h⟩, fun ⟨x, h⟩ => ⟨⟨⟨x⟩⟩, h⟩⟩

private theorem forall_uLift {α : Type e} (Φ : α → IProp I B GF) :
    iprop(∀ i : ULift.{max d e + 1} (ULift.{d} α), Φ i.down.down) = iprop(∀ x : α, Φ x) :=
  Pred.ext fun _ => by
    rw [Pred.forall_holds, Pred.forall_holds]
    exact ⟨fun ⟨hw, h⟩ => ⟨hw, fun x => h ⟨⟨x⟩⟩⟩,
      fun ⟨hw, h⟩ => ⟨hw, fun i => h i.down.down⟩⟩

namespace Code

/-- The existential quantifier over a type of data `α` in a universe not above that of the level's
data, its meaning stated as `∃ x : α, …`. The family is composed with the lowerings, which instance
search does not unfold, so that the meaning is found through any number of abbreviations. -/
abbrev existsData {α : Type e} (p : α → Code L) : Code L :=
  («exists» (Ty.data (ULift.{d} α)) (p ∘ ULift.down ∘ ULift.down)).stated
    (fun G => iprop(∃ x : α, (p x).pred G))
    (by funext G; exact exists_uLift.{d} fun x => (p x).pred G)

/-- The universal quantifier over a type of data `α` in a universe not above that of the level's
data, its meaning stated as `∀ x : α, …`, as `Code.existsData`. -/
abbrev forallData {α : Type e} (p : α → Code L) : Code L :=
  («forall» (Ty.data (ULift.{d} α)) (p ∘ ULift.down ∘ ULift.down)).stated
    (fun G => iprop(∀ x : α, (p x).pred G))
    (by funext G; exact forall_uLift.{d} fun x => (p x).pred G)

end Code

end Data

end Formula
end NoStepIndex

end
