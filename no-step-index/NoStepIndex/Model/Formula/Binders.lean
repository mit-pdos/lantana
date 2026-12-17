import NoStepIndex.Model.Formula.Connectives

/-! # Open type codes

One library of type codes for the connectives of `Model/Formula/Connectives.lean`, at a carrier
in `Type (d + 1)`. A type code (`Ty Ops`) is a type of data one universe below the carrier, the
types of data themselves, the carrier, functions and lists of type codes, or a type constructor
that a development adds (`TyOps`), applied to type codes of any library, so a type constructor of
one development may wrap the types of another; its elements at a carrier are given by `Ty.El`. The
elements of a type of data are lifted to the universe of the carrier, and the quantifiers over a
type of data hide the lifting (`Code.existsData`, `Code.forallData`).
-/

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe d

/-! ## The type codes -/

/-- The type constructors that a development adds to the type codes: their operations, the
positions of their arguments, and their action on types. -/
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
  /-- The carrier: a proposition of the rank, stored natively. It ranges over the raw elements of
  the carrier, of which several may lift to one proposition, so a library that means "for every
  proposition that fits" asks that what it does with the element be extensional. -/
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

/-! ## The quantifiers over a type of data -/

section Data
variable {I : Type (d + 1)} [Rank I] {S A : Signature.{d + 1}} {B : Type d} [UCMRA B]
  {GF : Type (d + 1) → Type (d + 1)} [∀ X, UCMRA (GF X)] {r : I} {Ops : TyOps.{d}}
  {L : Level.{d + 1, d} S A B GF r} [Connectives L (Ty.El (Ops := Ops))]

open Formula.Notation

private theorem exists_uLift {α : Type d} (Φ : α → IProp I B GF) :
    iprop(∃ i : ULift.{d + 1} α, Φ i.down) = iprop(∃ x : α, Φ x) :=
  Pred.ext fun _ => by
    rw [Pred.exists_holds, Pred.exists_holds]
    exact ⟨fun ⟨i, e⟩ => ⟨i.down, e⟩, fun ⟨x, e⟩ => ⟨⟨x⟩, e⟩⟩

private theorem forall_uLift {α : Type d} (Φ : α → IProp I B GF) :
    iprop(∀ i : ULift.{d + 1} α, Φ i.down) = iprop(∀ x : α, Φ x) :=
  Pred.ext fun _ => by
    rw [Pred.forall_holds, Pred.forall_holds]
    exact ⟨fun ⟨hw, e⟩ => ⟨hw, fun x => e ⟨x⟩⟩,
      fun ⟨hw, e⟩ => ⟨hw, fun i => e i.down⟩⟩

namespace Code

/-- The existential quantifier over a type of data `α`, whose meaning is `∃ x : α, …`, the lifting
hidden. -/
abbrev existsData {α : Type d} (p : α → Code L) : Code L where
  form := («exists» (Ty.data α) fun i => p i.down).form
  pred G := iprop(∃ x : α, (p x).pred G)
  read G := by
    rw [(«exists» (Ty.data α) fun i => p i.down).read G]
    exact exists_uLift fun x => (p x).pred G

/-- The universal quantifier over a type of data `α`, whose meaning is `∀ x : α, …`, the lifting
hidden. -/
abbrev forallData {α : Type d} (p : α → Code L) : Code L where
  form := («forall» (Ty.data α) fun i => p i.down).form
  pred G := iprop(∀ x : α, (p x).pred G)
  read G := by
    rw [(«forall» (Ty.data α) fun i => p i.down).read G]
    exact forall_uLift fun x => (p x).pred G

end Code

end Data

end Formula
end NoStepIndex
