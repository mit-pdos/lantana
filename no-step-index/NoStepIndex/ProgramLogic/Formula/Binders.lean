module

public import NoStepIndex.ProgramLogic.Formula.Logic

/-! # Open binder codes

One library of binder codes for the connectives of `ProgramLogic/Formula/Logic.lean`, at a carrier
in `Type (d + 1)`. A code (`Ty T`) is a type of data one universe below the carrier, the types of
data themselves, the carrier, functions and lists of codes, or a type constructor that a development
adds (`TyOps`); a tag applies to codes of any library, so a constructor of one development may wrap
the types of another. The elements of a type of data are lifted to the universe of the carrier, and
the quantifiers over a type of data hide the lifting (`Encoded.existsData`, `Encoded.forallData`).
-/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe d

/-! ## The binder codes -/

/-- The type constructors that a development adds to the binder codes: their tags, the positions of
their arguments, and their action on types. -/
structure TyOps : Type (d + 2) where
  /-- The tags of the type constructors. -/
  Tag : Type (d + 1)
  /-- The positions of the arguments of a tag. -/
  Arg : Tag → Type (d + 1)
  /-- The type that a tag makes from the types of its arguments, at the carrier. -/
  act : (o : Tag) → (Arg o → Type (d + 1)) → Type (d + 1) → Type (d + 1)

/-- No added type constructor. -/
def TyOps.none : TyOps.{d} := ⟨PEmpty, nofun, nofun⟩

/-- The binder codes, with the type constructors `T` added. -/
inductive Ty (T : TyOps.{d}) : Type (d + 1) where
  /-- A type of data, one universe below the carrier. -/
  | data (V : Type d)
  /-- The types of data themselves. -/
  | types
  /-- The carrier: a proposition of the rank, stored natively. It ranges over the raw elements of
  the carrier, of which several may lift to one proposition, so a library that means "for every
  proposition that fits" asks that what it does with the element be extensional. -/
  | lower
  /-- The functions between the elements of two codes. -/
  | arr (a b : Ty T)
  /-- The lists of the elements of a code. -/
  | list (a : Ty T)
  /-- An added type constructor, applied to codes. -/
  | ext (o : T.Tag) (ts : T.Arg o → Ty T)

/-- The elements of a binder code at the carrier `X`. -/
def Ty.El {T : TyOps.{d}} (X : Type (d + 1)) : Ty T → Type (d + 1)
  | .data V => ULift.{d + 1} V
  | .types => Type d
  | .lower => X
  | .arr a b => Ty.El X a → Ty.El X b
  | .list a => List (Ty.El X a)
  | .ext o ts => T.act o (fun i => Ty.El X (ts i)) X

/-! ## The quantifiers over a type of data -/

section Data
variable {I : Type (d + 1)} [Rank I] {Mask : Type (d + 1)} {Expr Val : Type d}
  {S : Signature.{d + 1}} {B : Type d} [UCMRA B] {GF : Type (d + 1) → Type (d + 1)}
  [∀ X, UCMRA (GF X)] {r : I} {T : TyOps.{d}}
  {L : Level.{d + 1, d, d} Mask Expr Val S B GF r} [Connectives L (Ty.El (T := T))]

open Formula.Notation

private theorem exists_uLift {V : Type d} (Φ : V → IProp I B GF) :
    iprop(∃ i : ULift.{d + 1} V, Φ i.down) = iprop(∃ x : V, Φ x) :=
  Pred.ext fun _ => by
    rw [Pred.exists_holds, Pred.exists_holds]
    exact ⟨fun ⟨i, e⟩ => ⟨i.down, e⟩, fun ⟨x, e⟩ => ⟨⟨x⟩, e⟩⟩

private theorem forall_uLift {V : Type d} (Φ : V → IProp I B GF) :
    iprop(∀ i : ULift.{d + 1} V, Φ i.down) = iprop(∀ x : V, Φ x) :=
  Pred.ext fun _ => by
    rw [Pred.forall_holds, Pred.forall_holds]
    exact ⟨fun ⟨hw, e⟩ => ⟨hw, fun x => e ⟨x⟩⟩,
      fun ⟨hw, e⟩ => ⟨hw, fun i => e i.down⟩⟩

namespace Encoded

/-- The existential quantifier over a type of data `V`, whose meaning is `∃ x : V, …`, the lifting
hidden. -/
def existsData {V : Type d} (p : V → Encoded L) : Encoded L where
  form := («exists» (Ty.data V) fun i => p i.down).form
  pred G := iprop(∃ x : V, (p x).pred G)
  read G := by
    rw [(«exists» (Ty.data V) fun i => p i.down).read G]
    exact exists_uLift fun x => (p x).pred G

/-- The universal quantifier over a type of data `V`, whose meaning is `∀ x : V, …`, the lifting
hidden. -/
def forallData {V : Type d} (p : V → Encoded L) : Encoded L where
  form := («forall» (Ty.data V) fun i => p i.down).form
  pred G := iprop(∀ x : V, (p x).pred G)
  read G := by
    rw [(«forall» (Ty.data V) fun i => p i.down).read G]
    exact forall_uLift fun x => (p x).pred G

@[simp] theorem existsData_pred {V : Type d} (p : V → Encoded L) (G : Know) :
    (existsData p).pred G = iprop(∃ x : V, (p x).pred G) :=
  rfl

@[simp] theorem forallData_pred {V : Type d} (p : V → Encoded L) (G : Know) :
    (forallData p).pred G = iprop(∀ x : V, (p x).pred G) :=
  rfl

end Encoded

end Data

end Formula
end NoStepIndex

end
