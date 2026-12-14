import NoStepIndex.ProgramLogic.Formula.Logic

/-! # Open binder codes

The connectives quantify over the elements of binder codes, a parameter of their fragment
(`NoStepIndex/ProgramLogic/Formula/Logic.lean`). This file gives one library of binder codes for
that parameter, at a carrier in `Type (d + 1)`. A code (`Ty T`) is any type of data one universe
below the carrier (`Ty.data V`), the types of data themselves (`Ty.types`), the carrier
(`Ty.lower`: a proposition of the rank stored natively), functions and lists of codes, and the
type constructors that a development adds (`Ty.ext`): a development gives its tags, the
positions of their arguments and their action on types (`TyOps`), and a tag applies to codes of
any library, so a constructor of one development may wrap the types of another. `Ty.El X t` are
the elements of `t` at the carrier `X`; `TyOps.none` adds no type constructor.

The elements of `Ty.data V` are lifted to the universe of the carrier (`ULift`). At a level where
the connectives over these codes are installed, the quantifiers over a type of data hide the
lifting (`Encoded.existsData`, `Encoded.forallData`): their meanings are `∃ x : V, …` and
`∀ x : V, …`, by computation.

| Statement | Here |
|---|---|
| the type constructors that a development adds, none | `TyOps`, `TyOps.none` |
| the binder codes and their elements | `Ty`, `Ty.El` |
| the quantifiers over a type of data | `Encoded.existsData`, `Encoded.forallData` | -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe d

/-! ## The binder codes -/

/-- The type constructors that a development adds to the binder codes: their tags, the positions
of the arguments of a tag, and the action of a tag on the types of its arguments and the
carrier. -/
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
  /-- The carrier: a proposition of the rank, stored natively. -/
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
  {L : Level.{d + 1, d, d} Mask Expr Val S B GF r} [InvIn GF (Form Mask Expr Val S)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  [Connectives L (Ty.El (T := T))]

set_option hygiene false in
/-- The knowledges of the rank `r`. -/
local notation "Know" => Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF

/-- An existential quantifier over the lifting of a type is one over the type. -/
private theorem exists_uLift {V : Type d} (Φ : V → IProp I B GF) :
    iprop(∃ i : ULift.{d + 1} V, Φ i.down) = iprop(∃ x : V, Φ x) :=
  Pred.ext fun _ => by
    rw [Pred.exists_holds, Pred.exists_holds]
    exact ⟨fun ⟨i, e⟩ => ⟨i.down, e⟩, fun ⟨x, e⟩ => ⟨⟨x⟩, e⟩⟩

/-- A universal quantifier over the lifting of a type is one over the type. -/
private theorem forall_uLift {V : Type d} (Φ : V → IProp I B GF) :
    iprop(∀ i : ULift.{d + 1} V, Φ i.down) = iprop(∀ x : V, Φ x) :=
  Pred.ext fun _ => by
    rw [Pred.forall_holds, Pred.forall_holds]
    exact ⟨fun ⟨hw, e⟩ => ⟨hw, fun x => e ⟨x⟩⟩,
      fun ⟨hw, e⟩ => ⟨hw, fun i => e i.down⟩⟩

namespace Encoded

/-- **The existential quantifier over a type of data** `V`: the node of the quantifier over
`Ty.data V`, whose meaning is `∃ x : V, …`, the lifting hidden. -/
def existsData {V : Type d} (p : V → Encoded L) : Encoded L where
  form := («exists» (Ty.data V) fun i => p i.down).form
  pred G := iprop(∃ x : V, (p x).pred G)
  read G h := by
    rw [(«exists» (Ty.data V) fun i => p i.down).read G h]
    exact exists_uLift fun x => (p x).pred G

/-- **The universal quantifier over a type of data** `V`: the node of the quantifier over
`Ty.data V`, whose meaning is `∀ x : V, …`, the lifting hidden. -/
def forallData {V : Type d} (p : V → Encoded L) : Encoded L where
  form := («forall» (Ty.data V) fun i => p i.down).form
  pred G := iprop(∀ x : V, (p x).pred G)
  read G h := by
    rw [(«forall» (Ty.data V) fun i => p i.down).read G h]
    exact forall_uLift fun x => (p x).pred G

/-- The meaning of an existential quantifier over a type of data. -/
@[simp] theorem existsData_pred {V : Type d} (p : V → Encoded L) (G : Know) :
    (existsData p).pred G = iprop(∃ x : V, (p x).pred G) :=
  rfl

/-- The meaning of a universal quantifier over a type of data. -/
@[simp] theorem forallData_pred {V : Type d} (p : V → Encoded L) (G : Know) :
    (forallData p).pred G = iprop(∀ x : V, (p x).pred G) :=
  rfl

end Encoded

end Data

end Formula
end NoStepIndex

end
