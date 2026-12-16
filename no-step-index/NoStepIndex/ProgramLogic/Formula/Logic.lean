module

public import NoStepIndex.ProgramLogic.Formula.Code

/-! # The connectives: a fragment over binder codes

The connectives of the logic are one fragment of the formula language (`logic El`), over binder
codes: a type `Code` and their elements `El X t` at a carrier `X`. Its operations (`Connective`) are
a pure fact, the separating conjunction, the wand, the disjunction, the persistence modality, and
the two quantifiers over the elements of a binder code; a code may decode to the carrier, so a
formula may quantify over the propositions of the rank. Its algebra reads each connective as itself.
Where the connectives are installed (`Connectives`), each is a constructor of codes whose meaning is
the connective of the meanings by `rfl`; finite separating conjunctions are derived
(`Encoded.bigSep`). See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l x

/-! ## The fragment of the connectives -/

/-- The two positions of a binary connective. -/
inductive Side : Type x where
  /-- The left operand. -/
  | left
  /-- The right operand. -/
  | right

/-- The connectives, over the binder codes `Code`. -/
inductive Connective (Code : Type x) : Type x where
  /-- A pure fact. -/
  | fact (φ : Prop)
  /-- The separating conjunction. -/
  | sep
  /-- The magic wand. -/
  | wand
  /-- The disjunction. -/
  | disj
  /-- The persistence modality. -/
  | box
  /-- The universal quantifier over the elements of the code `t`. -/
  | «forall» (t : Code)
  /-- The existential quantifier over the elements of the code `t`. -/
  | «exists» (t : Code)

/-- The positions of the children of a connective at the carrier `X`: none for a fact, two for a
binary connective, one for the modality, and the elements `El X t` for a quantifier over `t`. -/
def Connective.Pos {Code : Type x} (El : Type x → Code → Type x) :
    Connective Code → Type x → Type x
  | .fact _, _ => PEmpty
  | .sep, _ => Side
  | .wand, _ => Side
  | .disj, _ => Side
  | .box, _ => PUnit
  | .«forall» t, X => El X t
  | .«exists» t, X => El X t

/-- The fragment of the connectives over the binder codes `Code`, whose elements at a carrier are
given by `El`. -/
abbrev logic {Code : Type x} (El : Type x → Code → Type x) : Fragment.{x} :=
  ⟨Connective Code, Connective.Pos El⟩

section Logic
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}
variable {Code : Type (max u v l)} (El : Type (max u v l) → Code → Type (max u v l))

/-- The algebra of the connectives at the rank `r`: each connective is itself on the meanings of the
children. -/
def logicAlgebra : Algebra Mask Expr Val S B GF r (logic.{max u v l} El) where
  run o _ vs := match o with
    | .fact φ => iprop(⌜φ⌝)
    | .sep => iprop(vs .left ∗ vs .right)
    | .wand => iprop(vs .left -∗ vs .right)
    | .disj => iprop(vs .left ∨ vs .right)
    | .box => iprop(□ vs ⟨⟩)
    | .«forall» _ => iprop(∀ x, vs x)
    | .«exists» _ => iprop(∃ x, vs x)
  fits o _ vs h := by
    cases o with
    | fact φ => exact fits_pure _ φ
    | sep => exact (h .left).sep (h .right)
    | wand => exact (h .left).wand (h .right)
    | disj => exact (h .left).or (h .right)
    | box => exact (h ⟨⟩).intuitionistically
    | «forall» t => exact Fits.forall h
    | «exists» t => exact Fits.exists h

/-- The connectives are installed at the level `L`: `logic El` is in the signature, with
`logicAlgebra`. The binder codes are found from the level. -/
class Connectives (L : Level Mask Expr Val S B GF r) {Code : outParam (Type (max u v l))}
    (El : outParam (Type (max u v l) → Code → Type (max u v l)))
    extends FragmentIn (logic.{max u v l} El) S where
  /-- The algebra of the connectives is installed at the level. -/
  installed : AlgebraIn L (logicAlgebra (Mask := Mask) (Expr := Expr) (Val := Val) (B := B)
    (GF := GF) (r := r) (S := S) El)

attribute [instance] Connectives.installed

/-! ## The constructors -/

variable {El} {L : Level Mask Expr Val S B GF r} [Connectives L El]

open Formula.Notation

namespace Encoded

/-- A pure fact. -/
def fact (φ : Prop) : Encoded L :=
  node (logicAlgebra El) (.fact φ) nofun

/-- The separating conjunction. -/
def sep (p q : Encoded L) : Encoded L :=
  node (logicAlgebra El) .sep fun | .left => p | .right => q

/-- The magic wand. -/
def wand (p q : Encoded L) : Encoded L :=
  node (logicAlgebra El) .wand fun | .left => p | .right => q

/-- The disjunction. -/
def disj (p q : Encoded L) : Encoded L :=
  node (logicAlgebra El) .disj fun | .left => p | .right => q

/-- The persistence modality. -/
def box (p : Encoded L) : Encoded L :=
  node (logicAlgebra El) .box fun _ => p

/-- The universal quantifier over the elements of the binder code `t`. -/
def «forall» (t : Code) (p : El (Carrier B GF r) t → Encoded L) : Encoded L :=
  node (logicAlgebra El) (.«forall» t) p

/-- The existential quantifier over the elements of the binder code `t`. -/
def «exists» (t : Code) (p : El (Carrier B GF r) t → Encoded L) : Encoded L :=
  node (logicAlgebra El) (.«exists» t) p

@[simp] theorem fact_pred (φ : Prop) (G : Know) : (fact (L := L) φ).pred G = iprop(⌜φ⌝) :=
  rfl

@[simp] theorem sep_pred (p q : Encoded L) (G : Know) :
    (p.sep q).pred G = iprop(p.pred G ∗ q.pred G) :=
  rfl

@[simp] theorem wand_pred (p q : Encoded L) (G : Know) :
    (p.wand q).pred G = iprop(p.pred G -∗ q.pred G) :=
  rfl

@[simp] theorem disj_pred (p q : Encoded L) (G : Know) :
    (p.disj q).pred G = iprop(p.pred G ∨ q.pred G) :=
  rfl

@[simp] theorem box_pred (p : Encoded L) (G : Know) : p.box.pred G = iprop(□ p.pred G) :=
  rfl

@[simp] theorem forall_pred (t : Code) (p : El (Carrier B GF r) t → Encoded L) (G : Know) :
    («forall» t p).pred G = iprop(∀ x, (p x).pred G) :=
  rfl

@[simp] theorem exists_pred (t : Code) (p : El (Carrier B GF r) t → Encoded L) (G : Know) :
    («exists» t p).pred G = iprop(∃ x, (p x).pred G) :=
  rfl

/-! ## Derived codes -/

/-- Finite separating conjunctions, derived: the formula ends in the native leaf `emp`, and the
meaning is stated as the big separating conjunction of the logic. -/
def bigSep {α : Type _} (p : α → Encoded L) (xs : List α) : Encoded L :=
  (xs.foldr (fun x q => (p x).sep q) (native iprop(emp) (fits_emp r))).stated
    (fun G => iprop([∗list] x ∈ xs, (p x).pred G)) <| funext fun G => by
      induction xs with
      | nil => rfl
      | cons x xs ih => exact congrArg (fun P => iprop((p x).pred G ∗ P)) ih

@[simp] theorem bigSep_pred {α : Type _} (p : α → Encoded L) (xs : List α) (G : Know) :
    (bigSep p xs).pred G = iprop([∗list] x ∈ xs, (p x).pred G) :=
  rfl

end Encoded

end Logic

end Formula
end NoStepIndex

end

end
