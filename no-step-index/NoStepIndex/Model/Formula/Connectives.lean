import NoStepIndex.Model.Formula.Code

/-! # The connectives: a fragment over binder codes

The connectives of the logic are one fragment of the formula language (`connectives El`), over
binder codes: a type `TyCode` and their elements `El X t` at a carrier `X`. Its operations
(`Connective`) are a pure fact, the separating conjunction, the wand, the disjunction, the
persistence modality, and the two quantifiers over the elements of a binder code; a code may decode
to the carrier, so a formula may quantify over the propositions of the rank. Its algebra reads each
connective as itself. Where the connectives are installed (`Connectives`), each is a constructor of
codes whose meaning is the connective of the meanings by `rfl`; finite separating conjunctions are
derived (`Code.bigSepL`). See `docs/two-foundations.md` §5. -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v x

/-! ## The fragment of the connectives -/

/-- The two positions of a binary connective. -/
inductive Side : Type x where
  /-- The left operand. -/
  | left
  /-- The right operand. -/
  | right

/-- The connectives, over the binder codes `TyCode`. -/
inductive Connective (TyCode : Type x) : Type x where
  /-- A pure fact. -/
  | protected pure (φ : Prop)
  /-- The separating conjunction. -/
  | sep
  /-- The magic wand. -/
  | wand
  /-- The disjunction. -/
  | protected or
  /-- The persistence modality. -/
  | box
  /-- The universal quantifier over the elements of the code `t`. -/
  | «forall» (t : TyCode)
  /-- The existential quantifier over the elements of the code `t`. -/
  | «exists» (t : TyCode)

/-- The positions of the children of a connective at the carrier `X`: none for a fact, two for a
binary connective, one for the modality, and the elements `El X t` for a quantifier over `t`. -/
def Connective.Pos {TyCode : Type x} (El : Type x → TyCode → Type x) :
    Connective TyCode → Type x → Type x
  | .pure _, _ => PEmpty
  | .sep, _ => Side
  | .wand, _ => Side
  | .or, _ => Side
  | .box, _ => PUnit
  | .«forall» t, X => El X t
  | .«exists» t, X => El X t

/-- The fragment of the connectives over the binder codes `TyCode`, whose elements at a carrier are
given by `El`. -/
abbrev connectives {TyCode : Type x} (El : Type x → TyCode → Type x) : Fragment.{x} :=
  ⟨Connective TyCode, Connective.Pos El⟩

section Logic
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}
variable {TyCode : Type (max u v)} (El : Type (max u v) → TyCode → Type (max u v))

/-- The algebra of the connectives at the rank `r`: each connective is itself on the meanings of the
children. -/
def connectivesAlgebra : Algebra S A B GF r (connectives.{max u v} El) where
  eval o _ vs := match o with
    | .pure φ => iprop(⌜φ⌝)
    | .sep => iprop(vs .left ∗ vs .right)
    | .wand => iprop(vs .left -∗ vs .right)
    | .or => iprop(vs .left ∨ vs .right)
    | .box => iprop(□ vs ⟨⟩)
    | .«forall» _ => iprop(∀ x, vs x)
    | .«exists» _ => iprop(∃ x, vs x)
  fits o _ vs h := by
    cases o with
    | pure φ => exact fits_pure _ φ
    | sep => exact (h .left).sep (h .right)
    | wand => exact (h .left).wand (h .right)
    | or => exact (h .left).or (h .right)
    | box => exact (h ⟨⟩).intuitionistically
    | «forall» t => exact Fits.forall h
    | «exists» t => exact Fits.exists h

/-- The connectives are installed at the level `L`: `connectives El` is in the signature, with
`connectivesAlgebra`. The binder codes are found from the level. -/
class Connectives (L : Level S A B GF r) {TyCode : outParam (Type (max u v))}
    (El : outParam (Type (max u v) → TyCode → Type (max u v)))
    extends FragmentIn (connectives.{max u v} El) S where
  /-- The algebra of the connectives is installed at the level. -/
  installed : AlgebraIn L (connectivesAlgebra (A := A) (B := B) (GF := GF) (r := r) (S := S) El)

attribute [instance] Connectives.installed

/-! ## The constructors -/

variable {El} {L : Level S A B GF r} [Connectives L El]

open Formula.Notation

namespace Code

/-- A pure fact. -/
protected def pure (φ : Prop) : Code L :=
  node (connectivesAlgebra El) (.pure φ) nofun

/-- The separating conjunction. -/
def sep (p q : Code L) : Code L :=
  node (connectivesAlgebra El) .sep fun | .left => p | .right => q

/-- The magic wand. -/
def wand (p q : Code L) : Code L :=
  node (connectivesAlgebra El) .wand fun | .left => p | .right => q

/-- The disjunction. -/
protected def or (p q : Code L) : Code L :=
  node (connectivesAlgebra El) .or fun | .left => p | .right => q

/-- The persistence modality. -/
def box (p : Code L) : Code L :=
  node (connectivesAlgebra El) .box fun _ => p

/-- The universal quantifier over the elements of the binder code `t`. -/
def «forall» (t : TyCode) (p : El (Carrier B GF r) t → Code L) : Code L :=
  node (connectivesAlgebra El) (.«forall» t) p

/-- The existential quantifier over the elements of the binder code `t`. -/
def «exists» (t : TyCode) (p : El (Carrier B GF r) t → Code L) : Code L :=
  node (connectivesAlgebra El) (.«exists» t) p

@[simp] theorem pure_pred (φ : Prop) (G : Know) : (Code.pure (L := L) φ).pred G = iprop(⌜φ⌝) :=
  rfl

@[simp] theorem sep_pred (p q : Code L) (G : Know) :
    (p.sep q).pred G = iprop(p.pred G ∗ q.pred G) :=
  rfl

@[simp] theorem wand_pred (p q : Code L) (G : Know) :
    (p.wand q).pred G = iprop(p.pred G -∗ q.pred G) :=
  rfl

@[simp] theorem or_pred (p q : Code L) (G : Know) :
    (p.or q).pred G = iprop(p.pred G ∨ q.pred G) :=
  rfl

@[simp] theorem box_pred (p : Code L) (G : Know) : p.box.pred G = iprop(□ p.pred G) :=
  rfl

@[simp] theorem forall_pred (t : TyCode) (p : El (Carrier B GF r) t → Code L) (G : Know) :
    («forall» t p).pred G = iprop(∀ x, (p x).pred G) :=
  rfl

@[simp] theorem exists_pred (t : TyCode) (p : El (Carrier B GF r) t → Code L) (G : Know) :
    («exists» t p).pred G = iprop(∃ x, (p x).pred G) :=
  rfl

/-! ## Derived codes -/

/-- Finite separating conjunctions, derived: the formula ends in the native leaf `emp`, and the
meaning is stated as the big separating conjunction of the logic. -/
def bigSepL {α : Type _} (p : α → Code L) (xs : List α) : Code L :=
  (xs.foldr (fun x q => (p x).sep q) (native iprop(emp) (fits_emp r))).stated
    (fun G => iprop([∗list] x ∈ xs, (p x).pred G)) <| funext fun G => by
      induction xs with
      | nil => rfl
      | cons x xs ih => exact congrArg (fun P => iprop((p x).pred G ∗ P)) ih

@[simp] theorem bigSepL_pred {α : Type _} (p : α → Code L) (xs : List α) (G : Know) :
    (bigSepL p xs).pred G = iprop([∗list] x ∈ xs, (p x).pred G) :=
  rfl

end Code

end Logic

end Formula
end NoStepIndex

end
