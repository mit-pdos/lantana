import NoStepIndex.Examples.ProgramLogic.Formula.Client
import NoStepIndex.Examples.ProgramLogic.Formula.Cells

/-! # Linking the client at a second assembly

The callback that stores itself is proved once, at an abstract signature
(`NoStepIndex/Examples/ProgramLogic/Formula/Client.lean`), and linked here at an assembly that its
author did not know: a signature of three fragments, one of them defined in this file by a third
party, with binder codes extended by a type constructor of that party.

**What linking is.** A library is proved at an abstract signature: it states the fragments that it
needs by their installation classes (the fragment at a slot, `FragmentIn`, and its algebra there,
`AlgebraIn`, bundled as `Connectives L El`, `Handles L`, `Conjunction L`) and reasons by the local
reduction law (`Level.reduce`, `NoStepIndex/ProgramLogic/Formula/Formula.lean`), through the
constructors of codes, so it never unfolds the table of a level. Linking is instantiation: the
signature is fixed when a world is made, and a proof at the abstract signature is applied to the
level of that world. The witnesses of a fragment are found by instance search; where a fragment is
installed twice (at two slots), they may be given explicitly, and the libraries that share a name
use the same ones. Nothing relates two worlds: no theorem converts the names of one world into the
names of the other, and the client's closed theorem holds at each.

**A fragment of a third party.** The conjunction `∧` is a fragment (`conjunction`: one operation,
two children), whose algebra reads the node as the conjunction of the meanings of its children,
which fits at `Rank.succ r` when they do (`conjunctionAlgebra`, by `Fits.and`). It is installed at
a level by `Conjunction L`, and its constructor of codes `Encoded.and` has the meaning
`p.pred G ∧ q.pred G` by `rfl` (`Encoded.and_pred`). The constructor is in the namespace of the
codes, for dot notation. At a global knowledge, the reading of the code is the conjunction of the
readings of the children (`Encoded.read_and`, from `Encoded.read`, that is from the local reduction
law).

**A type constructor of a third party.** The binder codes `Ty T`
(`NoStepIndex/ProgramLogic/Formula/Binders.lean`) take the type constructors that a development
adds: here one unary constructor, `Option`, on any code (`optionOps`, `option`), the carrier
included.

**The assembly.** A signature of three slots (`Slot`, `parts`, `sig`): the connectives over the
binder codes `Ty optionOps`, the handles of invariants, and the conjunction; its algebras at the
rank `0` (`algebras`) and the ground level made from them (`level`, `Level.ground`); the
instances of the three fragments. The base is the heap, and the ghost state is the invariants
whose names are the formulas of this signature. At this level:

* the client's closed theorem holds by instantiation (`safety`), as it holds at the world of the
  examples (`FormulaWorld.Cells.exchange_safe`,
  `NoStepIndex/Examples/ProgramLogic/Formula/Cells.lean`);
* a quantifier over `List (Option Raw)` and over `Option (Raw → Raw)`, the new type constructor
  inside and outside the built-in ones, and over the types of data themselves (`Ty.types`), has
  its meaning by `rfl` (`exists_list_option_pred`, `forall_option_arr_pred`, `exists_types_pred`);
* a code of the three fragments in one formula, the handle of a code next to a claim and a fact
  under the conjunction, reads at a global knowledge as its meaning (`read_handleAndClaim`).

| Statement | Here |
|---|---|
| the fragment of the conjunction, its algebra | `conjunction`, `conjunctionAlgebra` |
| the conjunction installed at a level | `Conjunction` |
| the code of a conjunction and its meaning | `Encoded.and`, `Encoded.and_pred` |
| its reading at a global knowledge: the conjunction of the readings | `Encoded.read_and` |
| the type constructor `Option` of the binder codes | `optionOps`, `option` |
| the signature of three slots, its algebras, its level | `sig`, `algebras`, `level` |
| the client at the world of the examples | `FormulaWorld.Cells.exchange_safe` |
| the client at this assembly | `safety` |
| a quantifier over `List (Option Raw)` | `exists_list_option_pred` |
| a quantifier over `Option (Raw → Raw)` | `forall_option_arr_pred` |
| a quantifier over the types of data | `exists_types_pred` |
| the three fragments in one formula, read at a global knowledge | `read_handleAndClaim` | -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open Ordinals

universe u v l x

/-! ## The conjunction, a fragment of a third party -/

namespace FormulaLink
open Formula

/-- **The fragment of the conjunction**: one operation, with two children. -/
abbrev conjunction : Fragment.{x} := ⟨PUnit, fun _ _ => Side⟩

section Conjunction
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}

/-- **The algebra of the conjunction** at the rank `r`: the conjunction of the meanings of the
two children. -/
def conjunctionAlgebra : Algebra Mask Expr Val S B GF r conjunction.{max u v l} where
  run _ _ vs := iprop(vs .left ∧ vs .right)
  fits _ _ _ h := (h .left).and (h .right)

/-- **The conjunction is installed at the level `L`**: the fragment `conjunction` is in the
signature, and `conjunctionAlgebra` is its algebra at `L`. -/
class Conjunction (L : Level Mask Expr Val S B GF r)
    extends FragmentIn conjunction.{max u v l} S where
  /-- The algebra of the conjunction is installed at the level. -/
  installed : AlgebraIn L (conjunctionAlgebra (Mask := Mask) (Expr := Expr) (Val := Val)
    (B := B) (GF := GF) (r := r) (S := S))

attribute [instance] Conjunction.installed

end Conjunction

end FormulaLink

namespace Formula.Encoded
open FormulaLink

variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val S)] {r : I}
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {L : Level Mask Expr Val S B GF r} [Conjunction L]

set_option hygiene false in
/-- The knowledges of the rank `r`. -/
local notation "Know" => Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF

/-- **The conjunction** of two codes: the node of the conjunction over them. -/
def and (p q : Encoded L) : Encoded L :=
  node conjunctionAlgebra ⟨⟩ fun | .left => p | .right => q

/-- The meaning of a conjunction. -/
@[simp] theorem and_pred (p q : Encoded L) (G : Know) :
    (p.and q).pred G = iprop(p.pred G ∧ q.pred G) :=
  rfl

/-- **The reading of a conjunction** at a global knowledge is the conjunction of the readings of
its children (`Encoded.read`). -/
theorem read_and (p q : Encoded L) {G : Know} (hG : L.Global G) :
    L.eval G (p.and q).form = iprop(L.eval G p.form ∧ L.eval G q.form) := by
  rw [(p.and q).read G hG, p.read G hG, q.read G hG]
  rfl

end Formula.Encoded

/-! ## The second assembly -/

namespace FormulaLink
open Formula

/-- **The type constructors of the assembly**: one unary constructor, `Option`, on any code. -/
def optionOps : TyOps.{0} where
  Tag := PUnit
  Arg _ := PUnit
  act _ args _ := Option (args ⟨⟩)

/-- `Option` of a binder code. -/
abbrev option (a : Ty optionOps) : Ty optionOps := .ext ⟨⟩ fun _ => a

/-- The masks: the sets of names below the rank `1`. -/
abbrev Mask : Type 1 := MaskAt (0 : Ordinal.{0})

/-- The elements of the binder codes, with the type constructor `Option`. -/
abbrev El : Type 1 → Ty optionOps → Type 1 := Ty.El

/-- The slots of the signature. -/
inductive Slot : Type where
  /-- The connectives. -/
  | connectives
  /-- The handles of invariants. -/
  | handles
  /-- The conjunction. -/
  | conjunction

/-- The fragments of the assembly: the connectives over `Ty optionOps`, the handles of
invariants, and the conjunction. -/
def parts : Slot → Fragment.{1}
  | .connectives => logic El
  | .handles => handles
  | .conjunction => conjunction

/-- The signature of the assembly. -/
abbrev sig : Signature.{1} := ⟨Slot, parts⟩

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapCam Loc (Option Val) × Unit

/-- The ghost state: invariants whose names are the formulas of the signature. -/
abbrev GF : Type 1 → Type 1 := Over (Form Mask Exp Val sig) RegF

/-- The carrier of the rank `0`. -/
abbrev Raw : Type 1 := Carrier Base GF (0 : Ordinal.{0})

/-- The knowledges. -/
abbrev Know : Type 1 := Claim Mask Exp Val sig Raw → IProp Ordinal.{0} Base GF

/-- The connectives are the fragment at the slot `connectives`. -/
instance instFragmentInLogic : FragmentIn (logic El) sig := ⟨.connectives, rfl⟩

/-- The handles are the fragment at the slot `handles`. -/
instance instFragmentInHandles : FragmentIn handles sig := ⟨.handles, rfl⟩

/-- The conjunction is the fragment at the slot `conjunction`. -/
instance instFragmentInConjunction : FragmentIn conjunction sig := ⟨.conjunction, rfl⟩

/-- The algebras of the rank `0`: the connectives, the handles and the conjunction. -/
def algebras : (i : Slot) → Algebra Mask Exp Val sig Base GF (0 : Ordinal.{0}) (sig.part i)
  | .connectives => logicAlgebra El
  | .handles => handlesAlgebra
  | .conjunction => conjunctionAlgebra

/-- The level: the ground level of the rank `0`, made from the algebras. -/
abbrev level : Level Mask Exp Val sig Base GF (0 : Ordinal.{0}) := Level.ground algebras

/-- The connectives are installed at the level, over the binder codes `Ty optionOps`. -/
instance instConnectivesLevel : Connectives level El :=
  { instFragmentInLogic with installed := ⟨rfl⟩ }

/-- The handles are installed at the level. -/
instance instHandlesLevel : Handles level := { instFragmentInHandles with installed := ⟨rfl⟩ }

/-- The conjunction is installed at the level. -/
instance instConjunctionLevel : Conjunction level :=
  { instFragmentInConjunction with installed := ⟨rfl⟩ }

/-! ## The client, and the codes of the assembly -/

/-- **The client at this assembly**: the program is safe from the empty heap
(`FormulaClient.exchange_safe`, at the level and its full mask). -/
theorem safety : FormulaClient.Safe :=
  FormulaClient.exchange_safe level (MaskAt.full 0) rfl

/-- The meaning of an existential quantifier over `List (Option Raw)`: the type constructor of the
assembly inside a built-in one, around the carrier. -/
theorem exists_list_option_pred (p : List (Option Raw) → Encoded level) (G : Know) :
    (Encoded.exists (L := level) (Ty.list (option .lower)) p).pred G =
      iprop(∃ xs : List (Option Raw), (p xs).pred G) :=
  rfl

/-- The meaning of a universal quantifier over `Option (Raw → Raw)`: the type constructor of the
assembly outside a built-in one. -/
theorem forall_option_arr_pred (p : Option (Raw → Raw) → Encoded level) (G : Know) :
    (Encoded.forall (L := level) (option (.arr .lower .lower)) p).pred G =
      iprop(∀ f : Option (Raw → Raw), (p f).pred G) :=
  rfl

/-- The meaning of an existential quantifier over the types of data themselves. -/
theorem exists_types_pred (p : Type → Encoded level) (G : Know) :
    (Encoded.exists (L := level) Ty.types p).pred G = iprop(∃ V : Type, (p V).pred G) :=
  rfl

/-- **A code of the three fragments**: the handle of the code `p` in the namespace `N` (the
handles), and the claim `c` next to the fact `φ` (the connectives), under the conjunction. -/
def handleAndClaim (p : Encoded level) (N : Name → Prop) (c : Claim Mask Exp Val sig Raw)
    (φ : Prop) : Encoded level :=
  (p.inv N).and ((Encoded.call c).sep (Encoded.fact φ))

/-- **The code of the three fragments reads as its meaning** at a global knowledge `G`: the
handle, and the claim of `G` next to the fact. -/
theorem read_handleAndClaim (p : Encoded level) (N : Name → Prop)
    (c : Claim Mask Exp Val sig Raw) (φ : Prop) {G : Know} (hG : level.Global G) :
    level.eval G (handleAndClaim p N c φ).form = iprop(p.handle N ∧ (G c ∗ ⌜φ⌝)) :=
  (handleAndClaim p N c φ).read G hG

end FormulaLink
end NoStepIndex

end
