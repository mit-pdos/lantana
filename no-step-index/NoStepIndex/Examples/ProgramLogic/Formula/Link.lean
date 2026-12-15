import NoStepIndex.Examples.ProgramLogic.Formula.Client
import NoStepIndex.Examples.ProgramLogic.Formula.World

/-! # Linking the client at a second assembly

The callback that stores itself is proved once, at an abstract signature
(`Examples/ProgramLogic/Formula/Client.lean`), and linked here at an assembly that its author did
not know: a signature of three fragments, one of them defined in this file by a third party, with
binder codes extended by a type constructor of that party (`docs/two-foundations.md` §5, "What a
user gets").

**What linking is.** A library is proved at an abstract signature: it states the fragments that it
needs by their installation classes (the fragment at a slot, `FragmentIn`, and its algebra there,
`AlgebraIn`, bundled as `Connectives L El`, `Handles L`, `Conjunction L`) and reasons by the local
reduction law (`Level.reduce`, `ProgramLogic/Formula/Formula.lean`), through the constructors of
codes, so it never unfolds the table of a level. Linking is instantiation: the signature is fixed
when a world is made, and a proof at the abstract signature is applied to the level of that
world. The witnesses of a fragment are found by instance search; where a fragment is
installed twice (at two slots), they may be given explicitly, and the libraries that share a name
use the same ones. Nothing relates two worlds: no theorem converts the names of one world into the
names of the other, and the client's closed theorem holds at each.

**A fragment of a third party.** The conjunction `∧` is a fragment (`conjunction`: one operation,
two children), whose algebra reads the node as the conjunction of the meanings of its children,
which fits at `Rank.succ r` when they do (`conjunctionAlgebra`, by `Fits.and`). It is installed at
a level by `Conjunction L`, and its constructor of codes `Encoded.and` has the meaning
`p.pred G ∧ q.pred G` by `rfl` (`Encoded.and_pred`). The constructor and its two lemmas are
declared in the namespace of the codes, `Formula.Encoded`, for dot notation: this file is the one
example that declares into a namespace of the theory, as the pattern for the fragment of a third
party. At every knowledge, the reading of the code is the conjunction of the readings of the
children (`Encoded.read_and`, from `Encoded.read`, that is from the local reduction law).

**A type constructor of a third party.** The binder codes `Ty T`
(`ProgramLogic/Formula/Binders.lean`) take the type constructors that a development adds: here one
unary constructor, `Option`, on any code (`optionOps`, `option`), the carrier included.

**The assembly.** A signature of three slots (`Slot`, `parts`, `sig`): the connectives over the
binder codes `Ty optionOps`, the handles of invariants, and the conjunction; its algebras at the
rank `0` (`algebras`) and the ground level made from them (`level`, `Level.ground`); the
instances of the three fragments. The base is the heap, and the ghost state is the invariants
whose names are the formulas of this signature. At this level:

* the client's closed theorem holds by instantiation (`safety`), as it holds at the world of the
  examples (`exchange_safe`):
  the same statement at two assemblies, which is what linking is;
* a quantifier over `List (Option Raw)` and over `Option (Raw → Raw)`, the type constructor of
  the assembly inside and outside the built-in ones, and over the types of data themselves
  (`Ty.types`), has its meaning by `rfl`;
* a code of the three fragments in one formula, the handle of a code next to a claim and a fact
  under the conjunction, reads at every knowledge as its meaning (`read_handleAndClaim`).

| Statement | Here |
|---|---|
| the fragment of the conjunction, its algebra | `conjunction`, `conjunctionAlgebra` |
| the conjunction installed at a level | `Conjunction` |
| the code of a conjunction and its meaning | `Encoded.and`, `Encoded.and_pred` |
| its reading at every knowledge: the conjunction of the readings | `Encoded.read_and` |
| the type constructor `Option` of the binder codes | `optionOps`, `option` |
| the signature of three slots, its algebras, its level | `sig`, `algebras`, `level` |
| the client at this assembly | `safety` |
| the three fragments in one formula, read at every knowledge | `read_handleAndClaim` | -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open Ordinals

universe u v l x

/-! ## The conjunction, a fragment of a third party -/

namespace Formula.Link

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

end Formula.Link

namespace Formula.Encoded
open Formula.Link

variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I} {L : Level Mask Expr Val S B GF r} [Conjunction L]

open Formula.Notation

/-- **The conjunction** of two codes: the node of the conjunction over them. -/
def and (p q : Encoded L) : Encoded L :=
  node conjunctionAlgebra ⟨⟩ fun | .left => p | .right => q

/-- The meaning of a conjunction. -/
@[simp] theorem and_pred (p q : Encoded L) (G : Know) :
    (p.and q).pred G = iprop(p.pred G ∧ q.pred G) :=
  rfl

/-- **The reading of a conjunction** at every knowledge is the conjunction of the readings of
its children (`Encoded.read`). -/
theorem read_and (p q : Encoded L) (G : Know) :
    L.eval G (p.and q).form = iprop(L.eval G p.form ∧ L.eval G q.form) := by
  rw [(p.and q).read G, p.read G, q.read G]
  rfl

end Formula.Encoded

/-! ## The second assembly -/

namespace Formula.Link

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
abbrev Base : Type := HeapBase Unit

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

/-! ## The client at the world of the examples and at this assembly -/

section Client
open Language.Notation PrimStep
open Iris.HeapLang (State)
open HeapLangNotation
open Foundations.Callback (exchange demo)

/-- The cell of tasks at the world of the examples: `l` holds a value with the persistent claim
of a task about it. -/
abbrev taskCell (l : Loc) : Encoded World.level :=
  World.makeCell l Unit fun f _ => World.task f hl_val(#())

/-- `exchange l` is a known task at the world of the examples, from the handle of its cell. -/
theorem exchange_known (l : Loc) :
    (taskCell l).handle NSet.univ ⊢ World.known (World.task (exchange l) hl_val(#())) :=
  Client.exchange_known World.level World.full rfl l

/-- The client at the world of the examples is safe from the empty heap. -/
theorem exchange_safe (es : List Exp) (σ : State)
    (hsteps : ([demo], (default : State)) -·->ₜₚ* (es, σ)) : ∀ e ∈ es, NotStuck (e, σ) :=
  Client.exchange_safe World.level World.full rfl es σ hsteps

/-- The client at this assembly is safe from the empty heap. -/
theorem safety : Client.Safe :=
  Client.exchange_safe level (MaskAt.full 0) rfl

end Client

/-! ## The codes of the assembly -/

/-- The meaning of an existential quantifier over `List (Option Raw)`: the type constructor of the
assembly inside a built-in one, around the carrier. -/
example (p : List (Option Raw) → Encoded level) (G : Know) :
    (Encoded.exists (L := level) (Ty.list (option .lower)) p).pred G =
      iprop(∃ xs : List (Option Raw), (p xs).pred G) :=
  rfl

/-- The meaning of a universal quantifier over `Option (Raw → Raw)`: the type constructor of the
assembly outside a built-in one. -/
example (p : Option (Raw → Raw) → Encoded level) (G : Know) :
    (Encoded.forall (L := level) (option (.arr .lower .lower)) p).pred G =
      iprop(∀ f : Option (Raw → Raw), (p f).pred G) :=
  rfl

/-- The meaning of an existential quantifier over the types of data themselves. -/
example (p : Type → Encoded level) (G : Know) :
    (Encoded.exists (L := level) Ty.types p).pred G = iprop(∃ V : Type, (p V).pred G) :=
  rfl

/-- **A code of the three fragments**: the handle of the code `p` in the namespace `N` (the
handles), and the claim `c` next to the fact `φ` (the connectives), under the conjunction. -/
def handleAndClaim (p : Encoded level) (N : Name → Prop) (c : Claim Mask Exp Val sig Raw)
    (φ : Prop) : Encoded level :=
  (p.inv N).and ((Encoded.call c).sep (Encoded.fact φ))

/-- **The code of the three fragments reads as its meaning** at every knowledge `G`: the handle,
and the claim of `G` next to the fact. -/
theorem read_handleAndClaim (p : Encoded level) (N : Name → Prop)
    (c : Claim Mask Exp Val sig Raw) (φ : Prop) (G : Know) :
    level.eval G (handleAndClaim p N c φ).form = iprop(p.handle N ∧ (G c ∗ ⌜φ⌝)) :=
  (handleAndClaim p N c φ).read G

end Formula.Link
end NoStepIndex

end
