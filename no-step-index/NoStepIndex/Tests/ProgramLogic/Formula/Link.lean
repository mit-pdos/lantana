module

public import NoStepIndex.Tests.ProgramLogic.Formula.Client
public import NoStepIndex.Tests.ProgramLogic.Formula.World

/-! # Linking the client at a second world

Linking by instantiation: the callback of `Client.lean` at the world of the tests and at a world
its author did not know (`exchange_safe`), with the conjunction, a fragment of a third party
declared into the namespace `Formula.Code` for dot notation, and a type constructor `Option`. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open Ordinals

/-! ## The conjunction, a fragment of a third party -/

namespace Tests.ProgramLogic.Formula.Link
open NoStepIndex.Formula

/-- The fragment of the conjunction: one operation, with two children. -/
abbrev conjunction : Fragment.{1} := ⟨PUnit, fun _ _ => Side⟩

section Conjunction
variable {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {r : Ordinal.{0}}

/-- The algebra of the conjunction: the conjunction of the meanings of the two children. -/
def conjunctionAlgebra : Algebra S A B GF r conjunction where
  eval _ _ vs := iprop(vs .left ∧ vs .right)
  fits _ _ _ h := (h .left).and (h .right)

/-- The conjunction is installed at the level `L`. -/
abbrev Conjunction (L : Level S A B GF r) [FragmentIn conjunction S] : Prop :=
  AlgebraIn L conjunctionAlgebra

end Conjunction

end Tests.ProgramLogic.Formula.Link

namespace Formula.Code
open Tests.ProgramLogic.Formula.Link

variable {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {r : Ordinal.{0}} {L : Level S A B GF r}
  [FragmentIn conjunction S] [Conjunction L]

/-- The conjunction of two codes: the node of the conjunction over them. -/
abbrev and (p q : Code L) : Code L :=
  node conjunctionAlgebra ⟨⟩ fun | .left => p | .right => q

theorem read_and (p q : Code L) (G : L.Know) :
    L.eval G (p.and q).form = iprop(L.eval G p.form ∧ L.eval G q.form) := by
  rw [(p.and q).read G, p.read G, q.read G]
  rfl

end Formula.Code

/-! ## The second world -/

namespace Tests.ProgramLogic.Formula.Link
open NoStepIndex.Formula

/-- The type constructors of the world: one unary constructor, `Option`, on any code. -/
def optionOps : TyOps.{0} where
  Op := PUnit
  Pos _ := PUnit
  act _ args _ := Option (args ⟨⟩)

/-- `Option` of a type code. -/
abbrev option (a : Ty optionOps) : Ty optionOps := .app ⟨⟩ fun _ => a

/-- The elements of the type codes, with the type constructor `Option`. -/
abbrev El : Type 1 → Ty optionOps → Type 1 := Ty.El

/-- The slots of the node signature. -/
inductive NodeSlot : Type where
  /-- The connectives. -/
  | connectives
  /-- The handles of invariants. -/
  | handles
  /-- The conjunction. -/
  | conjunction

/-- The node fragments: the connectives over `Ty optionOps`, the handles, and the conjunction. -/
def nodeParts : NodeSlot → Fragment.{1}
  | .connectives => connectives El
  | .handles => handles
  | .conjunction => conjunction

/-- The node signature of the world. -/
abbrev nodes : Signature.{1} := ⟨NodeSlot, nodeParts⟩

/-- The ask signature of the world: the calls alone. -/
abbrev asks : Signature.{1} := callsOnly Exp Val

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapBase Unit

/-- The ghost state: invariants whose labels are the formulas of the signature. -/
abbrev GF : Type 1 → Type 1 := Over (Form nodes asks) RegF

/-- The carrier of the rank `0`. -/
abbrev Raw : Type 1 := Carrier Base GF (0 : Ordinal.{0})

/-- The local call claims. -/
abbrev CallClaim : Type 1 := Args (calls Exp Val) Raw (Form nodes asks Raw)

/-- The knowledges. -/
abbrev Know : Type 1 := Claim nodes asks Raw → iProp Base GF

instance : FragmentIn (connectives El) nodes := ⟨.connectives, rfl⟩

instance : FragmentIn handles nodes := ⟨.handles, rfl⟩

instance : FragmentIn conjunction nodes := ⟨.conjunction, rfl⟩

/-- The algebras of the rank `0`: the connectives, the handles and the conjunction. -/
def algebras : (i : NodeSlot) → Algebra nodes asks Base GF (0 : Ordinal.{0}) (nodes.part i)
  | .connectives => connectivesAlgebra El
  | .handles => handlesAlgebra
  | .conjunction => conjunctionAlgebra

/-- The level: the ground level of the rank `0`, made from the algebras. -/
abbrev level : Level nodes asks Base GF (0 : Ordinal.{0}) := Level.ground algebras

instance : Connectives level El := ⟨⟨rfl⟩⟩

instance : Handles level := ⟨rfl⟩

instance : Conjunction level := ⟨rfl⟩

/-- The theory: the calls alone, against the empty ambient call specification. -/
abbrev theory : Theory level := callsTheory level ∅

/-! ## The client at the world of the tests and at this world -/

section Client
open HeapLangNotation
open Knowledge.Callback (exchange demo)

/-- The cell of tasks at the world of the tests. -/
abbrev taskCell (l : Loc) : Code World.level :=
  World.makeCell l Unit fun f _ => World.task f hl_val(#())

theorem exchange_known (l : Loc) :
    (taskCell l).handle ⊤ ⊢
      World.known (World.task (exchange l) hl_val(#())) :=
  Client.exchange_known World.level World.theory l

/-- The client at the world of the tests is safe from every state. -/
example (σ : State) : Adequate demo σ fun _ => True :=
  Client.exchange_safe World.level World.theory σ

/-- The client at this world is safe from every state. -/
theorem exchange_safe (σ : State) : Adequate demo σ fun _ => True :=
  Client.exchange_safe level theory σ

end Client

/-! ## The codes of the world -/

/-- The type constructor of the world inside a built-in one, around the carrier. -/
example (p : List (Option Raw) → Code level) (G : Know) :
    (Code.exists (L := level) (Ty.list (option .carrier)) p).pred G =
      iprop(∃ xs : List (Option Raw), (p xs).pred G) :=
  rfl

/-- The type constructor of the world outside a built-in one. -/
example (p : Option (Raw → Raw) → Code level) (G : Know) :
    (Code.forall (L := level) (option (.arr .carrier .carrier)) p).pred G =
      iprop(∀ f : Option (Raw → Raw), (p f).pred G) :=
  rfl

/-- The meaning of an existential quantifier over the types of data themselves. -/
example (p : Type → Code level) (G : Know) :
    (Code.exists (L := level) Ty.types p).pred G = iprop(∃ V : Type, (p V).pred G) :=
  rfl

/-- A code of the three fragments and the ask, under the conjunction. -/
def handleAndClaim (p : Code level) (N : NSet Name) (a : CallClaim) (φ : Prop) : Code level :=
  (p.inv N).and ((Code.call a).sep (Code.pure φ))

theorem read_handleAndClaim (p : Code level) (N : NSet Name) (a : CallClaim) (φ : Prop)
    (G : Know) :
    level.eval G (handleAndClaim p N a φ).form = iprop(p.handle N ∧ (G a ∗ ⌜φ⌝)) :=
  (handleAndClaim p N a φ).read G

end Tests.ProgramLogic.Formula.Link
end NoStepIndex

end
