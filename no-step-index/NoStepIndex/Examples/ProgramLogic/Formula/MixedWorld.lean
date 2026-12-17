module

public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.Model.Formula.Update

/-! # The HeapLang world with the calls and the stored updates

The template of a world with two libraries of claims that do not know each other: the calls of
`ProgramLogic/Formula/Calls.lean` and the stored updates of `Model/Formula/Update.lean`, at two
slots of the asks, over the node signature, the base and the masks of
`Examples/ProgramLogic/Formula/World.lean`. One mask map reads the mask codes of both libraries,
and one theory against the empty ambient call specification gives one knowledge to the claims of
both; the installations are found by instance search, and rank inference sees through the decoder
at what is known. A user writes 29 lines of code. 19 are the claims: the slot type (3), the table
of fragments and the ask signature (4), the slots `⟨slot, rfl⟩` (2), the table of validities and
the theory (4), the installations `⟨⟨rfl⟩⟩` (2) and the instance that the theory preserves
fitting, by cases on the slot (4). 7 are the level, which depends on the ask signature: the ghost
state, the algebras of the nodes, the level and the installations of the nodes. 2 are the
algebras of the base and of the ghost state, as instances of the world. 1 is the mask map. The
rest are abbreviations and tests. See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val)
open Ordinals
open Formula.World (Base Mask El nodes)

namespace Formula.MixedWorld

/-- The slots of the asks. -/
inductive AskSlot where
  /-- The calls. -/
  | calls
  /-- The stored updates. -/
  | updates

/-- The fragment at each slot of the asks. -/
def askParts : AskSlot → Fragment.{1}
  | .calls => calls Mask Exp Val
  | .updates => updates Mask

/-- The ask signature: the calls and the stored updates. -/
abbrev asks : Signature.{1} := ⟨AskSlot, askParts⟩

instance : FragmentIn (calls Mask Exp Val) asks := ⟨.calls, rfl⟩

instance : FragmentIn (updates Mask) asks := ⟨.updates, rfl⟩

/-- The labels of every rank: the formulas. -/
abbrev U : Type 1 → Type 1 := Form nodes asks

/-- The ghost state: invariants whose labels are formulas. -/
abbrev GF : Type 1 → Type 1 := Over U RegF

/-- The algebra of the base of this world; the type of every carrier mentions it. -/
scoped instance (priority := high) baseAlg : UCMRA Base := inferInstance

/-- The algebra of the ghost state of this world; the type of every carrier mentions it. -/
scoped instance (priority := high) ghostAlg (X : Type 1) : UCMRA (GF X) := inferInstance

/-- The propositions of the world. -/
abbrev WProp : Type 1 := IProp Ordinal.{0} Base GF

/-- The carrier of the rank `0`. -/
abbrev Raw : Type 1 := Carrier Base GF (0 : Ordinal.{0})

/-- The claims of the world: the claims of both libraries. -/
abbrev Claim : Type 1 := Formula.Claim nodes asks Raw

/-- The local call claims. -/
abbrev CallClaim : Type 1 := Args (calls Mask Exp Val) Raw (U Raw)

/-- The knowledges. -/
abbrev Know : Type 1 := Claim → WProp

/-- The algebras of the rank `0`: the handles and the connectives. -/
def algebras : (i : Bool) → Algebra nodes asks Base GF (0 : Ordinal.{0}) (nodes.part i)
  | false => handlesAlgebra
  | true => connectivesAlgebra El

/-- The level: the ground level of the rank `0`, made from the algebras. -/
abbrev level : Level nodes asks Base GF (0 : Ordinal.{0}) := Level.ground algebras

instance : Handles level := ⟨⟨rfl⟩⟩

instance : Connectives level El := ⟨⟨rfl⟩⟩

/-- The mask map of both libraries: the masks are the sets of names they are. -/
abbrev masks : MaskMap (0 : Ordinal.{0}) Mask := MaskMap.ground 0

/-- The validity at each slot of the asks: the calls against the empty ambient call
specification, and the stored updates, with the same mask map. -/
def validity : (i : AskSlot) → Validity level (asks.part i)
  | .calls => callsValidity level masks ∅
  | .updates => updatesValidity level masks

/-- The theory of the two libraries. -/
def theory : Theory level := ⟨validity⟩

instance : Calls (Expr := Exp) theory masks ∅ := ⟨⟨rfl⟩⟩

instance : Updates theory masks := ⟨⟨rfl⟩⟩

instance : theory.PreservesFits where
  validity_preservesFits
    | .calls => callsValidity_preservesFits level masks ∅ _
    | .updates => updatesValidity_preservesFits level masks _

/-- The domain of the level: the names below the rank `1`. -/
abbrev domain : NSet (IName Ordinal.{0}) := level.domain

/-- What is known in the theory. -/
abbrev known : Know := theory.known

/-- The weakest precondition at what is known, against the empty ambient call specification. -/
abbrev wp (E : Mask) (e : Exp) (Φ : Val → WProp) : WProp := theory.wp E e Φ

/-- The dispatch law at a call claim, by `rfl`: the validity of the calls. -/
example (G : Know) (a : CallClaim) :
    theory.valid G a =
      (callsClaims level masks G).valid domain ∅ (fun b => G b) a :=
  rfl

/-- The dispatch law at a stored update, by `rfl`: the validity of the stored updates. -/
example (G : Know) (E₁ E₂ : Mask) (x : U Raw) :
    theory.valid G (Claim.inject (storedUpdateClaim E₁ E₂ x)) =
      fupd domain (level.dec G) E₁.val E₂.val (level.eval G x) :=
  rfl

/-- Rank inference at what is known: a masked update of the level over a proposition of rank `0`
has rank `Rank.succ 0`, through the decoder at what is known (`Theory.interp_known_stratified`). -/
example (R : WProp) [HasRank R 0] :
    HasRank (fupd domain (level.dec known) domain domain R) (Rank.succ 0) :=
  inferInstance

/-- The same for the weakest precondition at what is known. -/
example (e : Exp) (Φ : Val → WProp) [∀ v, HasRank (Φ v) 0] :
    HasRank (pwp domain (level.dec known) ∅ ⊥ domain e Φ) (Rank.succ 0) :=
  inferInstance

end Formula.MixedWorld
end NoStepIndex

end
