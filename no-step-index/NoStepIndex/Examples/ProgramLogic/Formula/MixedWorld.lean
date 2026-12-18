module

public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.Lib.Update

/-! # The HeapLang world with the calls and the stored updates

The template of a world with two libraries of claims that do not know each other: the calls of
`ProgramLogic/Formula/Calls.lean` and the stored updates of `Lib/Update.lean`, at two
slots of the asks, over the node signature and the base of
`Examples/ProgramLogic/Formula/World.lean`. The claims of both libraries take masks that are sets
of names, and one theory against the empty ambient call specification gives one knowledge to the
claims of both; the installations are found by instance search, and rank inference sees through
the decoder at what is known. A user writes 26 lines of code. 19 are the claims: the slot type
(3), the table of fragments and the ask signature (4), the slots `⟨slot, rfl⟩` (2), the table of
validities and the theory (4), the installations `⟨⟨rfl⟩⟩` (2) and the instance that the theory
preserves fitting, by cases on the slot (4). 7 are the level, which depends on the ask signature:
the ghost state, the algebras of the nodes, the level and the installations of the nodes. Nothing
is written about masks. The rest are abbreviations and tests. See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val)
open Ordinals
open Formula.World (Base El nodes)

namespace Formula.MixedWorld

/-- The slots of the asks. -/
inductive AskSlot where
  /-- The calls. -/
  | calls
  /-- The stored updates. -/
  | updates

/-- The fragment at each slot of the asks. -/
def askParts : AskSlot → Fragment.{1}
  | .calls => calls Exp Val
  | .updates => updates

/-- The ask signature: the calls and the stored updates. -/
abbrev asks : Signature.{1} := ⟨AskSlot, askParts⟩

instance : FragmentIn (calls Exp Val) asks := ⟨.calls, rfl⟩

instance : FragmentIn updates asks := ⟨.updates, rfl⟩

/-- The labels of every rank: the formulas. -/
abbrev U : Type 1 → Type 1 := Form nodes asks

/-- The ghost state: invariants whose labels are formulas. -/
abbrev GF : Type 1 → Type 1 := Over U RegF

/-- The propositions of the world. -/
abbrev WProp : Type 1 := IProp Ordinal.{0} Base GF

/-- The carrier of the rank `0`. -/
abbrev Raw : Type 1 := Carrier Base GF (0 : Ordinal.{0})

/-- The claims of the world: the claims of both libraries. -/
abbrev Claim : Type 1 := Formula.Claim nodes asks Raw

/-- The local call claims. -/
abbrev CallClaim : Type 1 := Args (calls Exp Val) Raw (U Raw)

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

/-- The validity at each slot of the asks: the calls against the empty ambient call
specification, and the stored updates. -/
def validity : (i : AskSlot) → Validity level (asks.part i)
  | .calls => callsValidity level ∅
  | .updates => updatesValidity level

/-- The theory of the two libraries. -/
def theory : Theory level := ⟨validity⟩

instance : Calls (Expr := Exp) theory ∅ := ⟨⟨rfl⟩⟩

instance : Updates theory := ⟨⟨rfl⟩⟩

instance : theory.PreservesFits where
  validity_preservesFits
    | .calls => callsValidity_preservesFits level ∅ _
    | .updates => updatesValidity_preservesFits level _

/-- The domain of the level: the cells of rank below `1`, under the bound `.rank 1`. -/
abbrev domain : NSet (IName Ordinal.{0}) := level.domain

/-- What is known in the theory. -/
abbrev known : Know := theory.known

/-- The weakest precondition at what is known, against the empty ambient call specification. -/
abbrev wp (E : NSet Name) (e : Exp) (Φ : Val → WProp) : WProp := theory.wp E e Φ

/-- The dispatch law at a call claim, by `rfl`: the validity of the calls. -/
example (G : Know) (a : CallClaim) :
    theory.valid G a =
      (callsClaims level G).valid domain ∅ (fun b => G b) a :=
  rfl

/-- The dispatch law at a stored update, by `rfl`: the validity of the stored updates. -/
example (G : Know) (E₁ E₂ : NSet Name) (x : U Raw) :
    theory.valid G (Claim.inject (storedUpdateClaim E₁ E₂ x)) =
      fupd domain (level.dec G) E₁ E₂ (level.eval G x) :=
  rfl

/-- Rank inference at what is known: a masked update of the level over a proposition of rank `0`
has rank `Rank.succ 0` at every pair of masks, through the decoder at what is known
(`Theory.interp_known_stratified`). -/
example (R : WProp) [HasRank R 0] (E₁ E₂ : NSet Name) :
    HasRank (fupd domain (level.dec known) E₁ E₂ R) (Rank.succ 0) :=
  inferInstance

/-- The same for the weakest precondition at what is known, at every mask. -/
example (E : NSet Name) (e : Exp) (Φ : Val → WProp) [∀ v, HasRank (Φ v) 0] :
    HasRank (pwp domain (level.dec known) ∅ ⊥ E e Φ) (Rank.succ 0) :=
  inferInstance

end Formula.MixedWorld
end NoStepIndex

end
