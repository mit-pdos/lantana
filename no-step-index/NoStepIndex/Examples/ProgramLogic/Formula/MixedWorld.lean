import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.Model.Formula.Update

/-! # The HeapLang world with the calls and the stored updates

The template of an assembly of two libraries of claims that do not know each other: the calls of
`ProgramLogic/Formula/Calls.lean` and the stored updates of `Model/Formula/Update.lean`, at two
claim slots, over the node signature, the base and the masks of
`Examples/ProgramLogic/Formula/World.lean`. One mask map reads the mask codes of both libraries,
and one theory against the empty ambient call specification gives one knowledge to the keys of
both; the installations are found by instance search, and rank inference sees through the decoder
at what is known. A user writes 27 lines of code. 19 are the claims: the slot type (3), the table
of fragments and the claim signature (4), the slots `⟨slot, rfl⟩` (2), the table of judgments and
the theory (4), the installations `⟨⟨rfl⟩⟩` (2) and the support instance by cases on the slot (4).
7 are the level, which depends on the claim signature: the ghost state, the algebras of the nodes,
the level and the installations of the nodes. 1 is the mask map. The rest are abbreviations and
tests. See `docs/two-foundations.md` §5. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val)
open Ordinals
open Formula.World (Base Mask El sig)

namespace Formula.MixedWorld

/-- The claim slots. -/
inductive Slot where
  /-- The calls. -/
  | calls
  /-- The stored updates. -/
  | updates

/-- The fragment at each claim slot. -/
def parts : Slot → Fragment.{1}
  | .calls => calls Mask Exp Val
  | .updates => updates Mask

/-- The claim signature: the calls and the stored updates. -/
abbrev asks : Signature.{1} := ⟨Slot, parts⟩

instance : FragmentIn (calls Mask Exp Val) asks := ⟨.calls, rfl⟩

instance : FragmentIn (updates Mask) asks := ⟨.updates, rfl⟩

/-- The labels of every rank: the formulas. -/
abbrev U : Type 1 → Type 1 := Form sig asks

/-- The ghost state: invariants whose labels are formulas. -/
abbrev GF : Type 1 → Type 1 := Over U RegF

/-- The propositions. -/
abbrev Logic : Type 1 := IProp Ordinal.{0} Base GF

/-- The carrier of the rank `0`. -/
abbrev Raw : Type 1 := Carrier Base GF (0 : Ordinal.{0})

/-- The keys: the claims of both libraries. -/
abbrev Key : Type 1 := Claim sig asks Raw

/-- The call claims. -/
abbrev C : Type 1 := Args (calls Mask Exp Val) Raw (U Raw)

/-- The knowledges. -/
abbrev Know : Type 1 := Key → Logic

/-- The algebras of the rank `0`: the handles and the connectives. -/
def algebras : (i : Bool) → Algebra sig asks Base GF (0 : Ordinal.{0}) (sig.part i)
  | false => handlesAlgebra
  | true => connectivesAlgebra El

/-- The level: the ground level of the rank `0`, made from the algebras. -/
abbrev level : Level sig asks Base GF (0 : Ordinal.{0}) := Level.ground algebras

instance : Handles level := ⟨⟨rfl⟩⟩

instance : Connectives level El := ⟨⟨rfl⟩⟩

/-- The mask map of both libraries: the masks are the sets of names they are. -/
abbrev masks : MaskMap (0 : Ordinal.{0}) Mask := MaskMap.ground 0

/-- The judgment at each claim slot: the calls against the empty ambient call specification, and
the stored updates, with the same mask map. -/
def rules : (i : Slot) → Validity level (asks.part i)
  | .calls => callsValidity level masks ∅
  | .updates => updatesValidity level masks

/-- The theory of the two libraries. -/
def theory : Theory level := ⟨rules⟩

instance : Calls (Expr := Exp) (Val := Val) theory masks ∅ := ⟨⟨rfl⟩⟩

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
abbrev wp (E : Mask) (e : Exp) (Q : Val → Logic) : Logic := theory.wp masks ∅ E e Q

/-- The dispatch law at a call claim, by `rfl`: the judgment of the calls. -/
example (G : Know) (a : C) :
    theory.valid G (Claim.inject a) =
      (callsClaims level masks G).valid domain ∅ (fun z => G (Claim.inject z)) a :=
  rfl

/-- The dispatch law at a stored update, by `rfl`: the judgment of the stored updates. -/
example (G : Know) (E₁ E₂ : Mask) (p : U Raw) :
    theory.valid G (Claim.storedUpdate E₁ E₂ p) =
      fupd domain (level.dec G) E₁.val E₂.val (level.eval G p) :=
  rfl

/-- Rank inference at what is known: a masked update of the level over a proposition of rank `0`
has rank `Rank.succ 0`, through the decoder at what is known (`Theory.interp_known_stratified`). -/
example (R : Logic) [HasRank R 0] :
    HasRank (fupd domain (level.dec known) domain domain R) (Rank.succ 0) :=
  inferInstance

/-- The same for the weakest precondition at what is known. -/
example (e : Exp) (Φ : Val → Logic) [∀ v, HasRank (Φ v) 0] :
    HasRank (pwp domain (level.dec known) ∅ ⊥ domain e Φ) (Rank.succ 0) :=
  inferInstance

end Formula.MixedWorld
end NoStepIndex

end
