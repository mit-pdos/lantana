import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.HeapLang.Adequacy
import NoStepIndex.Model.Heap.HeapTower
import NoStepIndex.Model.InvTower.Invariants

/-! # A library with a private invariant

A third party's program, proved in a world of its own: any ranks `I` (`[Rank I]`), the base of
the heap, the invariants of a signature `T` that it does not choose, the names below the successor
of the least rank `Rank.zero`, and any decoder `D` of the names. It imports neither the formula
language nor its clients. The ranks, the signature and the carriers are in one universe `Type u`,
the heap in `Type`: at the HeapLang world of the formula language
(`Examples/ProgramLogic/Formula/World.lean`) the ranks are the ordinals, in `Type 1`, and the
signature is the formulas, `Type 1 → Type 1`.

The cell `x` holds `#42`, and the library keeps it in a private invariant of the least rank, a
native one (`invP`, `Model/InvTower/Invariants.lean`): `cellInv T x`. The reader
`reader x` is the function `λ _, !x`. From the invariant, its call `readCall x` returns `#42`, by
the plain weakest precondition over those names, at the decoder `D`, against the empty interface
(`read`): open the invariant, load, close. The invariant is allocated from the cell
(`cellInv_alloc`).

The two theorems are stated at every decoder `D`. A client may use them in two ways
(`Examples/ProgramLogic/Formula/ImportReader.lean`, `docs/two-foundations.md` §5, "The level
above"): at every global knowledge of its own level, as the plain weakest precondition at each
(`ImportReader.known_of_cellInv`, by `Claims.known_of_plain`); or once, at the decoder of what is
known at its level, as a closed result of a lower world imported by the level above
(`Level.Above.import_plain`).

| Statement | Here |
|---|---|
| the world of the library: base, propositions, domain | `Base`, `Logic`, `Meaning`, `domain` |
| the reader, its call, the answer | `reader`, `readCall`, `Answer` |
| the private invariant | `body`, `cellInv` |
| allocate the invariant | `cellInv_alloc` |
| **the call of the reader returns `#42`, at every decoder** | `read` | -/

noncomputable section

namespace NoStepIndex
namespace Formula.PrivateReader
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

universe u

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapBase Unit

/-- The propositions at the ranks `I`, over the signature `T`. -/
abbrev Logic (I : Type u) [Rank I] (T : Type u → Type u) : Type u := IProp I Base (Over T RegF)

/-- An interpretation of the names of the signature `T`, at the ranks `I`. -/
abbrev Meaning (I : Type u) [Rank I] (T : Type u → Type u) : Type u :=
  (r : I) → T (Carrier Base (Over T RegF) r) → Logic I T

/-- The domain of the library: the names below the successor of the least rank. -/
abbrev domain (I : Type u) [Rank I] : NSet (IName I) := below (Rank.succ Rank.zero)

/-- The reader of the cell `x`: `λ _, !x`. -/
def reader (x : Loc) : Val := hl_val(λ _, !#x)

/-- The call of the reader. -/
abbrev readCall (x : Loc) : Exp := hl(v(&(reader x)) #())

/-- The answer: the value is `#42`. -/
def Answer (v : Val) : Prop := v = hl_val(#42)

section
variable {I : Type u} [Rank I]

/-- The body of the private invariant: the cell `x` holds `#42`. -/
abbrev body (T : Type u → Type u) (x : Loc) : Logic I T := iprop(x ↦ hl_val(#42))

/-- **The private invariant**: a native invariant of the least rank, of the body. -/
abbrev cellInv (T : Type u → Type u) (x : Loc) : Logic I T :=
  invP NSet.univ (body T x) (r := Rank.zero)

/-- The names of the private invariant are in the domain. -/
theorem sub : NSet.Subset (nspace Rank.zero NSet.univ) (domain I) :=
  nspace_subset_below (Rank.lt_succ Rank.zero)

variable {T : Type u → Type u} (D : Meaning I T) (x : Loc)

/-- **Allocate the private invariant**, at every decoder, from the cell. -/
theorem cellInv_alloc :
    body T x ⊢ fupd (domain I) (dec D) (domain I) (domain I) (cellInv T x) :=
  invP_alloc (P := body T x) (D := D) NSet.infinite_univ sub

/-- **The call of the reader returns `#42`**, at every decoder: open the private invariant, load,
close. -/
theorem read :
    cellInv T x ⊢
      pwp (domain I) (dec D) ∅ ⊥ (domain I) (readCall x) (fun v => iprop(⌜Answer v⌝)) := by
  unfold readCall
  iintro #H
  hl_rec
  imod invP_acc (D := D) (P := body T x) sub sub $$ H with ⟨Hx, Hclose⟩
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ [Hx]
  · iexact Hx
  imodintro
  ipureintro
  rfl

end

end Formula.PrivateReader
end NoStepIndex

end
