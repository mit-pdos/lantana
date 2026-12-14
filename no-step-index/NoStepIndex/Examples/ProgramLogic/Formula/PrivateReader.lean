import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.Model.Heap.HeapTower
import NoStepIndex.Model.InvTower.Invariants

/-! # A library with a private invariant

A third party's program, proved in a world of its own: the ranks `Nat`, the base of the heap, the
invariants of a signature `T` that it does not choose, the cut at the rank `1`, and any decoder
`D` of the names. It imports neither the formula language nor its clients.

The cell `x` holds `#42`, and the library keeps it in a private invariant of the rank `0`, a
native one (`invP`, `NoStepIndex/Model/InvTower/Invariants.lean`): `cellInv T x`. The reader
`reader x` is the function `λ _, !x`. From the invariant, its call `readCall x` returns `#42`, by
the plain weakest precondition over the cut at `1`, at the decoder `D`, against the empty
interface (`read`): open the invariant, load, close. The invariant is allocated from the cell
(`cellInv_alloc`).

The two theorems are stated at every decoder `D`. A client may use them in two ways
(`NoStepIndex/Examples/ProgramLogic/Formula/ImportReader.lean`): at every global knowledge of its
own level, as the plain weakest precondition at each (`ImportReader.known_of_cellInv`, by
`Claims.known_of_plain`); or once, at the decoder of what is known at its level, as a closed
result of a lower world imported by the level above (`Level.Above.import_plain`).

| Statement | Here |
|---|---|
| the world of the library: base, propositions, domain | `Base`, `Logic`, `Meaning`, `domain` |
| the reader, its call, the answer | `reader`, `readCall`, `answer` |
| the private invariant | `body`, `cellInv` |
| allocate the invariant | `cellInv_alloc` |
| **the call of the reader returns `#42`, at every decoder** | `read` | -/

noncomputable section

namespace NoStepIndex
namespace PrivateReader
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapCam Loc (Option Val) × Unit

/-- The propositions over the signature `T`. -/
abbrev Logic (T : Type → Type) : Type := IProp Nat Base (Over T RegF)

/-- An interpretation of the names of the signature `T`. -/
abbrev Meaning (T : Type → Type) : Type :=
  (r : Nat) → T (Carrier Base (Over T RegF) r) → Logic T

/-- The domain of the library: the names below the rank `1`. -/
abbrev domain : NSet (IName Nat) := cut 1

/-- The reader of the cell `x`: `λ _, !x`. -/
def reader (x : Loc) : Val := hl_val(λ _, !#x)

/-- The call of the reader. -/
abbrev readCall (x : Loc) : Exp := hl(v(&(reader x)) #())

/-- The answer: the value is `#42`. -/
def answer (v : Val) : Prop := v = hl_val(#42)

/-- The body of the private invariant: the cell `x` holds `#42`. -/
abbrev body (T : Type → Type) (x : Loc) : Logic T := iprop(x ↦ hl_val(#42))

/-- **The private invariant**: a native invariant of the rank `0` of the body. -/
abbrev cellInv (T : Type → Type) (x : Loc) : Logic T := invP NSet.univ (body T x) (r := 0)

/-- The names of the private invariant are in the domain. -/
theorem sub : NSet.Subset (nspace 0 NSet.univ) domain := nspace_subset_cut (Rank.lt_succ 0)

variable {T : Type → Type} (D : Meaning T) (x : Loc)

/-- **Allocate the private invariant**, at every decoder, from the cell. -/
theorem cellInv_alloc : body T x ⊢ fupd domain (dec D) domain domain (cellInv T x) :=
  invP_alloc (P := body T x) (D := D) NSet.infinite_univ sub

/-- **The call of the reader returns `#42`**, at every decoder: open the private invariant, load,
close. -/
theorem read :
    cellInv T x ⊢ pwp domain (dec D) ∅ ⊥ domain (readCall x) (fun v => iprop(⌜answer v⌝)) := by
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

end PrivateReader
end NoStepIndex

end
