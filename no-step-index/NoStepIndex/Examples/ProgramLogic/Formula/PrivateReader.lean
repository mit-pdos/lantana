module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.Heap.HeapTower
public import NoStepIndex.Model.InvTower.Invariants

/-! # A library with a private invariant

A third party's program, proved in a world of its own: any ranks, the heap, the invariants of a
family of labels `T` that it does not choose, with a native label for every raw predicate, the
names below the successor of the least rank, and any interpretation of the labels that reads the
native labels as their lift; it imports neither the formula language nor its clients. The cell `x`
holds `#42` under a native invariant of the least rank, and the call of the reader `λ _, !x`
returns `#42` at every such interpretation (`read`). A client uses the result at every global
knowledge or once, imported by the level above (`Examples/ProgramLogic/Formula/ImportReader.lean`,
`docs/two-foundations.md` §5, "The level above"). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Formula.PrivateReader
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

universe u

/-- The propositions at the ranks `I`, over the labels `T`. -/
abbrev Logic (I : Type u) [Rank I] (T : Type u → Type u) : Type u :=
  IProp I (HeapBase Unit) (Over T RegF)

/-- An interpretation of the labels `T`, at the ranks `I`. -/
abbrev Meaning (I : Type u) [Rank I] (T : Type u → Type u) : Type u :=
  (r : I) → LabelAt (HeapBase Unit) (Over T RegF) T r → Logic I T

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

/-- The private invariant: a native invariant of the least rank. -/
abbrev cellInv (T : Type u → Type u) [NativeLabel T] (x : Loc) : Logic I T :=
  invP NSet.univ (body T x) (r := Rank.zero)

theorem sub : NSet.Subset (nspace Rank.zero NSet.univ) (domain I) :=
  nspace_subset_below (Rank.lt_succ Rank.zero)

variable {T : Type u → Type u} [NativeLabel T] (D : Meaning I T) [ReadsNative D] (x : Loc)

theorem cellInv_alloc :
    body T x ⊢ fupd (domain I) (dec D) (domain I) (domain I) (cellInv T x) :=
  invP_alloc (P := body T x) (D := D) NSet.infinite_univ sub

/-- The call of the reader returns `#42`, at every interpretation that reads the native labels. -/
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

end
