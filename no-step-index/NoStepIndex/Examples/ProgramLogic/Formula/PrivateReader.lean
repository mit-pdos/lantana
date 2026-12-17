module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.Heap.HeapTower
public import NoStepIndex.Model.InvTower.Invariants

/-! # A library with a private invariant

A third party's program, proved in a world of its own: any ranks, the heap, the invariants of a
family of labels `U` that it does not choose, with a native label for every carrier predicate, the
names below the successor of the least rank, and any interpretation of the labels that reads the
native labels as their lift; it imports neither the formula language nor its clients. The cell `l`
holds `#42` under a native invariant of the least rank, and the call of the reader `λ _, !l`
returns `#42` at every such interpretation (`read`). A client uses the result at every generated
knowledge or once, imported by the level above (`Examples/ProgramLogic/Formula/ImportReader.lean`,
`docs/two-foundations.md` §5, "The level above"). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.PrivateReader
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

universe u

/-- The algebra of the base of these worlds; the type of every carrier mentions it. -/
scoped instance (priority := high) baseAlg : UCMRA (HeapBase Unit) := inferInstance

/-- The algebra of the ghost state of these worlds; the type of every carrier mentions it. -/
scoped instance (priority := high) ghostAlg (U : Type u → Type u) (X : Type u) :
    UCMRA (Over U RegF X) := inferInstance

/-- The propositions at the ranks `I`, over the labels `U`. -/
abbrev WProp (I : Type u) [Rank I] (U : Type u → Type u) : Type u :=
  IProp I (HeapBase Unit) (Over U RegF)

/-- An interpretation of the labels `U`, at the ranks `I`. -/
abbrev Interp (I : Type u) [Rank I] (U : Type u → Type u) : Type u :=
  (r : I) → LabelAt (HeapBase Unit) (Over U RegF) U r → WProp I U

/-- The domain of the library: the names below the successor of the least rank. -/
abbrev domain (I : Type u) [Rank I] : NSet (IName I) := below (Rank.succ Rank.zero)

/-- The reader of the cell `l`: `λ _, !l`. -/
def reader (l : Loc) : Val := hl_val(λ _, !#l)

/-- The call of the reader. -/
abbrev readCall (l : Loc) : Exp := hl(v(&(reader l)) #())

/-- The answer: the value is `#42`. -/
def Answer (v : Val) : Prop := v = hl_val(#42)

section
variable {I : Type u} [Rank I]

/-- The body of the private invariant: the cell `l` holds `#42`. -/
abbrev body (U : Type u → Type u) (l : Loc) : WProp I U := iprop(l ↦ hl_val(#42))

/-- The private invariant: a native invariant of the least rank. -/
abbrev cellInv (U : Type u → Type u) [NativeLabel U] (l : Loc) : WProp I U :=
  invP NSet.univ (body U l) (r := Rank.zero)

theorem sub : NSet.Subset (nspace Rank.zero NSet.univ) (domain I) :=
  nspace_subset_below (Rank.lt_succ Rank.zero)

variable {U : Type u → Type u} [NativeLabel U] (D : Interp I U) [ReadsNative D] (l : Loc)

theorem cellInv_alloc :
    body U l ⊢ fupd (domain I) (dec D) (domain I) (domain I) (cellInv U l) :=
  invP_alloc (P := body U l) NSet.infinite_univ sub

/-- The call of the reader returns `#42`, at every interpretation that reads the native labels. -/
theorem read :
    cellInv U l ⊢
      pwp (domain I) (dec D) ∅ ⊥ (domain I) (readCall l) (fun v => iprop(⌜Answer v⌝)) := by
  unfold readCall
  iintro #H
  hl_rec
  imod invP_acc (P := body U l) sub sub $$ H with ⟨Hx, Hclose⟩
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
