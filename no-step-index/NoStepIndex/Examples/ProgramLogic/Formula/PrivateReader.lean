module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Lib.Heap.HeapTower
public import NoStepIndex.Model.InvTower.Invariants

/-! # A library with a private invariant

A third party's program, proved in a world of its own: any ranks, the heap, the invariants of a
family of labels `U` that it does not choose, with a native label for every carrier predicate,
and any interpretation of the labels that reads the native labels as their lift; it imports
neither the formula language nor its clients. The cell `l` holds `#42` under a native invariant
of the least rank, and the call of the reader `λ _, !l` returns `#42` at the full mask, at every
such interpretation and under every bound that contains the least rank (`read`): the library
names the rank of its invariant and nothing else about ranks or masks. A client uses the result
at every generated knowledge or once, imported by the level above
(`Examples/ProgramLogic/Formula/ImportReader.lean`, `docs/two-foundations.md` §5, "The level
above"). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.PrivateReader
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

universe u

/-- The propositions at the ranks `I`, over the labels `U`. -/
abbrev WProp (I : Type u) [Rank I] (U : Type u → Type u) : Type u :=
  IProp I (HeapBase Unit) (Over U RegF)

/-- An interpretation of the labels `U`, at the ranks `I`. -/
abbrev Interp (I : Type u) [Rank I] (U : Type u → Type u) : Type u :=
  (r : I) → LabelAt (HeapBase Unit) (Over U RegF) U r → WProp I U

/-- The reader of the cell `l`: `λ _, !l`. -/
def reader (l : Loc) : Val := hl_val(λ _, !#l)

/-- The call of the reader. -/
abbrev readCall (l : Loc) : Exp := hl(v(&(reader l)) #())

/-- The answer: the value is `#42`. -/
def Answer (v : Val) : Prop := v = hl_val(#42)

section
variable {I : Type u} [Rank I] {β : Bound I}

/-- The body of the private invariant: the cell `l` holds `#42`. -/
abbrev body (U : Type u → Type u) (l : Loc) : WProp I U := iprop(l ↦ hl_val(#42))

/-- The private invariant: a native invariant of the least rank. -/
abbrev cellInv (U : Type u → Type u) [NativeLabel U] (l : Loc) : WProp I U :=
  invP NSet.univ (body U l) (r := Rank.zero)

variable {U : Type u → Type u} [NativeLabel U] (D : Interp I U) [ReadsNative D] (l : Loc)
  [RankIn Rank.zero β]

theorem cellInv_alloc {E : NSet Name} :
    body U l ⊢ fupd (below β) (dec D) E E (cellInv U l) :=
  invP_alloc (P := body U l) NSet.predInfinite_univ

/-- The call of the reader returns `#42`, at every interpretation that reads the native labels. -/
theorem read :
    cellInv U l ⊢
      pwp (below β) (dec D) ∅ ⊥ NSet.univ (readCall l) (fun v => iprop(⌜Answer v⌝)) := by
  unfold readCall
  iintro #H
  hl_rec
  imod invP_acc (P := body U l) (NSet.subset_univ _) $$ H with ⟨Hx, Hclose⟩
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ Hx
  imodintro
  ipureintro
  rfl

end

end Formula.PrivateReader
end NoStepIndex

end
