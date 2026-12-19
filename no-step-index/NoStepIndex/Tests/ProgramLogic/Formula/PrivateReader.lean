module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Lib.Heap.Heap
public import NoStepIndex.Model.Inv.Invariants

/-! # A library with a private invariant

The library of the test of an import into the level above (`ImportReader.lean`). A third party's
program, proved in a world of its own: the ordinals, the heap, the invariants of a
family of labels `U` that it does not choose, with a native label for every carrier predicate,
and any interpretation of the labels that reads the native labels as their lift; it imports
neither the formula language nor its clients. The cell `l` holds `#42` under a native invariant
of the least rank, and the call of the reader `λ _, !l` returns `#42` at the full mask, at every
such interpretation and under every bound that contains the least rank (`read`); of ranks the
library writes only that of its invariant. A client uses the result at every generated knowledge
or once, imported by the level above (`Tests/ProgramLogic/Formula/ImportReader.lean`,
`docs/two-foundations.md` §5, "The level above"). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Formula.PrivateReader
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals (Ordinal)

/-- The propositions over the labels `U`. -/
abbrev WProp (U : Type 1 → Type 1) : Type 1 :=
  iProp (HeapBase Unit) (Over U RegF)

/-- An interpretation of the labels `U`. -/
abbrev Interp (U : Type 1 → Type 1) : Type 1 :=
  (r : Ordinal.{0}) → LabelAt (HeapBase Unit) (Over U RegF) U r → WProp U

/-- The reader of the cell `l`: `λ _, !l`. -/
def reader (l : Loc) : Val := hl_val(λ _, !#l)

/-- The call of the reader. -/
abbrev readCall (l : Loc) : Exp := hl(v(&(reader l)) #())

/-- The answer: the value is `#42`. -/
def Answer (v : Val) : Prop := v = hl_val(#42)

section
variable {β : Bound Ordinal.{0}}

/-- The body of the private invariant: the cell `l` holds `#42`. -/
abbrev body (U : Type 1 → Type 1) (l : Loc) : WProp U := iprop(l ↦ hl_val(#42))

/-- The private invariant: a native invariant of the least rank. -/
abbrev cellInv (U : Type 1 → Type 1) [NativeLabel U] (l : Loc) : WProp U :=
  invP NSet.univ (body U l)

variable {U : Type 1 → Type 1} [NativeLabel U] (D : Interp U) [ReadsNative D] (l : Loc)
  [RankIn Rank.zero β]

theorem cellInv_alloc {E : NSet Name} :
    body U l ⊢ fupd β (dec D) E E (cellInv U l) :=
  invP_alloc (P := body U l) NSet.univ

/-- The call of the reader returns `#42`, at every interpretation that reads the native labels. -/
theorem read :
    cellInv U l ⊢
      pwp β (dec D) ∅ ⊥ NSet.univ (readCall l) (fun v => iprop(⌜Answer v⌝)) := by
  unfold readCall
  iintro #H
  wp_rec
  imod invP_acc (P := body U l) (NSet.subset_univ _) $$ H with ⟨Hx, Hclose⟩
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ Hx
  imodintro
  ipureintro
  rfl

end

end Tests.ProgramLogic.Formula.PrivateReader
end NoStepIndex

end
