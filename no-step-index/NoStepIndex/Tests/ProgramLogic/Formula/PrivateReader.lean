module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Lib.Heap.Heap
public import NoStepIndex.Model.Inv.Invariants

/-! # A library with a private invariant

The library imported by `ImportReader.lean`, proved with no formula, at labels `U` it does not
choose: a native invariant of the least rank holds `#42` in the cell `l`, and the call of the reader
`λ _, !l` returns `#42` at every interpretation that reads the native labels (`read`). -/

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
abbrev readCall (l : Loc) : Exp := hl(&(reader l) #())

/-- The answer: the value is `#42`. -/
def Answer (v : Val) : Prop := v = hl_val(#42)

section
variable {β : Bound Ordinal.{0}}

/-- The body of the private invariant: the cell `l` holds `#42`. -/
abbrev body (U : Type 1 → Type 1) (l : Loc) : WProp U := iprop(l ↦ hl_val(#42))

/-- The private invariant: a native invariant of the least rank. -/
abbrev cellInv (U : Type 1 → Type 1) [NativeLabel U] (l : Loc) : WProp U :=
  invP ⊤ (body U l)

variable {U : Type 1 → Type 1} [NativeLabel U] (D : Interp U) [ReadsNative D] (l : Loc)
  [RankIn Rank.zero β]

theorem cellInv_alloc {E : NSet Name} :
    body U l ⊢ fupd β (dec D) E E (cellInv U l) :=
  invP_alloc (P := body U l) ⊤

theorem read :
    cellInv U l ⊢
      pwp β (dec D) ∅ ⊥ ⊤ (readCall l) (fun v => iprop(⌜Answer v⌝)) := by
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
