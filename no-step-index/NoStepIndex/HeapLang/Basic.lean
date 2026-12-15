import NoStepIndex.ProgramLogic.Judgment.Core
import NoStepIndex.Model.Heap.Heap
import Iris.HeapLang.Instances

/-! # HeapLang: the state interpretation and the notation

The program logic instantiated at Iris-Lean's HeapLang (`Iris.HeapLang`: its syntax and notation
`hl(...)`, its semantics, its evaluation contexts and its `PureExec`/`Atomic` instances are reused
as they are), over any `PROP` with the heap interface `HeapG PROP Loc (Option Val)`
(`Model/Heap/Heap.lean`). HeapLang's heap is a finite map from locations to `Option Val` (`none` for
a freed cell); `heapOf` reads it as a function, and writing one cell is `Heap.set`
(`heapOf_initHeap_one`). The program interface `heapLangProgramG`: the state interpretation is
`heapInterp (heapOf σ)` (`stateInterp_eq`), the postcondition of forked threads is `True`.
Notation: `l ↦ v` for `HeapG.pointsTo l (some v)`, `l ↦{q} v` for
`HeapG.pointsToFrac l q (some v)` and `l ↦# n` for `HeapG.pointsTo l (some (Val.lit n))`, scoped
in `NoStepIndex.HeapLangNotation`. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp BaseLit Binder)
open Iris.ProgramLogic.EctxLanguage (baseStep_of_primStep_of_baseStep_reducible
  primStep_reducible_of_baseStep_reducible)
open ToVal (ofVal)

/-! ## The state interpretation -/

/-- The heap of a HeapLang state, as a function from locations to optional contents. -/
def heapOf (σ : State) : Heap Loc (Option Val) := fun l => σ.get? l

/-- Writing one cell is `Heap.set`. -/
theorem heapOf_initHeap_one (σ : State) (l : Loc) (o : Option Val) :
    heapOf (σ.initHeap l 1 o) = (heapOf σ).set l (some o) := by
  funext l'
  rw [HeapLang.State.initHeap_singleton]
  simp only [heapOf, HeapLang.State.get?, Heap.set]
  rw [Std.LawfulPartialMap.get?_insert]
  by_cases h : l' = l
  · subst h; simp
  · simp [h, Ne.symm h]

/-- After writing one cell, the cell holds what was written. -/
theorem heapOf_initHeap_one_self (σ : State) (l : Loc) (o : Option Val) :
    heapOf (σ.initHeap l 1 o) l = some o := by
  rw [heapOf_initHeap_one, Heap.set_self]

section programG

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]

/-- HeapLang's program interface: the state interpretation is the heap interpretation of the
heap, and forked threads have the postcondition `True`. -/
instance heapLangProgramG : ProgramG PROP State Val where
  stateInterp σ := HeapG.heapInterp (heapOf σ)
  forkPost _ := iprop(True)

/-- The state interpretation, unfolded. -/
theorem stateInterp_eq (σ : State) :
    stateInterp (PROP := PROP) σ = HeapG.heapInterp (heapOf σ) := rfl

end programG

/-! ### Points-to notation, scoped in `NoStepIndex.HeapLangNotation` -/

namespace HeapLangNotation

/-- `l ↦ v`: the cell `l` holds the value `v`. -/
scoped notation:50 l:50 " ↦ " v:50 => HeapG.pointsTo l (some v)
/-- `l ↦{q} v`: the fraction `q` of the cell `l`, which holds the value `v`. -/
scoped notation:50 l:50 " ↦{" q "} " v:50 => HeapG.pointsToFrac l q (some v)
/-- `l ↦# n`: the cell `l` holds the literal `n` (an integer, a boolean, a location, …). -/
scoped notation:50 l:50 " ↦# " n:50 => HeapG.pointsTo l (some (HeapLang.Val.lit n))

end HeapLangNotation

end NoStepIndex
