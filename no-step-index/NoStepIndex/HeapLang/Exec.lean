import NoStepIndex.HeapLang.Reshape

/-! # HeapLang: a state with one cell

The state whose heap has the one cell `l`, holding `v` (`cellState l v`,
`heapOf_cellState_self`, from `heapOf_initHeap_one_self`): the initial state of the limits of
`Examples/ProgramLogic/Formula/PlainNotKnown.lean` and `PlainNotKnownCall.lean`, whose initial
resource owns that heap. -/

namespace NoStepIndex
open Iris.HeapLang (Loc Val State)

/-- After writing one cell, the cell holds what was written. -/
theorem heapOf_initHeap_one_self (σ : State) (l : Loc) (o : Option Val) :
    heapOf (σ.initHeap l 1 o) l = some o := by
  rw [heapOf_initHeap_one, Heap.set_self]

/-- The state whose heap has the one cell `l`, holding `v` (the initial state of a run). -/
def cellState (l : Loc) (v : Val) : State := (default : State).initHeap l 1 (some v)

/-- The cell of `cellState l v` holds `v`. -/
theorem heapOf_cellState_self (l : Loc) (v : Val) : heapOf (cellState l v) l = some (some v) :=
  heapOf_initHeap_one_self _ _ _

end NoStepIndex
