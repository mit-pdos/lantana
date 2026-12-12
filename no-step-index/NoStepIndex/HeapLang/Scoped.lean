module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.ProgramLogic.Scoped.Instance

/-! # The program logic over monotone predicates, for HeapLang

For HeapLang, the program interface found at the logic of monotone predicates is
`heapLangProgramG` (`NoStepIndex/HeapLang/Basic.lean`) at the lifted heap (`heapGMonPred`),
not the generic `programGMonPred`. It is the embedded one (`liftsProgramG_heapLang`, by `rfl`), so
the lemmas of `NoStepIndex/ProgramLogic/Scoped/Instance.lean` apply to HeapLang programs over monotone
predicates. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI

section heapLang

open Iris.HeapLang (Loc Exp Val State)

variable {I : BiIndex} {PROP : Type _} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]

/-- For HeapLang, the program interface derived from the lifted heap is the embedded one. -/
instance liftsProgramG_heapLang : LiftsProgramG I PROP State Val where
  stateInterp_eq _ := rfl
  forkPost_eq := rfl

end heapLang

end NoStepIndex

end
