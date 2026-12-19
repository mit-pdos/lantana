module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Tactics

/-! # A read-only cell

A cell made read-only and read by two threads, with no invariant: the client allocates a cell
holding `#1`, forks a thread that reads it, and reads it twice in the main thread, so it returns
`#2` (`readOnlyCell_spec`). After the allocation the whole points-to `l ↦ #1` is discarded
(`pointsTo_persist`): it becomes the persistent `l ↦□ #1`, which the intuitionistic context holds,
so both threads have it and each load reads the cell there (`wp_load`). No invariant shares the
cell, and none is needed: a discarded fraction is never written again. The client is closed at the
standard signature (`heapSig`), and is adequate from every state.

## Main statements
`readOnlyCell_spec`, `readOnlyCell_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.ReadOnlyCell
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig

/-- Allocate a cell holding `#1`, read it in a forked thread, and read it twice in this one. -/
def readOnlyCell : Exp := hl(
  let c := ref(#1);
  fork(!c);
  !c + !c)

variable {S : Sig}

/-- The client returns `#2`, at every knowledge. -/
theorem readOnlyCell_spec : {{ emp }} readOnlyCell {{ v, RET v; ⌜v = hl_val(#2)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold readOnlyCell
  wp_alloc l with Hl
  imod pointsTo_persist $$ Hl with #Hl
  wp_pures
  wp_fork
  · -- The forked thread reads the cell.
    wp_load
    itrivial
  · -- The main thread reads it twice.
    wp_load
    wp_load
    wp_pures
    iapply HΦ
    ipureintro
    rfl

/-! ## Closed -/

/-- The client is safe from every state and returns `#2`. -/
theorem readOnlyCell_adequate (σ : State) : Adequate readOnlyCell σ (fun v => v = hl_val(#2)) :=
  Sig.triple_adequacy (S := heapSig) readOnlyCell_spec σ

end Examples.ReadOnlyCell
end NoStepIndex

end
