module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Tactics

/-! # A read-only cell

A cell read by two threads with no invariant: after its allocation the points-to `l ↦ #1` is
discarded into the persistent `l ↦□ #1` (`pointsTo_persist`), which both threads hold, as a
discarded fraction is never written again. The client returns `#2` from every state
(`readOnlyCell_adequate`). -/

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

theorem readOnlyCell_adequate (σ : State) : Adequate readOnlyCell σ (fun v => v = hl_val(#2)) :=
  Sig.triple_adequacy (S := heapSig) readOnlyCell_spec σ

end Examples.ReadOnlyCell
end NoStepIndex

end
