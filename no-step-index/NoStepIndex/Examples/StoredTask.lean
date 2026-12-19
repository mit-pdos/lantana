module

public import NoStepIndex.Examples.Callback
public import NoStepIndex.HeapLang.Lib.LandinsKnot

/-! # Tasks that store themselves

The cell of tasks of `Examples/Callback.lean`, `taskCell`, with two tasks that put a task back
when they run: `storeSelf l` stores itself, and `callCell l` calls what the cell holds. A thread
stores the two for ever while another calls what the cell holds, safe however they interleave
(`mainPar_adequate`). Iris proves `storeSelf l` and the storer by Löb induction; here the claim of
`storeSelf l` is introduced by its β-step at a knowledge that holds it (`storeSelf_known`), and the
storer loops by `wp_cofix`. The same loop tied by Landin's knot is safe too (`loop_adequate`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.StoredTask
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig
open Examples.Callback (taskN runs taskCell skip skip_known)
open HeapLang.LandinsKnot (landinsKnot landinsKnot_spec)

/-! ## The programs -/

/-- The task that stores itself in the cell `l`. An abbreviation, so that it is the closure that
`storer` stores in the cell. -/
abbrev storeSelf (l : Loc) : Val := hl_val(rec f _ := #l ← f)

/-- The task that calls what the cell `l` holds. An abbreviation, so that it is the closure that
`storer` stores in the cell. -/
abbrev callCell (l : Loc) : Val := hl_val(λ _, (!#l) #())

/-- A thread that stores tasks in the cell `l` for ever: the task that stores itself, then the
task that calls the cell. -/
def storer : Val := hl_val(rec loop l := l ← (rec f _ := l ← f); l ← (λ _, (!l) #()); loop l)

/-- Allocate a cell holding `skip`, fork the storer on it, and call what the cell holds. -/
def mainPar : Exp := hl(let l := ref(&skip); fork(&storer l); (!l) #())

variable {S : Sig}

/-! ## The tasks -/

theorem storeSelf_known (l : Loc) :
    inv taskN (taskCell (S := S) l) ⊢ known(runs (S := S) (storeSelf l)) := by
  refine Sig.known_cofix_pure_step fun G _ hself => ?_
  iintro #H
  iinv H with ⟨%f, Hl, -⟩ Hclose
  wp_store
  imod Hclose $$ [Hl]
  · iexists storeSelf l
    iframe Hl
    imodintro
    iapply hself $$ H
  imodintro
  itrivial

theorem callCell_known (l : Loc) :
    inv taskN (taskCell (S := S) l) ⊢ known(runs (S := S) (callCell l)) := by
  refine Sig.known_intro_pure_step fun G _ => ?_
  iintro #H
  wp_bind (!_)
  iinv H with ⟨%f, Hl, #Hf⟩ Hclose
  wp_load
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  wp_apply Sig.known_wp $$ Hf with %_ -
  itrivial

/-! ## Two threads -/

theorem storer_spec (l : Loc) {G : S.Know} [S.Generated G] :
    {{ inv taskN (taskCell (S := S) l) }} hl(&storer #l) @ G ; ⊤ {{ v, RET v; True }} := by
  wp_start
  iintro %Φ #H -
  wp_cofix as IH
  wp_rec
  wp_pures
  wp_bind (_ ← _)
  iinv H with ⟨%f, Hl, -⟩ Hclose
  wp_store
  imod Hclose $$ [Hl]
  · iexists storeSelf l
    iframe Hl
    imodintro
    iapply storeSelf_known $$ H
  imodintro
  wp_pures
  wp_bind (_ ← _)
  iinv H with ⟨%f, Hl, -⟩ Hclose
  wp_store
  imod Hclose $$ [Hl]
  · iexists callCell l
    iframe Hl
    imodintro
    iapply callCell_known $$ H
  imodintro
  wp_pures
  iexact IH

theorem mainPar_spec {G : S.Know} [S.Generated G] :
    {{ emp }} mainPar @ G ; ⊤ {{ v, RET v; True }} := by
  wp_start
  iintro %Φ - HΦ
  unfold mainPar
  wp_alloc l with Hl
  wp_pures
  imod Sig.inv_alloc taskN (taskCell l) $$ [Hl] with #H
  · iexists skip
    iframe Hl
    imodintro
    iapply skip_known
  wp_fork
  · wp_apply storer_spec $$ H with %_ -
    itrivial
  wp_pures
  wp_bind (!_)
  iinv H with ⟨%f, Hl, #Hf⟩ Hclose
  wp_load
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  wp_apply Sig.known_wp $$ Hf with %_ -
  iapply HΦ
  itrivial

theorem mainPar_adequate (σ : State) : Adequate mainPar σ (fun _ => True) :=
  Sig.triple_adequacy (mainPar_spec (S := heapSig)) σ

/-! ## Through Landin's knot -/

/-- The functional of a loop: call the function it is given. -/
def loopF : Val := hl_val(λ self x, self x)

/-- Tie the knot of the loop and call it. -/
def loop : Exp := hl(&landinsKnot &loopF #())

/-- The code `True`, the precondition and the postcondition of the loop. -/
abbrev trueCode (_ : Val) : S.Code := code(True)

theorem loopF_spec {G : S.Know} (f v : Val) :
    {{ (□ ∀ (v' : Val), known[G]({{ trueCode v' }} hl(&f &v') {{ u, trueCode u }})) ∗ True }}
      hl(&loopF &f &v) @ G ; ⊤ {{ u, RET u; True }} := by
  wp_start
  iintro %Φ ⟨#Hf, -⟩ HΦ
  wp_rec
  wp_pures
  ihave Hc := Hf $$ %v
  wp_apply Sig.known_wp_triple $$ Hc [] with %u -
  iapply HΦ
  itrivial

theorem loop_spec {G : S.Know} [S.Generated G] : {{ emp }} loop @ G ; ⊤ {{ v, RET v; True }} := by
  wp_start
  iintro %Φ - HΦ
  unfold loop
  wp_apply landinsKnot_spec (hF := loopF_spec) $$ [] with %u -
  iapply HΦ
  itrivial

theorem loop_adequate (σ : State) : Adequate loop σ (fun _ => True) :=
  Sig.triple_adequacy (loop_spec (S := heapSig)) σ

end Examples.StoredTask
end NoStepIndex

end
