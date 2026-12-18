module

public import NoStepIndex.Examples.StoredCallback
public import NoStepIndex.HeapLang.Lib.LandinsKnot

/-! # Tasks that store themselves

The cell of tasks of `Examples/StoredCallback.lean`: `l` holds a function with the known claim
that it runs (`taskCell`). Two tasks put a task back in the cell when they run: `storeSelf l`
stores itself (`storeSelf_known`), and `callCell l` calls what the cell holds, so that, once
stored, it calls itself through the cell (`callCell_known`). A thread stores the two for ever while
another calls what the cell holds: safe from every state, however they interleave (`storer_wp`,
`mainPar_wp`, `mainPar_adequate`). A function stored in a cell that calls what the cell holds is
Landin's knot, which the library ties (`HeapLang/Lib/LandinsKnot.lean`): the knot of a functional
that calls the function it is given loops, and is safe (`loop_wp`, `loop_adequate`).

Iris keeps the weakest precondition of a task in the invariant of the cell and proves that of
`storeSelf l` by Löb induction, closing the invariant with the hypothesis under its later, and the
loop of the storer by Löb induction too. Here the invariant keeps the known claim of the task:
that of `storeSelf l` is introduced by its β-step at a knowledge that holds it, which closes the
invariant (`Sig.known_cofix_pure_step`), that of `callCell l` by its β-step, the claim it finds in
the cell running at the knowledge (`Sig.known_intro_pure_step`), and the storer loops by the
coinduction of the weakest precondition (`wp_cofix`).

## Main statements
`storeSelf_known`, `callCell_known`, `storer_wp`, `mainPar_adequate`, `loopF_spec`,
`loop_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.StoredTask
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig
open Examples.StoredCallback (taskN runs taskCell skip skip_known)
open HeapLang.LandinsKnot (landinsKnot landinsKnot_spec)

/-! ## The programs -/

/-- The task that stores itself in the cell `l`. -/
def storeSelf (l : Loc) : Val := hl_val(rec f _ := #l ← f)

/-- The task that calls what the cell `l` holds. -/
def callCell (l : Loc) : Val := hl_val(λ _, (!#l) #())

/-- A thread that stores tasks in the cell `l` for ever: the task that stores itself, then the
task that calls the cell. -/
def storer : Val := hl_val(rec loop l := l ← (rec f _ := l ← f); l ← (λ _, (!l) #()); loop l)

/-- Allocate a cell holding `skip`, fork the storer on it, and call what the cell holds. -/
def mainPar : Exp := hl(let l := ref(v(&skip)); fork(v(&storer) l); (!l) #())

variable {S : Sig}

/-! ## The tasks -/

/-- `storeSelf l` is a known task, from the invariant of its cell, by its β-step at a knowledge
that holds its claim, which closes the cell. -/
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

/-- `callCell l` is a known task, from the invariant of its cell, by its β-step: the task it
finds in the cell runs at the knowledge. -/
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

/-- The storer is safe from the invariant of the cell: it stores the two tasks, each with its
claim, and loops. -/
theorem storer_wp (l : Loc) :
    inv taskN (taskCell (S := S) l) ⊢ WP hl(v(&storer) #l) {{ _v, True }} := by
  iintro #H
  wp_cofix as IH
  wp_rec
  wp_pures
  rw [show hl_val(rec f _ := #l ← f) = storeSelf l from rfl]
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
  rw [show hl_val(λ _, (!#l) #()) = callCell l from rfl]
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

/-- `mainPar` is safe: the forked storer stores tasks, the main thread calls what the cell
holds. -/
theorem mainPar_wp : ⊢ WP mainPar {{ _v, True }} := by
  unfold mainPar
  wp_alloc l with Hl
  wp_pures
  imod Sig.inv_alloc taskN (taskCell l) $$ [Hl] with #H
  · iexists skip
    iframe Hl
    imodintro
    iapply skip_known
  wp_fork
  · iapply storer_wp $$ H
  wp_pures
  wp_bind (!_)
  iinv H with ⟨%f, Hl, #Hf⟩ Hclose
  wp_load
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  wp_apply Sig.known_wp $$ Hf with %_ -
  itrivial

/-- From every state, however the two threads interleave, `mainPar` is safe. -/
theorem mainPar_adequate (σ : State) : Adequate mainPar σ (fun _ => True) :=
  Sig.wp_adequacy (mainPar_wp (S := heapSig)) σ

/-! ## Through Landin's knot -/

/-- The functional of a loop: call the function it is given. -/
def loopF : Val := hl_val(λ self x, self x)

/-- Tie the knot of the loop and call it. -/
def loop : Exp := hl(v(&landinsKnot) v(&loopF) #())

/-- The code `True`, the precondition and the postcondition of the loop. -/
abbrev trueCode (_ : Val) : S.Code := code(True)

/-- The functional of the loop calls a function of which the knowledge `G` holds the claims at
every argument. -/
theorem loopF_spec {G : S.Know} (f v : Val) :
    {{ (□ ∀ v', known[G]({{ trueCode v' }} hl(v(&f) v(&v')) {{ u, trueCode u }})) ∗ True }}
      hl(v(&loopF) v(&f) v(&v)) @ G ; ⊤ {{ u, RET u; True }} := by
  wp_start
  iintro %Φ ⟨#Hf, -⟩ HΦ
  wp_rec
  wp_pures
  ihave Hc := Hf $$ %v
  wp_apply Sig.known_wp_triple $$ Hc [] with %u -
  iapply HΦ
  itrivial

/-- The loop is safe: the knot calls the functional with itself. -/
theorem loop_wp : ⊢ WP loop {{ _v, True }} := by
  unfold loop
  wp_apply landinsKnot_spec trueCode (fun u _ => trueCode u) loopF loopF_spec hl_val(#()) $$ []
    with %u -
  itrivial

/-- From every state, the loop is safe. -/
theorem loop_adequate (σ : State) : Adequate loop σ (fun _ => True) :=
  Sig.wp_adequacy (loop_wp (S := heapSig)) σ

end Examples.StoredTask
end NoStepIndex

end
