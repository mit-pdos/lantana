module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.Tests.ProgramLogic.Knowledge.Callback

/-! # The callback that stores itself, at every signature

A program that stores a function in a cell and calls it through the cell, at a variable signature
`S`, with the rules of known call claims a user applies there (`HeapLang/Sig/Claims.lean`): the
callback that stores itself (`Tests.ProgramLogic.Knowledge.Callback.exchange`). The cell `l`
holds a task, a function with the claim that it runs (`taskCell`). `exchange l` puts itself in the
cell and runs the task it finds; it is a known task from the invariant of the cell, by coinduction
for one claim (`exchange_known`, `Sig.known_cofix_pure_step`): the cell is closed with the claim
being proved, and the task found runs as a claim of the knowledge (`Sig.known_wp`). The program
`demo` that installs it is safe from every state, at every signature (`demo_adequate`); the task
it starts with, `skip`, is known by its pure step (`skip_known`). Landin's knot, which stores a
function with its claims at every argument, is the library `HeapLang/Lib/LandinsKnot.lean`.

## Main statements
`exchange_known`, `demo_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Callback
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig
open Tests.ProgramLogic.Knowledge.Callback (exchange skip demo)

variable {S : Sig}

/-! ## The callback that stores itself -/

/-- The namespace of the cell of tasks. -/
abbrev taskN : Namespace := nroot.@"task"

/-- The claim of a task: the call `f #()` runs, with the postcondition `True`. -/
abbrev runs (f : Val) : S.Claim :=
  S.callClaim ⊤ hl(v(&f) #()) fun _ => code(True)

/-- The cell of tasks: `l` holds a function with the persistent claim that it runs. -/
abbrev taskCell (l : Loc) : S.Code :=
  code(∃ f : Val, l ↦ f ∗ □ known(runs f))

/-- `exchange l` is a known task, from the invariant of its cell, by coinduction for one claim:
the cell is closed with the claim being proved, and the task found runs as a claim of the
knowledge. -/
theorem exchange_known (l : Loc) :
    inv taskN (taskCell (S := S) l) ⊢ known(runs (S := S) (exchange l)) := by
  refine Sig.known_cofix_pure_step fun G _ hself => ?_
  iintro #H
  wp_bind
  iinv H with ⟨%f, Hl, #Hf⟩ Hclose
  wp_xchg
  imod Hclose $$ [Hl]
  · iexists exchange l
    iframe Hl
    imodintro
    iapply hself $$ H
  imodintro
  wp_apply Sig.known_wp $$ Hf with %_ -
  itrivial

/-- `skip` is a known task: its program returns after its pure step. -/
theorem skip_known : ⊢ known(runs (S := S) skip) := by
  refine Sig.known_intro_pure_step fun _ _ => ?_
  iintro -
  wp_pures
  itrivial

/-- At every signature, `demo` is safe: it stores `skip`, runs `exchange l`, which installs
itself, and runs what the cell holds. -/
theorem demo_wp : ⊢ WP demo {{ _v, True }} := by
  unfold demo
  wp_alloc l with Hl
  wp_pure
  wp_pure
  imod Sig.inv_alloc taskN (taskCell l) $$ [Hl] with #H
  · iexists skip
    iframe Hl
    imodintro
    iapply skip_known
  wp_pure
  rw [show hl_val(rec self _ := xchg(#l, self) #()) = exchange l from rfl]
  ihave Hx := exchange_known l $$ H
  wp_apply Sig.known_wp $$ Hx with %_ -
  wp_pures
  wp_bind
  iinv H with ⟨%f, Hl, #Hf⟩ Hclose
  wp_load
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  wp_apply Sig.known_wp $$ Hf
  iintro %_ -
  itrivial

/-- At every signature, `demo` is safe from every state. -/
theorem demo_adequate (S : Sig) (σ : State) : Adequate demo σ (fun _ => True) :=
  Sig.wp_adequacy (demo_wp (S := S)) σ

end Tests.Interface.Callback
end NoStepIndex

end
