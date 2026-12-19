module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Sig.Invariants
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Tactics

/-! # A callback stored in the heap and called later

A cell `l` holds a task, a function with the known claim that it runs (`taskCell`, under an
invariant). The callback `exchange l` puts itself in the cell and calls the task it finds; a
program stores `skip` in the cell, calls `exchange l` once, and later calls what the cell holds,
which is `exchange l` again, and loops: it is safe, at every generated knowledge (`demo_spec`),
and from every state (`demo_adequate`). A client keeps a proposition of its own beside a task in an
invariant and runs the task from it, at every knowledge (`keep_run`): the tasks fix nothing of
what a client keeps.

Iris keeps the weakest precondition of the task in the invariant of the cell,
`inv N (∃ f, l ↦ f ∗ □ WP f #() {{ True }})`, and proves that of `exchange l` by Löb induction,
closing the invariant with the hypothesis under the later of the invariant. Here the invariant
keeps the known claim of the task (`runs`), which runs at the knowledge where the cell is read
(`Sig.known_wp`), and the claim of `exchange l` is introduced by its β-step at a knowledge `G`
that holds it, which closes the invariant (`exchange_known`, `Sig.known_cofix_pure_step`).

## Main statements
`exchange_known`, `skip_known`, `demo_adequate`, `keep_known`, `keep_run` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Callback
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

/-! ## The programs -/

/-- The callback of the cell `l`: it puts itself in the cell and calls the task it finds. -/
def exchange (l : Loc) : Val := hl_val(rec self _ := xchg(#l, self) #())

/-- The task that does nothing. -/
def skip : Val := hl_val(λ _, #())

/-- Allocate a cell holding `skip`, call the callback of the cell once, then call what the cell
holds. -/
def demo : Exp :=
  hl(let l := ref(v(&skip)); (rec self _ := xchg(l, self) #()) #(); (!l) #())

variable {S : Sig}

/-! ## The cell of tasks -/

/-- The namespace of the cell of tasks. -/
abbrev taskN : Namespace := nroot.@"task"

/-- The claim of a task: the call `f #()` runs, with the postcondition `True`. -/
abbrev runs (f : Val) : S.Claim :=
  S.callClaim ⊤ hl(v(&f) #()) fun _ => code(True)

/-- The cell of tasks: `l` holds a function with the persistent claim that it runs. -/
abbrev taskCell (l : Loc) : S.Code :=
  code(∃ f : Val, l ↦ f ∗ □ known(runs f))

/-- `exchange l` is a known task, from the invariant of its cell, by its β-step at a knowledge that
holds its claim: the cell is closed with the claim, and the task found runs as a claim of the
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

/-- `skip` is a known task: its program returns after its β-step. -/
theorem skip_known : ⊢ known(runs (S := S) skip) := by
  refine Sig.known_intro_pure_step fun _ _ => ?_
  iintro -
  wp_pures
  itrivial

/-- `demo` is safe, at every generated knowledge: it stores `skip`, calls `exchange l`, which
installs itself and calls `skip`, and calls what the cell holds. -/
theorem demo_spec {G : S.Know} [S.Generated G] : {{ emp }} demo @ G ; ⊤ {{ v, RET v; True }} := by
  wp_start
  iintro %Φ - HΦ
  unfold demo
  wp_alloc l with Hl
  wp_pure
  wp_pure
  imod Sig.inv_alloc taskN (taskCell l) $$ [Hl] with #H
  · iexists skip
    iframe Hl
    imodintro
    iapply Sig.known_le
    iapply skip_known
  wp_pure
  rw [show hl_val(rec self _ := xchg(#l, self) #()) = exchange l from rfl]
  ihave Hx := exchange_known l $$ H
  ihave Hx := Sig.known_le (G := G) _ $$ Hx
  wp_apply Sig.known_wp $$ Hx with %_ -
  wp_pures
  wp_bind
  iinv H with ⟨%f, Hl, #Hf⟩ Hclose
  wp_load
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  wp_apply Sig.known_wp $$ Hf with %_ -
  iapply HΦ
  itrivial

/-- From every state, `demo` is safe. -/
theorem demo_adequate (σ : State) : Adequate demo σ (fun _ => True) :=
  Sig.triple_adequacy (demo_spec (S := heapSig)) σ

/-! ## A client that keeps its own proposition beside a task -/

/-- The namespace of the invariant of the client. -/
abbrev keepN : Namespace := nroot.@"keep"

/-- The invariant of the client gives the claim of its task at every knowledge `G`, after a masked
update at `G`: open it, keep the claim, close it. -/
theorem keep_known (p : S.Code) (t : Val) {G : S.Know} :
    inv keepN code(p ∗ □ known(runs t)) ⊢ |={⊤}=>[G] □ known[G](runs t) := by
  iintro #H
  iinv H with ⟨Hp, #Ht⟩ Hclose
  imod Hclose $$ [Hp]
  · iframe Hp Ht
  imodintro
  iexact Ht

/-- The task `t` runs at every knowledge from an invariant that keeps it beside a code `p` of the
client. -/
theorem keep_run (p : S.Code) (t : Val) {G : S.Know} :
    {{ inv keepN code(p ∗ □ known(runs t)) }} hl(v(&t) #()) @ G ; ⊤ {{ v, RET v; True }} := by
  wp_start
  iintro %Φ #H HΦ
  imod keep_known p t $$ H with #Ht
  wp_apply Sig.known_wp $$ Ht with %_ -
  iapply HΦ
  itrivial

end Examples.Callback
end NoStepIndex

end
