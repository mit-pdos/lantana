module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Sig.Invariants
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Tactics

/-! # A callback stored in the heap and called later

A cell holds a task, a function with the known claim that it runs (`taskCell`); the callback
`exchange l` puts itself in the cell and calls the task it finds. Iris keeps the weakest
precondition of the task in the invariant and proves `exchange l` by Löb induction; here the
invariant keeps the claim, and that of `exchange l` is introduced by its β-step at a knowledge that
holds it (`exchange_known`). A program that loops through the cell is safe from every state
(`demo_adequate`), and a client may keep a proposition of its own beside a task (`keep_run`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Callback
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

/-! ## The programs -/

/-- The callback of the cell `l`: it puts itself in the cell and calls the task it finds. An
abbreviation, so that it is the closure that `demo` holds once the cell is allocated. -/
abbrev exchange (l : Loc) : Val := hl_val(rec self _ := xchg(#l, self) #())

/-- The task that does nothing. -/
def skip : Val := hl_val(λ _, #())

/-- Allocate a cell holding `skip`, call the callback of the cell once, then call what the cell
holds. -/
def demo : Exp :=
  hl(let l := ref(&skip); (rec self _ := xchg(l, self) #()) #(); (!l) #())

variable {S : Sig}

/-! ## The cell of tasks -/

/-- The namespace of the cell of tasks. -/
abbrev taskN : Namespace := nroot.@"task"

/-- The claim of a task: the call `f #()` runs, with the postcondition `True`. -/
abbrev runs (f : Val) : S.Claim :=
  S.callClaim ⊤ hl(&f #()) fun _ => code(True)

/-- The cell of tasks: `l` holds a function with the persistent claim that it runs. -/
abbrev taskCell (l : Loc) : S.Code :=
  code(∃ f : Val, l ↦ f ∗ □ known(runs f))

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
    iapply hself $$ H
  imodintro
  wp_apply Sig.known_wp $$ Hf with %_ -
  itrivial

theorem skip_known : ⊢ known(runs (S := S) skip) := by
  refine Sig.known_intro_pure_step fun _ _ => ?_
  iintro -
  wp_pures
  itrivial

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
    iapply skip_known
  wp_pure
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
  wp_smart_apply Sig.known_wp $$ Hf HΦ

theorem demo_adequate (σ : State) : Adequate demo σ (fun _ => True) :=
  Sig.triple_adequacy (demo_spec (S := heapSig)) σ

/-! ## A client that keeps its own proposition beside a task -/

/-- The namespace of the invariant of the client. -/
abbrev keepN : Namespace := nroot.@"keep"

theorem keep_known (p : S.Code) (t : Val) {G : S.Know} :
    inv keepN code(p ∗ □ known(runs t)) ⊢ |={⊤}=>[G] □ known[G](runs t) := by
  iintro #H
  iinv H with ⟨Hp, #Ht⟩ Hclose
  imod Hclose $$ [Hp]
  · iframe Hp Ht
  imodintro
  iexact Ht

theorem keep_run (p : S.Code) (t : Val) {G : S.Know} :
    {{ inv keepN code(p ∗ □ known(runs t)) }} hl(&t #()) @ G ; ⊤ {{ v, RET v; True }} := by
  wp_start
  iintro %Φ #H HΦ
  imod keep_known p t $$ H with #Ht
  wp_smart_apply Sig.known_wp $$ Ht HΦ

end Examples.Callback
end NoStepIndex

end
