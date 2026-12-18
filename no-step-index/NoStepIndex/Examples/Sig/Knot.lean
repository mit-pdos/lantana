module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Callback

/-! # Stored programs that call themselves, at every signature

Two programs that store a function in a cell and call it through the cell, at a variable
signature `S`, with the rules of known call claims a user applies there
(`HeapLang/Sig/Claims.lean`), each with what the codes mean as the user wrote them.

- Landin's factorial (`Knowledge.KnotFactorial.main`): the cell `l` holds a function `f` and the
  claims that `f #n` returns `#(factorial n)` at every `n` (`factCell`). The factorial through the
  cell is known from the invariant of the cell (`factorial_known`): by a pure step of its program
  into a weakest precondition at the calls at a generated knowledge (`Sig.known_intro_pure_step`),
  where the recursive call is a run of a claim the knowledge holds (`Sig.gwp_run`). The cell is
  allocated from a body that uses its own invariant (`install_fact`, `Sig.inv_alloc_self`), and
  the knot returns `#120` from every state (`factorial_adequate`).
- The callback that stores itself (`Knowledge.Callback.exchange`): the cell `l` holds a task, a
  function with the claim that it runs (`taskCell`). `exchange l` puts itself in the cell and runs
  the task it finds; it is a known task from the invariant of the cell, by coinduction for one
  claim (`exchange_known`, `Sig.known_cofix_pure_step`): the cell is closed with the claim being
  proved, and the task found runs through the calls at the knowledge. The program `demo` that
  installs it is safe from every state (`demo_adequate`).

## Main statements
`factorial_known`, `install_fact`, `factorial_adequate`, `exchange_known`, `demo_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Knot
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig
open Knowledge.KnotFactorial (factorial factorial_succ fact)
open Knowledge.Callback (exchange skip demo)

variable {S : Sig}

/-! ## Landin's factorial -/

/-- The namespace of the cell of the factorial. -/
abbrev factN : Namespace := nroot.@"fact"

/-- The claim of the factorial: the call `f #n` returns `#(factorial n)`. -/
abbrev factClaim (f : Val) (n : Nat) : S.Claim :=
  S.callClaim ⊤ hl(v(&f) #(n)) fun v => ↑iprop(⌜v = hl_val(#(factorial n))⌝)

/-- The cell of the factorial: `l` holds a function with its claims at every argument. -/
abbrev factCell (l : Loc) : S.Code :=
  Code.existsData.{0} fun f : Val =>
    Code.sep ↑(l ↦ f) (Code.box (Code.forallData.{0} fun n : Nat => known(factClaim f n)))

/-- The factorial through the cell is known at every argument, from the invariant of the cell:
the recursive call is a claim of the generated knowledge, run at the calls at it. -/
theorem factorial_known (l : Loc) (n : Nat) :
    inv factN (factCell l) ⊢ known(factClaim (S := S) (fact l) n) := by
  refine Sig.known_intro_pure_step purePrimStep_beta fun G _ => ?_
  iintro #Hinv
  wp_expr_simp
  cases n with
  | zero =>
    wp_pures
    ipureintro
    rfl
  | succ k =>
    have htest : decide (((k + 1 : Nat) : Int) = 0) = false := decide_eq_false (by omega)
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [htest]
    wp_pures
    isimp only [hdec]
    wp_bind
    iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
    wp_load
    imod Hclose $$ [Hl]
    · iexists f
      iframe Hl Hf
    imodintro
    ihave Hk := Hf $$ %k
    wp_apply Sig.gwp_run (e := hl(v(&f) #(k))) subset_refl rfl $$ Hk with %v %hv
    subst hv
    wp_pures
    ipureintro
    rw [factorial_succ, Int.natCast_mul]

/-- The cell holding the factorial is allocated from a body that uses its own invariant. -/
theorem install_fact (l : Loc) : l ↦ fact l ⊢ |={⊤}=> inv factN (factCell (S := S) l) := by
  iintro Hl
  iapply Sig.inv_alloc_self factN (factCell l)
  iintro #H
  iexists fact l
  iframe Hl
  imodintro
  iintro %n
  iapply factorial_known l n $$ H

/-- The call through the cell returns the factorial. -/
theorem call_fact (l : Loc) (n : Nat) :
    inv factN (factCell (S := S) l) ⊢
      WP hl((!#l) #(n)) {{ v, ⌜v = hl_val(#(factorial n))⌝ }} := by
  iintro #Hinv
  wp_bind
  iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
  wp_load
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  ihave Hn := Hf $$ %n
  wp_apply Sig.known_wp_wand $$ Hn
  iintro %v %hv
  ipureintro; exact hv

/-- At every signature, the knot returns `#120`. -/
theorem factorial_wp : ⊢ WP Knowledge.KnotFactorial.main {{ v, ⌜v = hl_val(#120)⌝ }} := by
  unfold Knowledge.KnotFactorial.main
  wp_alloc l with Hl
  wp_pures
  rw [← Knowledge.KnotFactorial.fact_def]
  wp_store
  wp_pures
  imod install_fact (S := S) l $$ Hl with #Hinv
  have h : inv factN (factCell (S := S) l) ⊢ WP hl((!#l) #5) {{ v, ⌜v = hl_val(#120)⌝ }} :=
    call_fact l 5
  iapply h $$ Hinv

/-- At every signature, from every state, no thread gets stuck and the knot returns `#120`. -/
theorem factorial_adequate (S : Sig) (σ : State) :
    Adequate Knowledge.KnotFactorial.main σ (fun v => v = hl_val(#120)) :=
  Sig.wp_adequacy (factorial_wp (S := S)) σ

/-! ## The callback that stores itself -/

/-- The namespace of the cell of tasks. -/
abbrev taskN : Namespace := nroot.@"task"

/-- The claim of a task: the call `f #()` runs, with the postcondition `True`. -/
abbrev runs (f : Val) : S.Claim :=
  S.callClaim ⊤ hl(v(&f) #()) fun _ => ↑iprop(True)

/-- The cell of tasks: `l` holds a function with the persistent claim that it runs. -/
abbrev taskCell (l : Loc) : S.Code :=
  Code.existsData.{0} fun f : Val => Code.sep ↑(l ↦ f) (Code.box known(runs f))

/-- `exchange l` is a known task, from the invariant of its cell, by coinduction for one claim:
the cell is closed with the claim being proved, and the task found runs at the calls at the
knowledge. -/
theorem exchange_known (l : Loc) :
    inv taskN (taskCell (S := S) l) ⊢ known(runs (S := S) (exchange l)) := by
  refine Sig.known_cofix_pure_step (e' := hl(xchg(#l, v(&(exchange l))) #()))
    purePrimStep_beta fun G _ hself => ?_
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
  wp_apply Sig.gwp_run (e := hl(v(&f) #())) subset_refl rfl $$ Hf with %_ -
  itrivial

/-- `skip` is a known task: its program returns at once. -/
theorem skip_known : ⊢ known(runs (S := S) skip) :=
  Sig.known_of_wp fun _ _ => by
    iintro -
    unfold skip
    wp_rec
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
  wp_apply Sig.known_wp_wand $$ Hx with %_ -
  wp_pures
  wp_bind
  iinv H with ⟨%f, Hl, #Hf⟩ Hclose
  wp_load
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  wp_apply Sig.known_wp_wand $$ Hf
  iintro %_ -
  itrivial

/-- At every signature, `demo` is safe from every state. -/
theorem demo_adequate (S : Sig) (σ : State) : Adequate demo σ (fun _ => True) :=
  Sig.wp_adequacy (demo_wp (S := S)) σ

end Examples.Interface.Knot
end NoStepIndex

end
